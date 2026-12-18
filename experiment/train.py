"""Optional CUDA regeneration. The bundled predictions support CPU-only replay."""
import argparse
import gzip
import json
from pathlib import Path
import platform
import time

import torch
from torch import nn
from torch.nn import functional as F

N = 8
SEEDS = (63, 64, 65)
BATCH = 384


def population():
    positions = torch.arange(N, device="cuda")
    bits = (torch.arange(2**N, device="cuda")[:, None] >> positions) & 1
    spin = bits.double() * 2 - 1
    field = torch.linspace(-0.3, 0.25, N, dtype=torch.float64, device="cuda")
    log_weight = (
        0.62 * (spin[:, 1:] * spin[:, :-1]).sum(1)
        + 0.38 * (spin[:, :-2] * spin[:, 2:]).sum(1)
        + spin @ field
        + 0.33 * spin[:, 0] * spin[:, 4] * spin[:, 7]
    )
    return bits, spin, log_weight.softmax(0)


def run(seed):
    torch.manual_seed(seed)
    bits, spin, mass = population()
    model = nn.Sequential(nn.Linear(N, 48), nn.Tanh(), nn.Linear(48, 48),
                          nn.Tanh(), nn.Linear(48, N)).cuda()
    opt = torch.optim.AdamW(model.parameters(), lr=0.003, fused=True)
    for _ in range(600):
        sample = torch.multinomial(mass, BATCH, replacement=True)
        # A single random reveal probability per word, then independent draws.
        coins = torch.rand(BATCH, N, device="cuda")
        seen = coins < torch.rand(BATCH, 1, device="cuda")
        logits = model((spin[sample] * seen).float())
        ce = F.binary_cross_entropy_with_logits(logits, bits[sample].float(),
                                                reduction="none")
        hidden = ~seen
        loss = (ce * hidden).sum() / hidden.sum().clamp_min(1)
        opt.zero_grad(set_to_none=True)
        loss.backward()
        opt.step()

    # Keep the pilot's dense evaluation layout. Collapse repeated observations
    # only after checking that hidden completions have no effect.
    with torch.no_grad():
        dense = model((bits[:, None, :] * spin[None, :, :]).float())
        indices = torch.arange(2**N, device="cuda")
        observed = indices[:, None] & indices[None, :]
        canonical = dense[indices[:, None], observed]
        if not torch.isfinite(dense).all() or not torch.equal(dense, canonical):
            raise ValueError("Nonfinite prediction or dependency on hidden bits")
        return dense.cpu().tolist()


def write_rows(path, tables):
    # Python's shortest round-tripping decimal representation of each logit.
    with path.open("xb") as raw, gzip.GzipFile(
        filename="", fileobj=raw, mode="wb", mtime=0
    ) as out:
        out.write(b"mask,ones,position,seed63,seed64,seed65\n")
        for mask in range(2**N):
            for y in range(2**N):
                if mask & y != y:
                    continue
                for i in range(N):
                    if not mask & (1 << i):
                        row = (mask, y, i, *(table[mask][y][i] for table in tables))
                        out.write((",".join(map(str, row)) + "\n").encode("ascii"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new directory for this run")
    args = parser.parse_args()
    if not torch.cuda.is_available():
        parser.error("CUDA is needed only for retraining. Use replay.py for CPU replay.")
    args.output.mkdir(parents=True, exist_ok=False)
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    meta = dict(python=platform.python_version(), torch=str(torch.__version__),
                cuda=torch.version.cuda, device=torch.cuda.get_device_name(0),
                seeds=list(SEEDS), batches=600, batch_size=BATCH)
    torch.cuda.synchronize()
    torch.cuda.reset_peak_memory_stats()
    tables, elapsed = [], []
    for seed in SEEDS:
        start = time.perf_counter()
        tables.append(run(seed))
        torch.cuda.synchronize()
        elapsed.append(round(time.perf_counter() - start, 4))
        print(f"Seed {seed} completed in {elapsed[-1]} s", flush=True)
    meta["run_seconds"] = elapsed
    meta["peak_allocated_bytes"] = torch.cuda.max_memory_allocated()
    write_rows(args.output / "logits.csv.gz", tables)
    (args.output / "run.json").write_text(json.dumps(meta, indent=2) + "\n",
                                          encoding="utf-8")


if __name__ == "__main__":
    main()
