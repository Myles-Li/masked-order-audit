"""CPU-only replay of the eight-bit experiment. No third-party packages."""
import argparse
import csv
import gzip
import json
from functools import cache
from itertools import permutations, product
from math import exp, fsum, isfinite, log
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from audit import orders
from envelope import exact

N = 8
SEEDS = (63, 64, 65)
RULES = {"A": 1, "B": N-1}
TOL = 1e-10


def close(x, y, label):
    if not isfinite(x) or not isfinite(y) or abs(x-y) > TOL:
        raise ValueError(f"{label} mismatch: {x} vs {y}")


def load_tables(path):
    tables = {seed: {} for seed in SEEDS}
    with gzip.open(path, "rt", encoding="ascii", newline="") as stream:
        reader = csv.reader(stream)
        if next(reader) != ["mask", "ones", "position", "seed63", "seed64", "seed65"]:
            raise ValueError("Unexpected table header")
        for row in reader:
            mask, y, i = key = tuple(map(int, row[:3]))
            if not (0 <= mask < 256 and 0 <= y <= mask and y & mask == y
                    and 0 <= i < N and not mask >> i & 1 and len(row) == 6):
                raise ValueError(f"Invalid observation {key}")
            for seed, z in zip(SEEDS, map(float, row[3:])):
                if not isfinite(z) or key in tables[seed]:
                    raise ValueError(f"Invalid or repeated logit {key}")
                p = 1 / (1 + exp(-z))
                if not 0 < p < 1:
                    raise ValueError(f"Invalid probability {key}")
                tables[seed][key] = p
    if any(len(t) != N*3**(N-1) for t in tables.values()):
        raise ValueError("Incomplete probability table")
    return tables


def population():
    def weight(x):
        s = [1 if x >> i & 1 else -1 for i in range(N)]
        pairs = [sum(a*b for a,b in zip(s, s[d:])) for d in (1,2)]
        field = fsum(v*(-0.30 + i*0.55/7) for i,v in enumerate(s))
        return exp(0.62*pairs[0] + 0.38*pairs[1] + field + 0.33*s[0]*s[4]*s[7])
    weights = list(map(weight, range(256)))
    total = fsum(weights)
    return [v/total for v in weights]


def marginals(P):
    mass = []
    for mask in range(256):
        by_ones = {}
        for x, p in enumerate(P):
            by_ones.setdefault(x & mask, []).append(p)
        mass.append({y: fsum(v) for y,v in by_ones.items()})
    return mass


def divergence(P, Q):
    close(fsum(Q), 1, "output normalization")
    return fsum(p * log(p/q) for p,q in zip(P,Q))


def replay(P, table, choice):
    """Build Q directly from all full words. Choices see only the partial word."""
    n = (len(P)-1).bit_length()
    Q = []
    for x in range(len(P)):
        s, prob = 0, 1.
        for _ in range(n):
            i = choice(s, x & s)
            p = table[s, x & s, i]
            prob *= p if x >> i & 1 else 1-p
            s |= 1 << i
        Q.append(prob)
    return divergence(P, Q)


def options(n, s, h):
    holes = [i for i in range(n) if not s >> i & 1]
    if not s:
        return [0]
    return [i for i in holes[:2] if i <= holes[0]+h]


def adaptive(n, h, table, mass, P):
    # Independent cross-entropy recursion. Weight each visible assignment
    # by its unconditional mass. No hidden completion can change the choice.
    policy = {}

    @cache
    def cost(s, y):
        if s == (1 << n)-1:
            return 0.
        candidates = []
        for i in options(n, s, h):
            bit = 1 << i
            nxt = s | bit
            q = table[s, y, i]
            zero = cost(nxt, y) - mass[nxt][y] * log(1-q)
            one = cost(nxt, y | bit) - mass[nxt][y | bit] * log(q)
            candidates.append((zero+one, i))
        best, policy[s, y] = max(candidates)
        return best

    optimum = cost(0, 0) + fsum(p*log(p) for p in P)
    actual = replay(P, table, lambda s,y: policy[s,y])
    close(optimum, actual, "adaptive direct KL")
    cost.cache_clear()

    def ref(s,y,i):
        return mass[s | 1<<i][y | 1<<i] / mass[s][y]

    local = exact(n, h, ref, lambda s,y,i: table[s,y,i])
    close(local, actual, "adaptive conditional KL")
    return actual


def small_check(table, mass, h):
    # Exhaust the decision trees on the four lowest-index bits. The remaining
    # four bits are marginalized under P and always hidden from the network.
    P = [mass[15][x] for x in range(16)]

    def trees(gaps, ones):
        if not gaps:
            yield {ones: 1.}
            return
        s = 15 - sum(1 << i for i in gaps)
        choices = [gaps[0]]
        if s and len(gaps)>1 and (h>1 or gaps[1] == gaps[0]+1):
            choices.append(gaps[1])
        for i in choices:
            q = table[s,ones,i]
            rest = tuple(j for j in gaps if j != i)
            for l,r in product(trees(rest, ones), trees(rest, ones | 1<<i)):
                yield {x: (1-q)*v for x,v in l.items()} | {x: q*v for x,v in r.items()}

    scores = [divergence(P, [d[x] for x in range(16)]) for d in trees((0,1,2,3), 0)]
    if len(scores) != (25 if h == 1 else 64):
        raise ValueError("Missing decision trees")
    close(max(scores), adaptive(4, h, table, mass, P), "four-bit exhaustive test")


def fixed_scores(P, table, mass):
    # Group the conditional KL by edge once, then enumerate all 8! orders.
    edges = {}
    for s in range(255):
        for i in range(N):
            if s >> i & 1:
                continue
            bit = 1 << i
            terms = []
            for y,w in mass[s].items():
                p = mass[s | bit][y | bit]/w
                q = table[s,y,i]
                terms.append(w * (p*log(p/q) + (1-p)*log((1-p)/(1-q))))
            edges[s,i] = fsum(terms)
    scores = {}
    for order in permutations(range(N)):
        s = 0
        loss = 0.
        for i in order:
            loss += edges[s,i]
            s |= 1 << i
        scores[order] = loss
    return scores


def analyze(table, P, mass):
    scores = fixed_scores(P, table, mass)

    def worst(family):
        value, order = max((scores[pi], pi) for pi in family)
        close(value, replay(P, table, lambda s,y: order[s.bit_count()]), "fixed direct KL")
        return value, "".join(str(i+1) for i in order)

    fixed, pi = worst(scores)
    first, pi1 = worst(p for p in scores if p[0] == 0)
    out = dict(fixed=fixed, order=pi, first=first, first_order=pi1,
               l2r=scores[tuple(range(N))])
    for name,h in RULES.items():
        small_check(table, mass, h)
        opt = adaptive(N,h,table,mass,P)
        allowed = [p for p in scores if p[0] == 0 and all(
            p[j] in options(N, sum(1 << k for k in p[:j]), h) for j in range(1,N)
        )]
        legal, best = worst(allowed)
        if len(allowed) != (21 if name == "A" else 64):
            raise ValueError("Unexpected number of legal fixed orders")
        for order in allowed:
            direct = replay(P, table, lambda s,y: order[s.bit_count()])
            close(scores[order], direct, "legal fixed-order KL")
        suite = [scores[tuple(i-1 for i in p)] for p in orders(N,h)]
        if len(suite) != (3 if name == "A" else 16):
            raise ValueError("Unexpected test list size")
        margins = []

        def confidence(s,y):
            choices = options(N, s, h)
            certainty = [abs(table[s,y,i]-.5) for i in choices]
            if len(choices) == 2:
                margins.append(abs(certainty[0]-certainty[1]))
            return choices[certainty.index(max(certainty))]

        greedy = replay(P,table,confidence)
        if (not 0 < legal <= first + TOL or not first <= fixed + TOL
                or max(greedy,legal) > opt + TOL or opt > fsum(suite) + TOL
                or opt > len(suite)*fixed + TOL):
            raise ValueError("Loss comparison failed")
        out[name] = dict(adaptive=opt, ratio=opt/fixed, same_first=opt/first,
                         legal=legal, legal_order=best, same_rule=opt/legal,
                         confidence=greedy, confidence_vs_legal=greedy/legal,
                         min_confidence_gap=min(margins), suite_sum=fsum(suite))
    if out["A"]["adaptive"] > out["B"]["adaptive"] + TOL:
        raise ValueError("A is a subset of B")
    return out


def compare(row, recorded, pilot):
    for key in ("fixed","first","l2r"):
        close(row[key], recorded[key], key)
    close(row["fixed"], pilot["fixed"], "pilot fixed")
    for name in RULES:
        for key in ("adaptive","ratio","same_first","legal","same_rule",
                    "confidence","confidence_vs_legal","min_confidence_gap","suite_sum"):
            close(row[name][key], recorded[name][key], (name,key))
        close(row[name]["adaptive"], pilot[name], "pilot adaptive")
        close(row[name]["ratio"], pilot[name+"_ratio"], "pilot ratio")
    for order in ("order", "first_order"):
        if row[order] != recorded[order]:
            raise ValueError("Different maximizing permutation")
    for name in RULES:
        if row[name]["legal_order"] != recorded[name]["legal_order"]:
            raise ValueError("Different legal maximizer")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", type=Path, help="evaluate a new run separately from the snapshot")
    args = parser.parse_args()
    folder = args.run if args.run else HERE
    tables = load_tables(folder / "logits.csv.gz")
    P = population()
    mass = marginals(P)
    snapshot = json.loads((HERE/"scores.json").read_text(encoding="utf-8")) if not args.run else None
    rows = []
    print("seed rule adaptive_KL   /all   /first   /legal  confidence_KL  conf/legal")
    for j,seed in enumerate(SEEDS):
        row = {"seed":seed, **analyze(tables[seed],P,mass)}
        rows.append(row)
        if snapshot is not None:
            pilot, recorded = snapshot["pilot"][j], snapshot["recomputed"][j]
            if seed != pilot["seed"] or seed != recorded["seed"]:
                raise ValueError("Wrong seed")
            compare(row,recorded,pilot)
        for name in RULES:
            r = row[name]
            print(f"{seed:4d} {name:>4} {r['adaptive']:11.8f} {r['ratio']:7.4f} "
                  f"{r['same_first']:8.4f} {r['same_rule']:8.4f} {r['confidence']:14.8f} "
                  f"{r['confidence_vs_legal']:11.4f}")
    if args.run:
        print(json.dumps(rows, indent=2, allow_nan=False))
    else:
        print("PASS. Pilot, saved scores, conditional KL, output laws and small trees agree.")


if __name__ == "__main__":
    main()
