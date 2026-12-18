# Optimal Fixed-Order Audits for Adaptive Masked Generation

A generator has filled positions 1, 2 and 4. Can it skip the blank at 3 and fill 5? That small change in the rules changes how many fixed orders you need to test.

**At 22 binary positions, allowing that skip raises the minimum from 3 to 121 fixed orders.** We fix the first draw at position 1, use one shared table and compare the final output distribution with a strictly positive external reference P. Each test returns one exact forward KL score for a complete order.

| Choices after the first draw | Worst-case KL factor | Minimum score tests | Runs saving every prediction | Distinct masks |
| --- | ---: | ---: | ---: | ---: |
| A. First blank or its physical right neighbor if blank | 3 | 3 | 2 | 42 |
| B. First blank or the second blank, however far away | 121 | 121 | 21 | 232 |

We measure how far the generated words deviate from the reference using forward KL, D(P ‖ Q). Larger values mean greater deviation. A policy can take different paths on different words and encounter errors that no single fixed order sees together.

The factor compares the adaptive loss with the **largest loss over all fixed permutations**, including orders starting elsewhere. Each minimum list certifies every allowed deterministic policy by the sum of the listed scores. The last two columns use a different interface that saves predictions for every blank at each mask. To check **one known policy**, direct replay needs just 22 calls per word. These counts exclude reference inference.

[Paper](paper.pdf) · [Test generator](audit.py) · [22-bit example](example22.py) · [Lean results and limits](FORMAL.md) · [Licenses](#attribution-and-licenses)

[Order Stability in Masked Generation](https://openreview.net/forum?id=HlLfzdx4Qe) established a general adaptive separation and a replay formula. Here we give sharp factors and matching minimum test lists for a restricted family. Even a decoder that always chooses the strictly more confident legal position can attain both factors above with probabilities between 1/4 and 3/4. The paper gives constructed examples and has [partial Lean verification](FORMAL.md).

**[Eight-bit experiment in v1.1.0](experiment/README.md).** We trained three small networks on the same synthetic distribution. For all three, even the worst adaptive loss under either rule stayed below the largest loss over all fixed permutations. Restricting fixed orders to the same legal moves changed the comparison. In one of six cases, choosing the more confident blank gave 2.34% more loss than the worst legal fixed order. The other five fell below it. Run `python -B experiment/replay.py` to check all six cases on CPU with the saved predictions. The [paper](paper.pdf) remains at v1.0.

## Reproduce the headline numbers

Python 3.10 or later, standard library only. Run these commands from the repository root.

```sh
python -B check_files.py
python -B example22.py
python -B audit.py 5 1
python -B verify.py
```

The first two lines printed by [example22.py](example22.py) give the external-reference cases.

| Rule | Largest fixed KL (nats) | Adaptive KL (nats) | Ratio |
| --- | ---: | ---: | ---: |
| Physical neighbor | 0.046527852 | 0.139583555 | 3 |
| Second blank | 0.001091563 | 0.132079063 | 121 |

The example groups all 2,048 chronological histories at the middle cut, tracks their reference weights with integers and tunes the binary probabilities numerically. It checks that each listed order encounters one charged closure and that no permutation can encounter two. The 22-bit calculation uses the replay identity and the proof of strict confidence in Sections 3–6. The six-bit checks in [verify.py](verify.py) independently reconstruct the full output laws and compare all 720 permutations.

## Choose a test list

```sh
python -B audit.py 22 1 --counts
python -B audit.py 22 21 --counts
python -B audit.py 22 21 --anchor --masks
```

The command `python -B audit.py 5 1` emits 12345, 13254 and 12435 as one-based arrays. Evaluate forward KL from P to the complete output law on each order and add the three numbers. Even a policy chosen after inspecting the table obeys this bound. With positive probabilities and no fixed floor, each vector of scores can attain its sum. Section 9 addresses the case of a fixed floor.

* Arguments are length n and maximum distance h to the second blank. Use h = 1 for physical adjacency, h = n for unrestricted second blank, and h = 0 for straight decoding.
* The first draw is at position 1. Each choice sees only the revealed positions and their values and precedes the next draw. No remasking, joint batches, secret history or advance knowledge of the next bit.
* For n ≥ 2 let D = min(h + 1, n − 1). The external-reference factor is the sum of min(d, n − d) for d from 1 to D. It is 1 at n = 1. Use `--anchor` only when P equals the table's own left-to-right law. This subtracts one from the factor and score count. At length 22 with the second blank allowed, it gives 120 score tests or 20 all-position runs covering 230 relevant masks.
* `--masks` changes the interface. Keep every position's prediction at each mask on the **same reference word**, including predictions for actions the path does not take. These runs provide the rows to reconstruct the scores. Their whole-order scores alone do not carry the guarantee. `relevant_masks` excludes known zero-cost masks. `--counts` suppresses list output.

## Population, samples and costs

[envelope.py](envelope.py) computes the maximum path sum on one sampled word, the sum of active costs and the number of distinct active mask calls. The callback receives an integer bit mask and zero-based eligible positions. It returns a mapping from position to **local** forward KL at the word's visible assignment. Call once per word. For a runnable example see `sampling` in [verify.py](verify.py).

```python
from envelope import envelope, upper
from math import log
maximum, total, calls = envelope(5, 1, lambda mask, options: dict.fromkeys(options, 0.01))
assert abs(maximum - 0.05) < 1e-12 and calls == 8
limit = upper(mean=0.05, span=5*log(4), N=4096, alpha=0.05)
```

The example uses constant row costs and an illustrative sample mean. For independent reference words with model bit probabilities at least 1/4, the path statistic has span at most n log 4. Section 10 gives the assumptions for a one-sided Hoeffding limit and explains multiple comparisons. The sample maximum can exploit future bits. `exact` computes the actual optimum on tiny problems by conditioning only on observable histories. It needs exact reference and model conditionals and can take exponential space.

At n = 6, rule B uses nine score tests. Their uncached cost is 54 model calls per word. The reusable mask calculation needs 16. Direct replay of one policy needs six. For a small known shortlist start with replay. All counts exclude reference inference, batching and cross-word reuse. No trained-model speed, task quality or general TV factor is claimed.

## Reproduce and inspect

The expected `verify.py` console transcript is [results.txt](results.txt). The verifier independently explores legal masks, checks both lists on 500 parameter combinations, tests deletions, computes complete six-bit laws over all 720 permutations, compares exact and hindsight decisions, stresses confidence rounding, and checks balanced routing at lengths 16 through 24. It uses exact integer reference masses and floating-point logarithms and bisection. Tiny platform-dependent numerical differences are possible.

With Python package `typst==0.15.2` (embedded compiler 0.15.1) the following rebuilds the PDF from the same source and bundled fonts.

```sh
python -B -c "import typst; typst.compile('paper.typ', output='rebuilt.pdf', ignore_system_fonts=True)"
```

## Lean proofs

> *I need someone to Lean on*

[Audit.lean](Audit.lean) proves the block construction, lower-bound obstruction and output KL results under explicit structural hypotheses. Connecting the raw decoder to all of those hypotheses is still a paper proof. [FORMAL.md](FORMAL.md) distinguishes that core gap from the additional probabilistic and sampling arguments. It includes a one-command check of all 72 axiom lists after the dependencies are available. [SHA256SUMS](SHA256SUMS) records the package contents except for the checksum file itself. Check it before creating build outputs, for example with `sha256sum -c SHA256SUMS` or the included `python -B check_files.py`.

## Attribution and licenses

* Original programs (including code snippets), Lean source and build configuration (all `*.py` files including those under `experiment/`, `Audit.lean`, `lean-toolchain`, `lakefile.toml`, `.gitattributes`) are offered under the [MIT License](LICENSE-MIT). Retain that notice with copies or substantial portions.
* Original paper text, typesetting source, tables and explanatory writing (`paper.pdf`, `paper.typ`, both README files, `FORMAL.md` and original text in `results.txt`) are offered under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). For attribution use *Optimal Fixed-Order Audits for Adaptive Masked Generation*, with the [project link](https://github.com/Myles-Li/masked-order-audit), applicable version ([artifact v1.1.0](https://github.com/Myles-Li/masked-order-audit/tree/v1.1.0) or [paper v1.0](paper.pdf)), license link, existing notices and an indication of changes. The same CC BY 4.0 terms cover original contributions to the arrangement and presentation of `experiment/scores.json` and `experiment/logits.csv.gz` to the extent copyright applies.
* Each grant applies only to original material to the extent the contributors hold rights. Factual outputs and checksums are supplied for verification. External papers, mathematical results credited in the note, tool output, libraries and fonts retain their own terms. No external models, weights, datasets, paper copies or dependency source trees are bundled. The PDF embeds subsets of Libertinus Serif and New Computer Modern Math under their original font licenses. See the [Typst assets notices](https://github.com/typst/typst-assets/blob/main/NOTICE) for the SIL Open Font License and GUST Font License. External tools include [Python](https://docs.python.org/3/license.html), [PyTorch](https://github.com/pytorch/pytorch/blob/main/LICENSE), [Typst](https://github.com/typst/typst), [Lean](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4).
* OpenAI Codex assisted in the proof development, manuscript, software and experimental checks. See the disclosure and references in the note. This is an internally checked research artifact.
