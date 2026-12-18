# How large was the order effect in three trained networks?

We trained a small masked predictor three times on one synthetic distribution over eight bits. Each adaptive policy first fills position 1. Rule A allows the first blank or its physical right neighbor if blank. Rule B allows either of the first two blanks, even when they are far apart.

**In one of six comparisons, choosing the more confident blank gave a larger loss than every fixed order under the same rules.** With seed 65 and rule B, always choosing the more confident legal position gave a forward KL of 0.09580943 nats. The largest of the 64 legal fixed-order losses was 0.09361966. The excess was 2.34%. The smallest confidence difference on this policy's two-choice states was 0.001749, so tie-breaking did not produce the effect. In the other five cases, the confidence policy stayed below the largest legal fixed-order loss.

The [paper](../paper.pdf) compares the worst adaptive policy with **all** fixed permutations. On these networks even the worst legal adaptive loss fell below that broader benchmark in every case. The worst-case factors over arbitrary positive tables at length eight are 3 for A and 16 for B. These three training runs are far from those limits.

## Three comparisons for the same networks

Here “adaptive” maximizes deviation from the reference over all deterministic policies allowed by the rule. “Confidence” follows one particular policy. All losses are forward KL in nats. Larger values indicate greater deviation.

| Seed | Rule | Adaptive | Confidence | Largest legal fixed | Confidence / legal | Sum of test scores |
| ---: | :---: | ---: | ---: | ---: | ---: | ---: |
| 63 | A | 0.13371422 | 0.12455959 | 0.12513581 | 0.9954 | 0.30034481 |
| 63 | B | 0.13518691 | 0.12332898 | 0.12513581 | 0.9856 | 1.56863398 |
| 64 | A | 0.09504390 | 0.07901228 | 0.09026860 | 0.8753 | 0.21981715 |
| 64 | B | 0.09916216 | 0.07860614 | 0.09180682 | 0.8562 | 1.18382609 |
| 65 | A | 0.10105442 | 0.09109241 | 0.09361966 | 0.9730 | 0.23391243 |
| 65 | B | 0.10685282 | 0.09580943 | 0.09361966 | 1.0234 | 1.17300321 |

The last column adds the 3 or 16 whole-order scores from [the test generator](../audit.py). It bounds the adaptive loss and can overestimate it substantially.

| Seed | Rule | Largest fixed, all | Largest fixed, first at 1 | Adaptive / all | Adaptive / first | Adaptive / legal |
| ---: | :---: | ---: | ---: | ---: | ---: | ---: |
| 63 | A | 0.14509160 | 0.12513581 | 0.9216 | 1.0686 | 1.0686 |
| 63 | B | 0.14509160 | 0.12513581 | 0.9317 | 1.0803 | 1.0803 |
| 64 | A | 0.16347517 | 0.15177604 | 0.5814 | 0.6262 | 1.0529 |
| 64 | B | 0.16347517 | 0.15177604 | 0.6066 | 0.6533 | 1.0801 |
| 65 | A | 0.12229930 | 0.10081657 | 0.8263 | 1.0024 | 1.0794 |
| 65 | B | 0.12229930 | 0.10081657 | 0.8737 | 1.0599 | 1.1414 |

The adaptive numerator is identical across the last three columns. The first denominator allows all 40,320 fixed permutations, even those that start elsewhere. The second fixes the first position only. The third imposes the same full rule on both sides. Every legal fixed order is then available as an adaptive policy that ignores content, so only this last comparison guarantees a ratio of at least one. At seed 64, even matching the first draw leaves both ratios below one. Matching the full rule takes them above one.

These are descriptive results from three seeds on one population. The matched comparisons and confidence check are exploratory follow-ups. No seed was removed. The trained probabilities range from roughly 0.011 to 0.989 and do not satisfy the paper's optional 1/4 probability floor. The broader positive-table bound still applies. This experiment cannot establish how often a gap occurs, how a language model behaves, or whether an order improves generation quality or speed.

## Replay without a GPU

Run from the repository root in Python 3.10 or later. The standard library is sufficient.

```sh
python -B check_files.py
python -B experiment/replay.py
```

[Predictions](logits.csv.gz) are a gzip-compressed ASCII CSV with one row per visible state and blank position. The integer `mask` marks revealed positions and `ones` marks the revealed ones. In this file the lowest bit represents the first position, and `position` starts at zero. Columns `seed63`, `seed64` and `seed65` give raw binary logits. Applying the sigmoid gives the probability of a one. There are 8 × 3⁷ = 17,496 distinct rows per network, stored side by side.

[The score file](scores.json) preserves the pilot values and the separately recomputed scores, including maximizing fixed orders (one-based), left-to-right loss, confidence loss and the sum of scores on each minimum test list. The script checks all reported numerical scores to absolute tolerance 10⁻¹⁰. It compares the pilot and the independent replay on their shared metrics. Floating-point roundoff is possible.

## What the calculation sees

The reference P puts positive mass on every eight-bit word. Write the bits as spins sᵢ in {−1, +1}, with indices 0 through 7. The probability of a word is proportional to the exponential of

```text
0.62 sum(i=0..6) s_i s_(i+1) + 0.38 sum(i=0..5) s_i s_(i+2)
+ sum(i=0..7) (-0.30 + 0.55 i / 7) s_i + 0.33 s_0 s_4 s_7.
```

Training draws from P. Evaluation uses its complete 256-word population. There is no held-out data or sampling error in this finite evaluation. Every policy for a given seed uses the same network probabilities. At deployment a policy selects a position from the visible state, then samples the bit from that network. The optimization can use P offline. It maximizes **forward** KL of the final word law, D(P ‖ Q) in nats.

* **Fixed orders.** The script sums reference-weighted conditional KL at each mask and candidate position. It then scores all 40,320 permutations, the 5,040 starting at position 1 and the 21 or 64 legal orders under A or B. It reconstructs the output law for each maximizing order and for every legal order under both rules.
* **Adaptive orders.** For a visible assignment, each legal position gives two child states. Add the two children's optimal costs and the negative log probabilities of zero and one weighted by the respective child masses under P. Each child cost already includes its unconditional mass. Maximize this sum over positions **before** learning the bit. Subtract the entropy of P once at the root. This is a stress test using knowledge of the population.
* **Cross-checks.** The script recomputes the optimum with [conditional KL recursion](../envelope.py), then multiplies the selected bit probabilities along every word to obtain Q and checks its normalization and KL. A separate four-bit test marginalizes the last four bits of P and leaves them hidden from the network. It enumerates all 25 decision trees for A and all 64 for B on the first four bits, checking both recursions against the largest direct KL.
* **Confidence policy.** This policy picks the allowed blank with largest absolute distance of its probability from ½, breaking ties to the left. It uses no reference probabilities to choose a position. The same direct calculation scores this policy. Its loss can differ from the maximum over policies.

## Optional regeneration

Use a CUDA-capable PyTorch installation. Run these commands from the repository root, choosing a new output directory. The first command trains all three models and writes predictions and run metadata there. The second recomputes the scores, including the numerical cross-checks, and prints the fresh results. Fresh training may give different scores across hardware or software versions. Only the default replay checks against the archived scores.

```sh
python -B experiment/train.py fresh-run
python -B experiment/replay.py --run fresh-run
```

Each seed (63, 64, 65) starts a fresh 8–48–48–8 network with two tanh hidden layers and 3,176 parameters. Training uses 600 batches of 384 independent draws with replacement (230,400 words per seed). For each word draw one reveal probability uniformly on [0, 1), then reveal each bit independently with that probability. Masked inputs are zero. Revealed inputs are the spins. The objective averages binary cross-entropy over hidden bits in each batch. The optimizer is fused AdamW at learning rate 0.003 with the other PyTorch defaults. Network weights and inputs use float32, TF32 is disabled and reference weights use float64.

After training, each network processes all 256 masks crossed with all 256 words in one batch. The exporter checks that changing hidden bits leaves every logit unchanged before compressing the table. CPU replay needs only the distinct predictions. This dense evaluation is convenient at eight bits and scales exponentially.

The archived run used Python 3.12.9, PyTorch 2.15.0+cu132 and CUDA 13.2 on an NVIDIA GeForce RTX 4060 Laptop GPU. The three timed runs took 4.79, 1.95 and 1.99 seconds. These figures include model setup, training, dense evaluation and transfer to Python, excluding process startup, writing the archive and CPU scoring. Peak PyTorch tensor allocation was 27.13 MiB, excluding driver and allocator overhead. The first run includes warm-up effects. The figures describe one installation and are not throughput estimates.

## Provenance

This supplement accompanies artifact v1.1.0. The original v1.0 paper is unchanged. The pilot trained the same architecture and evaluated all masks on GPU, then used CPU dynamic programming for both fixed and adaptive maxima. Its full-precision results for all three seeds are retained in `scores.json`. Rerunning the pilot on the same setup reproduced all 15 reported metrics. A separate export of the trained predictions and the standard-library replay above agreed with all 15 to within 10⁻¹³ in absolute error. Neither the pilot nor this replay uses outside datasets or pretrained weights.

The [project's attribution and licenses](../README.md#attribution-and-licenses) apply. Original Python code is MIT licensed. Original writing and the arrangement of tables where copyright applies are CC BY 4.0. [PyTorch](https://github.com/pytorch/pytorch/blob/main/LICENSE) retains its own terms. No dependency source or binaries are included.
