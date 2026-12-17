# What Lean checks

[Audit.lean](Audit.lean) is a single Lean 4 file. It checks general statements over natural numbers and real-valued finite sums. It does not assert that the full manuscript has been mechanized.

## Recheck

Lean 4.33.1, mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. With Elan and Lake, run from this folder in a fresh copy. Dependency preparation requires network access and space for mathlib.

```sh
lake update
lake exe cache get
python -B check_lean.py lake env lean
```

With the matching toolchain and compiled dependencies already on the Lean search path, the equivalent offline check is

```sh
python -B check_lean.py
```

[check_lean.py](check_lean.py) passes the exact source to Lean with `-j1 --stdin` and checks all 72 declaration names and reported axiom lists. The offline method with an existing Lean installation and compiled mathlib dependencies was tested. No prebuilt project modules are used. A fresh dependency download was not tested. You can also run `lake env lean -j1 Audit.lean` directly and inspect the output. The observed lists use only subsets of `propext`, `Classical.choice` and `Quot.sound`. No independent kernel replay or external verification service was used.

## Theorem map

All names below are in namespace `Audit`. In the file, suffix sites start at zero. The length of the suffix is m = n − 1, D is the maximum block length, and lo is 1 externally or 2 with the own reference. A pair records start and length. The paper's sum W is `W n D 1`, and its nontrivial anchored count is `W n D 2`.

| Paper | Statements and dependencies |
| --- | --- |
| Section 4 and Theorem 1 | `bridge` proves equivalence of legal reachability and filled-set inclusion between valid masks. `block`, `skipCovered`, `disjointBlocks`, `complete` and `executable` construct legal block programs and coverage. A program uses straight padding, a run holding one hole, a close and the tail. `central`, `incompatible`, `necessary` give the cut and cardinal lower bound for any ordered coverage relation. `size`, `adjacent`, `anchored`, `unrestricted` evaluate the counts. |
| Section 3 | `replay` and `everyWord` handle agreement on the visible bits and existence of each chronological bit string under freshness. `normalize` proves normalization for finite disjoint binary leaf partitions. `finiteKL` decomposes output KL using conditional masses and the two products. `chainProduct` and `compatible` derive the reference product from a chain of nested cylinders ending in one word. |
| Theorems 1–2 and Proposition 3 | `legalBound` bounds the actual output KL given valid row paths, admissible block tags and test incidence. `legalSharp` gives one positive table realizing an arbitrary nonnegative cut vector, given accessible representative rows and ordered comparisons. `outputBound` proves the sum version. `realize` implements arbitrary nonnegative labelled-row costs on a shared table, including preservation of every zero-cost row. |
| Sections 5–6 | `greedy` bounds weighted future predictions. `capacityKL` proves the 0.14 threshold with rational supporting lines. `boundedRow`, `boundedRealize`, `groupBudget` give bounded adjustments under the indicated probability and group-mass assumptions. `grows`, `slack`, `nextDemand`, `demandTotal` and `reserve` check capacity arithmetic, including the rounded total for 4 ≤ t < k assuming the prefix average inequality. |
| Sections 7–10 | `deepest` proves the mask obstruction. `widthFloor`, `shortCount`, `halfFactor`, `pack`, `longBudget` and `longSegment` check the large-D and repetition inequalities under their stated inputs. `allocate` gives the interval allocation step. `hindsight` is the finite expectation comparison for the sample path maximum. |

## Precise boundary

`Reference` takes a finite word space, a finite set of labelled rows, a mass function, row events and binary outcomes. Each conditioning event has positive mass and the supplied conditional is its ratio of masses, strictly between zero and one. `Reads` requires that the selected rows per word form a chain of actual cylinder refinements down to the singleton. `score` uses the product law and the full-word log ratio. The normalizing sum for the reference is supplied to `legalBound` and `legalSharp`. The structural predicates do not require a KL inequality as an input.

### Remaining work on the main theorem

An end-to-end proof would start with binary positions and the two choice rules, construct the actual tests and output distributions, and derive the sharp bound without requiring these intermediate structural facts as input. The paper identifies positions, bit-labelled assignments, replay flags and block tags with those objects. In particular it supplies freshness, the chain and test-incidence premises, the accessible rows and the ordering property for arbitrary permutations. The proofs of these links are not a single Lean instantiation on the raw decoder.

### Additional results

The global confidence comparison, balanced routing and segment construction, mask-run upper count, optimization duality, TV and statistical guarantees remain partly or wholly on paper. The Python programs are tested implementations, not formally verified code.

The MIT license covers original Lean and build files. This document is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [README](README.md) for attribution and exclusions.
