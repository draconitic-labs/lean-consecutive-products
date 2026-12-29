# Distinct products in a density-one sequence

[**Erdos421.erdos_421**](Blocks.lean#L36) constructs a strictly increasing sequence of positive integers with natural density one. Every nonempty finite interval of indices has a different product. The theorem uses inclusive endpoints, so it covers intervals of length one and intervals that overlap.

The proof makes room for a binary choice about once every $h$ entries, where $h$ grows slowly. A prime that divides only one candidate in a window tells us which choice was made. A counting argument then finds a word of choices that excludes all the relevant equalities, even before the choices for the next window are known.

Read [the argument](Proof.md) or follow the main steps in Lean.

| Step | Lean source |
| --- | --- |
| Supply enough candidates with a private prime | [Pool](Blocks/Pool.lean#L100), [Parameters](Blocks/Parameters.lean#L103) |
| Recover the bits visible in a product | [Bits](Blocks/Bits.lean#L64) |
| Bound the number of endpoint tuples that matter | [Nearby](Blocks/Nearby.lean#L55), [Windows](Blocks/Windows.lean#L69) |
| Choose a word that works for every following word | [Survive](Blocks/Survive.lean#L63) |
| Bound the cost of rejecting starts of windows | [Waste](Blocks/Waste.lean#L32), [Choose](Blocks/Choose.lean#L69) |
| Handle boundaries, pass to a single sequence and cancel overlaps | [Close](Blocks/Close.lean#L67), [Chain](Blocks/Chain.lean#L48), [Products](Blocks/Products.lean#L52) |
| Prove density one at every cutoff | [Loss](Blocks/Loss.lean#L97), [Density](Blocks/Density.lean#L47) |

## Reproduce

Use [Lean 4.36.0](lean-toolchain) and the revisions in [lake-manifest.json](lake-manifest.json). From the repository root run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) checks the axiom dependencies of 24 theorems and prints the target. The target uses only `propext`, `Classical.choice` and `Quot.sound`. The construction uses classical choice. It is an existence proof.

## Sources and credit

[Erdős and Graham’s problem](https://www.erdosproblems.com/421) was already solved. See [Przemek Chojecki, *Distinct Consecutive Products*](https://arxiv.org/abs/2609.17543) and [Kyle Pratt’s exposition](https://www.erdosproblems.com/static/421-Pratt.pdf). [An earlier Lean formalization](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos421.lean#L121) is linked in Formal Conjectures. Draconitic Labs contributed the independent window construction and Lean proof in this repository.

The [statement](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/421.lean) and two [density definitions](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjecturesForMathlib/Data/Set/Density.lean) are from the Formal Conjectures Authors, under Apache 2.0. This development depends on [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

[Apache 2.0 license](LICENSE)
