# HypergraphContainers

This project is a Lean 4 formalization of the proofs in
[Towards an optimal hypergraph container lemma](https://arxiv.org/abs/2408.06617)
by Marcelo Campos and Wojciech Samotij.

The target is the paper's *cover* container lemma (Theorem A), which shows that, for every
$r$-uniform hypergraph, the independent sets can be described by "fingerprints" whose containers
admit a small-weight cover by edges of size at least two, together with the traditional
"packaged" container theorem (Theorem D) that the authors derive from it: no container carries a
subhypergraph satisfying a balanced supersaturation condition, which is the form in which
container theorems are usually applied.

## Status

Both theorems are **fully proved**: neither uses `sorry`, and each depends only on Lean's standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).

* [`Defs.lean`](HypergraphContainers/Defs.lean) contains the supporting definitions (independent
  sets, induced subhypergraphs, covers, $p$-weight, and degrees).
* [`Weight.lean`](HypergraphContainers/Weight.lean) develops weights, links and uniform parts of
  finite families of finite sets.
* [`Algorithm.lean`](HypergraphContainers/Algorithm.lean) implements and analyses the container
  algorithm of Campos and Samotij and proves the lemma for finite set families
  (`HypergraphContainers.exists_containers_finset`).
* [`Challenge.lean`](HypergraphContainers/Challenge.lean) states the two theorems, transfers the
  finite-family statement to hypergraphs, and derives the packaged theorem from the cover one.

The packaged container theorem (Theorem D) carries the hypothesis `2 ≤ r`, which the paper leaves
implicit but which is necessary: when `r ≤ 1` the range `ℓ ∈ {2, …, r}` is empty, so the balanced
supersaturation condition holds vacuously and the edgeless subhypergraph of `H[f S]` witnesses the
existential that the statement negates.

## Building

Install the Lean toolchain specified by `lean-toolchain`, then run:

```shell
lake exe cache get
lake build
```
