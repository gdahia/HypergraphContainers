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

The formalization is in progress.
[`Defs.lean`](HypergraphContainers/Defs.lean) contains the supporting definitions (independent
sets, induced subhypergraphs, covers, $p$-weight, and degrees), and
[`Challenge.lean`](HypergraphContainers/Challenge.lean) states the two theorems, both currently
proved by `sorry`.

## Building

Install the Lean toolchain specified by `lean-toolchain`, then run:

```shell
lake exe cache get
lake build
```
