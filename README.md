# HypergraphContainers

This project is a Lean 4 formalization of the proofs in
[Towards an optimal hypergraph container lemma](https://arxiv.org/abs/2408.06617)
by Marcelo Campos and Wojciech Samotij.

The paper gives two new hypergraph container lemmas. The *cover* container lemma shows that,
for every $r$-uniform hypergraph, the independent sets can be described by "fingerprints" whose
containers admit a small-weight cover by edges of size at least two. The *hardcore* container
lemma instead shows that the containers can be described so that a $p$-random subset is unlikely
to be independent, viewing independent sets as samples from a hard-core model; unlike the cover
lemma, it applies to arbitrary (not necessarily uniform) hypergraphs.

## Status

The formalization is in progress.
[`Defs.lean`](HypergraphContainers/Defs.lean) contains the supporting definitions (independent
sets, induced subhypergraphs, covers, $p$-weight, and $p$-random subsets), and
[`Challenge.lean`](HypergraphContainers/Challenge.lean) states the two container lemmas, both
currently proved by `sorry`.

## Building

Install the Lean toolchain specified by `lean-toolchain`, then run:

```shell
lake exe cache get
lake build
```
