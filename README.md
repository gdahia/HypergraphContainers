# HypergraphContainers

This repository contains the Lean 4 formalization of
[**Towards an optimal hypergraph container lemma**](https://link.springer.com/article/10.1007/s00493-026-00214-1),
by Marcelo Campos and Wojciech Samotij, published in _Combinatorica_ 46, article 24 (2026).
The [preprint](https://arxiv.org/abs/2408.06617) is also available on arXiv.

The main proof is the paper's *cover* container lemma (Theorem A), which shows that, for every
$r$-uniform hypergraph, the independent sets can be described by "fingerprints" whose containers
admit a small-weight cover by edges of size at least two, `Hypergraph.exists_containers_cover`.
Additionaly, we prove the traditional "packaged" container theorem (stated as Theorem D in their
paper) from it: no container carries a subhypergraph satisfying a balanced supersaturation
condition, `Hypergraph.exists_containers_packaged`. Both are also restated using only
Mathlib's hypergraph API, with every auxiliary notion spelled out inline, in
[`Challenge.lean`](HypergraphContainers/Challenge.lean)
(`Combinatorics.Hypergraph.exists_containers_cover'` and
`Combinatorics.Hypergraph.exists_containers_packaged'`).

## Build

Install the Lean toolchain specified by `lean-toolchain`, then build the project:

```bash
lake exe cache get
lake build
```
