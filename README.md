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

## The container API

Both theorems are stated through a single parametric interface, defined in
[`Container.lean`](HypergraphContainers/Container.lean) for an arbitrary preordered type of
objects:

* `HypergraphContainers.FingerprintFamily 𝓘` — a family `𝒮` of *fingerprints* together with a map
  sending each object `I ∈ 𝓘` to a fingerprint `fingerprint I ∈ 𝒮` with `fingerprint I ≤ I`;
* `HypergraphContainers.ContainerFamily 𝓘` — the above together with a map sending each
  fingerprint to a *container*, subject to `I ≤ container (fingerprint I)`; its `containers` are
  the containers of its fingerprints, and `subset_iUnion_Icc` says that the intervals
  `[S, container S]` cover `𝓘`;
* `FingerprintsSatisfy P` and `ContainersSatisfy P` — every fingerprint, respectively every
  container, satisfies `P`. A container theorem is the assertion that a container family exists
  whose fingerprints are *small* and whose containers are *almost independent*, and these two
  predicates are all that varies between the theorems.

For hypergraphs, `Hypergraph.ContainerFamily H` is a container family for `H.indepSets`, and the
two notions of almost independence are `Hypergraph.HasSmallCover` (Theorem A) and
`Hypergraph.HasNoBalancedSubhypergraph` (Theorem D); the passage between them is
`Hypergraph.HasSmallCover.hasNoBalancedSubhypergraph`. The container lemma for finite families of
finite sets, `HypergraphContainers.exists_containers_finset`, is stated with the same interface
over `Finset`s and transported to hypergraphs along
`HypergraphContainers.ContainerFamily.comap`.

## Build

Install the Lean toolchain specified by `lean-toolchain`, then build the project:

```bash
lake exe cache get
lake build
```
