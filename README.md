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

## The asymmetric multipartite container lemma

The directory [`Asymmetric`](HypergraphContainers/Asymmetric) formalizes the accompanying note
[`asymmetric-container-cover-note.tex`](asymmetric-container-cover-note.tex), *Asymmetric
multipartite containers from covers*, which gives a cover-based proof of the multipartite
asymmetric container lemma used by Campos, Coulson, Serra and Wötzel.

* `AsymmetricContainers.exists_asymmetric_containers`
  ([`Main.lean`](HypergraphContainers/Asymmetric/Main.lean)) is Theorem 2.1 of the note: for a
  nonempty `(1, …, 1, r₀)`-bounded `r`-partite hypergraph satisfying the asymmetric codegree
  condition, the independent sets missing at most `m` vertices of the last class have small
  fingerprints whose containers shrink one of the classes.
  `AsymmetricContainers.exists_asymmetric_containers_one` is Corollary 3.2, the `r₀ = 1` form used
  for sets with small product set.
* `AsymmetricContainers.exists_asymmetric_containerFamily`
  ([`Family.lean`](HypergraphContainers/Asymmetric/Family.lean)) restates Theorem 2.1 through the
  container API above: the traces of the independent sets on the classes, ordered componentwise by
  inclusion, admit a `ContainerFamily` whose fingerprints are small and whose containers shrink a
  class. `AsymmetricContainers.exists_asymmetric_containerFamily_finset` transports it along
  `HypergraphContainers.ContainerFamily.comap` to a container family for the independent sets
  themselves, ordered by inclusion.
* `AsymmetricContainers.exists_productSet_containers`
  ([`SumsetCount.lean`](HypergraphContainers/Asymmetric/SumsetCount.lean)) is Proposition 4.2, the
  product-set container family that the additive application uses.

The proof follows the note: `Round.lean` implements and analyses one round of the ordered cover
descent, `Ceiling.lean` and `Descent.lean` iterate it along a profile path, and `Main.lean`
assembles the container family, including the determinacy argument that makes the container a
function of the fingerprint; `Family.lean` repackages it through the container API.
`Sumset.lean`, `SumsetTree.lean` and `SumsetCount.lean` carry out the additive application: the
product-set hypergraph and its codegree condition, the container tree, and the count of its
leaves.

Both this descent and the algorithm of `Algorithm.lean` are instances of a single abstraction,
`HypergraphContainers.Interrogation`
([`Interrogation.lean`](HypergraphContainers/Interrogation.lean)): a process that repeatedly
probes a set of vertices and branches on whether the probe lies inside an unknown input. Its
`Interrogation.run_congr` is the determinacy statement both proofs use — two inputs that agree on
the answers recorded along a run produce the same run.

The two developments also share their combinatorial layer.
`HypergraphContainers.codeg` ([`Weight.lean`](HypergraphContainers/Weight.lean)) is the codegree
of a set in a family, the unweighted case of the link weight `lwt`; the descent's
`AsymmetricContainers.deg` is that codegree guarded by disjointness from the already-resolved
vertices (`AsymmetricContainers.deg_eq`). Likewise `HypergraphContainers.indepFinsets` is the
independence predicate that `AsymmetricContainers.indepSets` cuts down by its slack condition
(`AsymmetricContainers.mem_indepSets'`).

## Build

Install the Lean toolchain specified by `lean-toolchain`, then build the project:

```bash
lake exe cache get
lake build
```
