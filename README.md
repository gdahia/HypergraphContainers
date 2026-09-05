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

## Container API

The shared data and containment properties live in `HypergraphContainers.Defs`:

* `Hypergraph.FingerprintCollection H` bundles fingerprints and a map choosing a fingerprint
  contained in each independent set.
* `Hypergraph.ContainerFamily H` bundles containers covering all independent sets.
* `Hypergraph.ContainerFingerprintFamily H` extends the fingerprint collection with a container
  map and the inclusion `I ⊆ container (fingerprint I)`. Its `toContainerFamily` forgets the
  fingerprints, and `sandwich` gives both inclusions for an independent set.

Both main theorems return `∃ F : Hypergraph.ContainerFingerprintFamily H, ...`, with the
fingerprint size bound and the theorem-specific container property quantified over
`S ∈ F.fingerprints`. For example, `obtain ⟨F, hF⟩ := Hypergraph.exists_containers_cover hV hH hp₀ hp`
provides the family; `F.fingerprint_mem I hI` and `F.sandwich hI` give its properties for an
independent set. The finite-set algorithm remains the underlying implementation, and the
expanded statements in `Challenge.lean` provide the unbundled mathematical formulation.

## Build

Install the Lean toolchain specified by `lean-toolchain`, then build the project:

```bash
lake exe cache get
lake build
```
