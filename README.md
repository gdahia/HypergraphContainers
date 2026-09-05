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
condition, `Hypergraph.exists_containers_packaged`.

We also prove the paper's Theorem E, which interpolates between the cover container lemma
(Theorem A) and their hardcore container lemma (Theorem B):
`Hypergraph.exists_containers_interpolating`. For all $0 < p \le \delta < 1$ it produces
fingerprints $S$ with $\delta|S| \le p|V|$ whose containers $C$ carry a cover $\mathcal{G}$ of
$\mathcal{H}[C]$ on $C \setminus S$, by edges of size at least two, such that every independent
set $L$ of $\mathcal{G}$ satisfies
$\mathbb{P}(L \subseteq (C \setminus S)_p \mid (C \setminus S)_p \in \mathcal{I}(\mathcal{G}))
\ge (1-\delta)^{|L|} p^{|L|}$.

All three are also restated using only Mathlib's hypergraph API, with every auxiliary notion
spelled out inline, in [`Challenge.lean`](HypergraphContainers/Challenge.lean)
(`Combinatorics.Hypergraph.exists_containers_cover'`,
`Combinatorics.Hypergraph.exists_containers_packaged'` and
`Combinatorics.Hypergraph.exists_containers_interpolating'`).

## Container API

The shared data and containment properties live in `HypergraphContainers.Defs`:

* `Hypergraph.FingerprintCollection H` bundles fingerprints and a map choosing a fingerprint
  contained in each independent set.
* `Hypergraph.ContainerFamily H` bundles containers covering all independent sets.
* `Hypergraph.ContainerFingerprintFamily H` extends the fingerprint collection with a container
  map and the inclusion `I ⊆ container (fingerprint I)`. Its `toContainerFamily` forgets the
  fingerprints, and `sandwich` gives both inclusions for an independent set.

All three main theorems return `∃ F : Hypergraph.ContainerFingerprintFamily H, ...`, with the
fingerprint size bound and the theorem-specific container property quantified over
`S ∈ F.fingerprints`. For example, `obtain ⟨F, hF⟩ := Hypergraph.exists_containers_cover hV hH hp₀ hp`
provides the family; `F.fingerprint_mem I hI` and `F.sandwich hI` give its properties for an
independent set. The finite-set algorithms remain the underlying implementation, and the
expanded statements in `Challenge.lean` provide the unbundled mathematical formulation.

Theorem E measures almost independence with the `p`-random subset of a finite set. The relevant
infrastructure lives in [`Probability.lean`](HypergraphContainers/Probability.lean), which defines
`HypergraphContainers.prob p V 𝓐`, the probability that the `p`-random subset of `V` lies in `𝓐`,
and in `Hypergraph.indepProb`, the probability that the random subset of `V(H)` contains a given
set and is independent.

## Build

Install the Lean toolchain specified by `lean-toolchain`, then build the project:

```bash
lake exe cache get
lake build
```
