# HypergraphContainers

This repository contains the Lean 4 formalization of
[**Towards an optimal hypergraph container lemma**](https://link.springer.com/article/10.1007/s00493-026-00214-1),
by Marcelo Campos and Wojciech Samotij, published in _Combinatorica_ 46, article 24 (2026).
The [preprint](https://arxiv.org/abs/2408.06617) is also available on arXiv.

The main proof is a *cover* container lemma, `Hypergraph.exists_containers_cover`, which is not a
result of the paper but an unpublished argument of Marcelo Campos, obtained from the paper's
Theorem E by sprinkling. For every $r$-uniform hypergraph and all $0 < q < \delta < 1/2$, the
independent sets can be described by "fingerprints" of size at most
$5000q(1+\log |V|)(1+\log r)|V|/\delta$ whose containers $C$ admit a cover of $\mathcal{H}[C]$ by
nonempty edges of $q$-weight at most $\delta q|C|$. The additive ones in the logarithms cover small
and empty vertex sets and small uniformities. The dependence on the uniformity is logarithmic,
against the factor $r^2$ of the paper's own cover container lemma (Theorem A); the price is that
the edges of the cover may be singletons rather than having at least two vertices. The proof in
[`Sprinkle/`](HypergraphContainers/Sprinkle) derives the density inequality, switching estimate,
and iterated cover construction from Theorem E. It uses $p=32q$ for the sampling parameter and an
explicit integer round schedule.

From it we prove the traditional "packaged" container theorem (stated as Theorem D in the paper),
`Hypergraph.exists_containers_packaged`: no container carries a subhypergraph satisfying a balanced
supersaturation condition. Because the cover above may contain singletons, whose degrees no
condition on $\Delta_\ell$ for $\ell \ge 2$ controls, the excluded subhypergraphs $\mathcal{H}_s$
are additionally required to satisfy $\Delta_1(\mathcal{H}_s) < \tau e(\mathcal{H}_s)/|C|$ for a
parameter $\tau$, and the fingerprint bound becomes
$5000\tau q(1+\log|V|)(1+\log r)|V|$. Since the degrees of $\mathcal{H}_s$ sum to
$r\,e(\mathcal{H}_s)$, the statement is vacuous unless $r < \tau$; taking $\tau = 2r$ asks that
$\mathcal{H}_s$ be nearly regular and gives fingerprints of size $O(rq(\log|V|)(\log r)|V|)$,
against the $8r^2p|V|$ of the paper.

We also prove the paper's Theorem E, which interpolates between its cover container lemma
(Theorem A) and its hardcore container lemma (Theorem B):
`Hypergraph.exists_containers_interpolating`. For all $0 < p \le \delta < 1$ it produces
fingerprints $S$ with $\delta|S| \le p|V|$ whose containers $C$ carry a cover $\mathcal{G}$ of
$\mathcal{H}[C]$ on $C \setminus S$, by edges of size at least two, such that every independent
set $L$ of $\mathcal{G}$ satisfies
$\mathbb{P}(L \subseteq (C \setminus S)_p \mid (C \setminus S)_p \in \mathcal{I}(\mathcal{G}))
\ge (1-\delta)^{|L|} p^{|L|}$.

The same unpublished argument gives a probability corollary, `Hypergraph.prob_indep_le_exp`. If
every cover of $\mathcal{H}$ by nonempty sets has $q$-weight at least $2\delta q|V|$, and
$10000\,q(1+\log|V|)^2(1+\log r) \le p\delta^2$, then
$\mathbb{P}(V_p \in \mathcal{I}(\mathcal{H})) \le \exp(-\delta p|V|/2)$. Every container then
misses at least $\delta|V|$ vertices, so each of the few fingerprints contributes at most
$\exp(-\delta p|V|)$ to the union bound.

Finally, the paper's own cover container lemma, Theorem A, is derived from Theorem E by the
second-moment argument of Section 5.3 of the paper: `Hypergraph.exists_containers_cover_two_le`.
For an $r$-uniform hypergraph and $0 < p \le 1/(8r^2)$, the fingerprints have at most
$8r^2p|V|$ elements and every container $C$ carries a cover of $\mathcal{H}[C]$ by edges of size
at least two and $p$-weight at most $p|C|$. The cover keeps the inclusion-minimal edges of the
cover of Theorem E with at most $r$ vertices. The second-moment estimate uses the factor
$(2r)^t$ and the bound $(1 + 1/(2r))^r < e^{1/2} < 7/4$, where the paper prints $(8r)^t$ and
$3/2$; the contradiction survives. This is the form of the container lemma used in
[*An exponential upper bound for induced Ramsey numbers*](https://arxiv.org/abs/2509.22629),
whose formalization depends on this repository.

The first four are also restated using only Mathlib's hypergraph API, with every auxiliary notion
spelled out inline, in [`Challenge.lean`](HypergraphContainers/Challenge.lean)
(`Combinatorics.Hypergraph.exists_containers_cover'`,
`Combinatorics.Hypergraph.exists_containers_packaged'`,
`Combinatorics.Hypergraph.exists_containers_interpolating'` and
`Combinatorics.Hypergraph.prob_indep_le_exp'`), and Theorem A is restated there with the project's
notions as `Combinatorics.Hypergraph.exists_containers_cover_two_le'`.

## Container API

The shared data and containment properties live in `HypergraphContainers.Defs`:

* `Hypergraph.FingerprintCollection H` bundles fingerprints and a map choosing a fingerprint
  contained in each independent set.
* `Hypergraph.ContainerFamily H` bundles containers covering all independent sets.
* `Hypergraph.ContainerFingerprintFamily H` extends the fingerprint collection with a container
  map and the inclusion `I ⊆ container (fingerprint I)`. Its `toContainerFamily` forgets the
  fingerprints, and `sandwich` gives both inclusions for an independent set.

All three container theorems return `∃ F : Hypergraph.ContainerFingerprintFamily H, ...`, with the
fingerprint size bound and the theorem-specific container property quantified over
`S ∈ F.fingerprints`. For example,
`obtain ⟨F, hF⟩ := Hypergraph.exists_containers_cover hV hH hq₀ hqδ hδ`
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
lake lint
```
