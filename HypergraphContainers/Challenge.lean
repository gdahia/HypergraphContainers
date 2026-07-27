/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import HypergraphContainers.Defs

/-!
# Two hypergraph container lemmas

This file states the two hypergraph container lemmas of Marcelo Campos and Wojciech Samotij,
*Towards an optimal hypergraph container lemma*
([arXiv:2408.06617](https://arxiv.org/abs/2408.06617)).

Both lemmas say that the independent sets of a hypergraph `H` on a finite vertex set `V` can be
described by a family `𝒮` of *fingerprints* together with maps `g : ℐ(H) → 𝒮` and `f : 𝒮 → 2^V`
such that `g I ⊆ I ⊆ f (g I)` for every independent set `I`, each fingerprint is small, and each
*container* `C = f S` is *almost independent*. The two lemmas differ in the notion of almost
independence that they use.

* `Combinatorics.Hypergraph.exists_containers_cover` (Theorem 1.1, the *cover* container lemma) is
  stated for `r`-uniform hypergraphs and asserts that `H[C]` is covered by a hypergraph of small
  `p`-weight all of whose edges have at least two vertices.
* `Combinatorics.Hypergraph.exists_containers_hardcore` (Theorem 1.2, the *hardcore* container
  lemma) makes no uniformity assumption and asserts instead that the `p`-random subset of `C`,
  together with `S`, is independent with probability at least `(1 - p) ^ (δ * |C \ S|)`.

## References

* [M. Campos and W. Samotij, *Towards an optimal hypergraph container lemma*][CamSam24]
-/

open scoped Hypergraph

/-- **The cover hypergraph container lemma**.

Let `H` be an `r`-uniform hypergraph with a finite vertex set `V`. For every `p ∈ (0, 1/(8r²)]`
there are a family `𝒮 ⊆ 2^V` of fingerprints and maps `g : ℐ(H) → 𝒮` and `f : 𝒮 → 2^V` such that:

* `g I ⊆ I ⊆ f (g I)` for every independent set `I` of `H`;
* every `S ∈ 𝒮` has at most `8r²p|V|` elements;
* for every `S ∈ 𝒮`, the container `C = f S` carries a hypergraph `G` with `w_p(G) ≤ p|C|` that
  covers `H[C]` and all of whose edges have at least two vertices.

The condition that the edges of `G` have at least two vertices is what makes the last item
non-trivial: every hypergraph on `C` is covered by the hypergraph of singletons, whose `p`-weight
is exactly `p|C|`. -/
theorem Combinatorics.Hypergraph.exists_containers_cover {α : Type*} {H : Hypergraph α}
    (hV : V(H).Finite) {r : ℕ} (hH : H.IsUniform r) {p : ℝ}
    (hp₀ : 0 < p) (hp : p ≤ 1 / (8 * r ^ 2)) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I ∈ H.indepSets, g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧
        (S.ncard : ℝ) ≤ 8 * r ^ 2 * p * V(H).ncard ∧
        ∃ G : Hypergraph α, V(G) = f S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧
          G.Covers (H.induce (f S)) ∧ G.weight p ≤ p * (f S).ncard := by
  sorry

/-- **The hardcore hypergraph container lemma**.

Let `H` be a hypergraph with a finite vertex set `V`, not necessarily uniform. For all reals
`0 < p ≤ δ < 1` there are a family `𝒮 ⊆ 2^V` of fingerprints and maps `g : ℐ(H) → 𝒮` and
`f : 𝒮 → 2^V` such that:

* `g I ⊆ I ⊆ f (g I)` for every independent set `I` of `H`;
* every `S ∈ 𝒮` has at most `p|V|/δ` elements;
* for every `S ∈ 𝒮`, writing `C = f S` and letting `C_p` be the `p`-random subset of `C`, we have
  `ℙ(S ∪ C_p ∈ ℐ(H)) ≥ (1 - p) ^ (δ|C \ S|)`.

The proof views independent sets as samples from a hard-core model, whence the name. -/
theorem Combinatorics.Hypergraph.exists_containers_hardcore {α : Type*} {H : Hypergraph α}
    (hV : V(H).Finite) {p δ : ℝ} (hp₀ : 0 < p) (hpδ : p ≤ δ) (hδ : δ < 1) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I ∈ H.indepSets, g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧
        (S.ncard : ℝ) ≤ p * V(H).ncard / δ ∧
        (1 - p) ^ (δ * ((f S \ S).ncard : ℝ)) ≤
          (f S).randomSubsetProb p fun T ↦ H.IsIndep (S ∪ T) := by
  sorry
