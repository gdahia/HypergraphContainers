/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import HypergraphContainers.Cover

/-!
# The traditional (packaged) hypergraph container theorem

This file derives the traditional container theorem from the cover container lemma
`Hypergraph.exists_containers_cover` of Marcelo Campos and Wojciech Samotij, *Towards an optimal
hypergraph container lemma*
([Combinatorica 46, article 24 (2026)](https://link.springer.com/article/10.1007/s00493-026-00214-1)).

Both statements produce a container family for the independent sets of an `r`-uniform hypergraph
`H`; they differ in the notion of almost independence imposed on the containers. The cover lemma
asserts that `H[C]` has a small `p`-cover, whereas the packaged theorem asserts that `H[C]` has no
balanced subhypergraph. The latter is the form in which container theorems are usually applied,
since it removes the need to recurse.

## Main results

* `Hypergraph.HasSmallCover.hasNoBalancedSubhypergraph` : a hypergraph with a small `p`-cover has
  no `(p, r)`-balanced subhypergraph. This is the only mathematical content of the derivation.
* `Hypergraph.exists_containers_packaged` is the packaged container theorem (Theorem D); it is the
  cover container lemma with the almost-independence property of the containers weakened along the
  previous lemma, via `HypergraphContainers.ContainerFamily.ContainersSatisfy.mono`.

## References

* [M. Campos and W. Samotij, *Towards an optimal hypergraph container lemma*, Combinatorica 46,
  article 24 (2026)](https://link.springer.com/article/10.1007/s00493-026-00214-1)
-/

open scoped Hypergraph

namespace Hypergraph

variable {α : Type*}

open scoped Classical in
private lemma card_le_sum_filter_of_cover {β γ : Type*}
    (𝓢 : Finset β) (𝓖 : Finset γ) (R : γ → β → Prop)
    (hcov : ∀ F ∈ 𝓢, ∃ E ∈ 𝓖, R E F) :
    𝓢.card ≤ ∑ E ∈ 𝓖, {F ∈ 𝓢 | R E F}.card := by
  refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
  intro F hF
  obtain ⟨E, hE, hEF⟩ := hcov F hF
  exact Finset.mem_biUnion.2 ⟨E, hE, Finset.mem_filter.2 ⟨hF, hEF⟩⟩

/-- **A hypergraph with a small `p`-cover has no `(p, r)`-balanced subhypergraph.**

If `Hₛ` were a spanning subhypergraph of `H` with `Δ_ℓ(Hₛ) < p^(ℓ-1) e(Hₛ)/|V(H)|` for every
`2 ≤ ℓ ≤ r`, then a covering hypergraph `G` of `p`-weight at most `p|V(H)|` would give
`e(Hₛ) ≤ ∑_{E ∈ G} deg_{Hₛ} E < w_p(G) · e(Hₛ)/(p|V(H)|) ≤ e(Hₛ)`, a contradiction.

The hypothesis `2 ≤ r` is necessary: when `r ≤ 1` the range `ℓ ∈ {2, …, r}` is empty, so every
subhypergraph is vacuously balanced. -/
theorem HasSmallCover.hasNoBalancedSubhypergraph {H : Hypergraph α} (hV : V(H).Finite) {r : ℕ}
    (hr : 2 ≤ r) (hH : H.IsUniform r) {p : ℝ} (hp₀ : 0 < p) (hcov : H.HasSmallCover p) :
    H.HasNoBalancedSubhypergraph p r := by
  classical
  obtain ⟨G, hGV, hG2, hGcov, hGwt⟩ := hcov
  intro Hₛ hHₛV hHₛE hbal
  have hbal' : ∀ ℓ, 2 ≤ ℓ → ℓ ≤ r →
      (Hₛ.maxDegree ℓ : ℝ) < p ^ (ℓ - 1) * E(Hₛ).ncard / V(H).ncard := by
    intro ℓ h2 hℓ
    rw [← hHₛV]
    exact hbal ℓ h2 hℓ
  have hVsfin : V(Hₛ).Finite := hHₛV ▸ hV
  have hVGfin : V(G).Finite := hGV ▸ hV
  set 𝓢 : Finset (Set α) := (finite_edgeSet hVsfin).toFinset with h𝓢def
  set 𝓖 : Finset (Set α) := (finite_edgeSet hVGfin).toFinset with h𝓖def
  have h𝓢coe : (𝓢 : Set (Set α)) = E(Hₛ) := (finite_edgeSet hVsfin).coe_toFinset
  have h𝓖coe : (𝓖 : Set (Set α)) = E(G) := (finite_edgeSet hVGfin).coe_toFinset
  have hmem𝓢 : ∀ F, F ∈ 𝓢 ↔ F ∈ E(Hₛ) := fun F ↦ by rw [← Finset.mem_coe, h𝓢coe]
  have hmem𝓖 : ∀ E, E ∈ 𝓖 ↔ E ∈ E(G) := fun E ↦ by rw [← Finset.mem_coe, h𝓖coe]
  have hcard𝓢 : E(Hₛ).ncard = 𝓢.card := by rw [← h𝓢coe, Set.ncard_coe_finset]
  have hdeg : ∀ E : Set α, Hₛ.degree E = {F ∈ 𝓢 | E ⊆ F}.card := by
    intro E
    have hsep : {F ∈ E(Hₛ) | E ⊆ F} =
        (({F ∈ 𝓢 | E ⊆ F} : Finset (Set α)) : Set (Set α)) := by
      ext F
      simp [hmem𝓢 F]
    rw [degree_def, hsep, Set.ncard_coe_finset]
  have hpos : (0 : ℝ) < p ^ (2 - 1) * E(Hₛ).ncard / V(H).ncard :=
    lt_of_le_of_lt (Nat.cast_nonneg _) (hbal' 2 le_rfl hr)
  have hcpos : (0 : ℝ) < V(H).ncard := by
    rcases (Nat.cast_nonneg V(H).ncard : (0 : ℝ) ≤ _).lt_or_eq with h | h
    · exact h
    · rw [← h, div_zero] at hpos
      exact absurd hpos (lt_irrefl 0)
  have hepos : (0 : ℝ) < E(Hₛ).ncard := by
    rcases (Nat.cast_nonneg E(Hₛ).ncard : (0 : ℝ) ≤ _).lt_or_eq with h | h
    · exact h
    · rw [lt_div_iff₀ hcpos, zero_mul, ← h, mul_zero] at hpos
      exact absurd hpos (lt_irrefl 0)
  have h𝓢ne : 𝓢.Nonempty := by
    rw [← Finset.card_pos, ← hcard𝓢]
    exact_mod_cast hepos
  have h𝓖ne : 𝓖.Nonempty := by
    obtain ⟨F, hF⟩ := h𝓢ne
    obtain ⟨E, hE, -⟩ := hGcov F (hHₛE ((hmem𝓢 F).1 hF))
    exact ⟨E, (hmem𝓖 E).2 hE⟩
  have hstep1 : 𝓢.card ≤ ∑ E ∈ 𝓖, {F ∈ 𝓢 | E ⊆ F}.card := by
    apply card_le_sum_filter_of_cover 𝓢 𝓖 (· ⊆ ·)
    intro F hF
    obtain ⟨E, hE, hEF⟩ := hGcov F (hHₛE ((hmem𝓢 F).1 hF))
    exact ⟨E, (hmem𝓖 E).2 hE, hEF⟩
  have hstep2 : ∀ E ∈ 𝓖, ({F ∈ 𝓢 | E ⊆ F}.card : ℝ)
      < p ^ (E.ncard - 1) * E(Hₛ).ncard / V(H).ncard := by
    intro E hE
    by_cases hle : E.ncard ≤ r
    · rw [← hdeg E]
      apply lt_of_le_of_lt (Nat.cast_le.2 (degree_le_maxDegree hVsfin ?_ rfl))
        (hbal' E.ncard (hG2 E ((hmem𝓖 E).1 hE)) hle)
      rw [hHₛV, ← hGV]
      exact subset_vertexSet_of_mem_edgeSet ((hmem𝓖 E).1 hE)
    · have hzero : {F ∈ 𝓢 | E ⊆ F} = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro F hF hEF
        have hFH := hHₛE ((hmem𝓢 F).1 hF)
        apply hle
        rw [← hH F hFH]
        exact Set.ncard_le_ncard hEF (hV.subset (subset_vertexSet_of_mem_edgeSet hFH))
      rw [hzero, Finset.card_empty, Nat.cast_zero]
      exact div_pos (mul_pos (pow_pos hp₀ _) hepos) hcpos
  have hstep3 : ∑ E ∈ 𝓖, p ^ (E.ncard - 1) * E(Hₛ).ncard / V(H).ncard ≤ E(Hₛ).ncard := by
    have hsum : p * ∑ E ∈ 𝓖, p ^ (E.ncard - 1) = G.weight p := by
      rw [weight_eq_finset_sum 𝓖 h𝓖coe, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro E hE
      rw [← pow_succ', Nat.sub_add_cancel]
      exact le_trans (by norm_num) (hG2 E ((hmem𝓖 E).1 hE))
    have hle : ∑ E ∈ 𝓖, p ^ (E.ncard - 1) ≤ V(H).ncard := by
      apply le_of_mul_le_mul_left _ hp₀
      rw [hsum]
      exact hGwt
    rw [← Finset.sum_div, ← Finset.sum_mul, div_le_iff₀ hcpos]
    nlinarith
  apply (lt_irrefl (E(Hₛ).ncard : ℝ))
  apply (lt_of_le_of_lt ?_ (Finset.sum_lt_sum_of_nonempty h𝓖ne hstep2)).trans_le hstep3
  rw [hcard𝓢]
  exact_mod_cast hstep1

/-- **The traditional (packaged) hypergraph container theorem** (Theorem D).

Let `H` be an `r`-uniform hypergraph with `r ≥ 2` and a finite vertex set `V`. For every
`p ∈ (0, 1/(8r²)]` the independent sets of `H` admit a container family such that:

* every fingerprint is a set of at most `8r²p|V|` vertices of `H`;
* every container `C` is a set of vertices of `H` for which `H[C]` has no `(p, r)`-balanced
  subhypergraph, i.e. no `Hₛ ⊆ H[C]` with `Δ_ℓ(Hₛ) < p^(ℓ-1) e(Hₛ)/|C|` for all `ℓ ∈ {2, …, r}`.

The last item is the negation of the balanced supersaturation condition that would let one build a
small family of containers for the independent sets of `H[C]` by applying a basic container lemma
again: the containers are already as good as recursion could make them. This is what makes the
statement `packaged`, i.e. directly applicable without an explicit recursive procedure, in the
manner of [BalMorSam15, Theorem 2.2], [BalSam20, Theorem 1.6] and [SaxTho15, Corollary 3.6].

The hypothesis `2 ≤ r`, left implicit in the paper, is necessary; see
`Hypergraph.HasSmallCover.hasNoBalancedSubhypergraph`. -/
theorem exists_containers_packaged {H : Hypergraph α}
    (hV : V(H).Finite) {r : ℕ} (hr : 2 ≤ r) (hH : H.IsUniform r) {p : ℝ}
    (hp₀ : 0 < p) (hp : p ≤ 1 / (8 * r ^ 2)) :
    ∃ 𝒞 : H.ContainerFamily,
      𝒞.FingerprintsSatisfy (fun S ↦ S ⊆ V(H) ∧ (S.ncard : ℝ) ≤ 8 * r ^ 2 * p * V(H).ncard) ∧
      𝒞.ContainersSatisfy
        (fun C ↦ C ⊆ V(H) ∧ (H.induce C).HasNoBalancedSubhypergraph p r) := by
  obtain ⟨𝒞, hfing, hcont⟩ := exists_containers_cover hV hH hp₀ hp
  refine ⟨𝒞, hfing, hcont.mono fun C hC ↦ ⟨hC.1, ?_⟩⟩
  exact hC.2.hasNoBalancedSubhypergraph (hV.subset hC.1) hr (hH.induce C) hp₀

end Hypergraph
