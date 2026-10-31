/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Defs
public import HypergraphContainers.Sprinkle.Corollary

/-!
# The cover hypergraph container lemma

This file states, for hypergraphs, the cover container lemma with fingerprints of size
`O(q (log n)(log r) |V| / δ)`: the independent sets of an `r`-uniform hypergraph `H` on a finite
vertex set `V` can be described by a family `𝒮` of *fingerprints* together with maps
`g : ℐ(H) → 𝒮` and `f : 𝒮 → 2^V` such that `g I ⊆ I ⊆ f (g I)` for every independent set `I`, each
fingerprint is small, and each *container* `C = f S` carries a hypergraph of small `q`-weight, with
all edges nonempty, that covers `H[C]`.

It is obtained from the interpolating container lemma (Theorem E) of Marcelo Campos and
Wojciech Samotij, *Towards an optimal hypergraph container lemma*
([Combinatorica 46, article 24 (2026)](https://link.springer.com/article/10.1007/s00493-026-00214-1)),
by the sprinkling argument of `HypergraphContainers.Sprinkle`.

The fingerprint bound depends logarithmically on the uniformity `r`, with an additional factor
`log n`, in place of the factor `r²` of the paper's Theorem A. The price is that the cover is only
required to consist of nonempty sets rather than of edges with at least two vertices.

## Main results

* `Hypergraph.exists_containers_cover` : the container lemma.
* `Hypergraph.prob_indep_le_exp` : its probabilistic corollary, that a hypergraph all of whose
  covers by nonempty sets are heavy is exponentially unlikely to be independent in the `p`-random
  subset of its vertex set.

## References

* [M. Campos and W. Samotij, *Towards an optimal hypergraph container lemma*, Combinatorica 46,
  article 24 (2026)](https://link.springer.com/article/10.1007/s00493-026-00214-1)
-/

@[expose] public section

open scoped Hypergraph

open HypergraphContainers HypergraphContainers.Sprinkle

namespace Hypergraph

private theorem exists_containers_cover_raw {α : Type*} {H : Hypergraph α}
    (hV : V(H).Finite) {r : ℕ} (hH : H.IsUniform r) {q δ : ℝ}
    (hq₀ : 0 < q) (hqδ : q < δ) (hδ : δ < 1 / 2) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I ∈ H.indepSets, g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧
        (S.ncard : ℝ) ≤
          5000 * q * (1 + Real.log V(H).ncard) * (1 + Real.log r) * V(H).ncard / δ ∧
        ∃ G : Hypergraph α, V(G) = f S ∧ (∀ e ∈ E(G), e.Nonempty) ∧
          G.Covers (H.induce (f S)) ∧ G.weight q ≤ δ * q * (f S).ncard := by
  classical
  have hδ₀ : 0 < δ := hq₀.trans hqδ
  set V : Finset α := hV.toFinset with hVdef
  have hVcoe : (V : Set α) = V(H) := hV.coe_toFinset
  set toF : Set α → Finset α := fun s ↦ {v ∈ V | v ∈ s} with htoFdef
  have htoF : ∀ s ⊆ V(H), ((toF s : Finset α) : Set α) = s := by
    intro s hs
    ext x
    simp only [htoFdef, Finset.coe_filter, Set.mem_ofPred_eq, ← Finset.mem_coe, hVcoe]
    exact ⟨And.right, fun hx ↦ ⟨hs hx, hx⟩⟩
  have htoFfin : ∀ K : Finset α, K ⊆ V → toF (K : Set α) = K := by
    intro K hK
    ext x
    simp only [htoFdef, Finset.mem_filter, Finset.mem_coe]
    exact ⟨And.right, fun hx ↦ ⟨hK hx, hx⟩⟩
  set 𝓗₀ : Finset (Finset α) := {E ∈ V.powerset | (E : Set α) ∈ E(H)} with h𝓗₀def
  have hmem𝓗₀ : ∀ E : Finset α, E ∈ 𝓗₀ ↔ (E : Set α) ∈ E(H) := by
    intro E
    rw [h𝓗₀def, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨And.right, fun hE ↦ ⟨fun x hx ↦ ?_, hE⟩⟩
    rw [← Finset.mem_coe, hVcoe]
    exact Hypergraph.subset_vertexSet_of_mem_edgeSet hE hx
  have h𝓗₀unif : ∀ E ∈ 𝓗₀, E.card = r := by
    intro E hE
    rw [← Set.ncard_coe_finset]
    exact hH _ ((hmem𝓗₀ E).1 hE)
  obtain ⟨𝒮f, gf, ff, hmain, hfing⟩ :=
    exists_containers_cover_finset (V := V) (𝓗₀ := 𝓗₀)
      (fun E hE ↦ Finset.mem_powerset.1 (Finset.mem_filter.1 hE).1)
      (fun E hE ↦ (h𝓗₀unif E hE).le) hq₀ hqδ hδ
  have hindep : ∀ I ∈ H.indepSets, toF I ⊆ V ∧ ∀ E ∈ 𝓗₀, ¬ E ⊆ toF I := by
    intro I hI
    refine ⟨Finset.filter_subset .., ?_⟩
    intro E hE hEI
    apply hI.2 _ ((hmem𝓗₀ E).1 hE)
    rw [← htoF I hI.1]
    exact_mod_cast hEI
  refine ⟨(fun S : Finset α ↦ (S : Set α)) '' (𝒮f : Set (Finset α)),
    fun I ↦ ((gf (toF I) : Finset α) : Set α), fun S ↦ ((ff (toF S) : Finset α) : Set α),
    ?_, ?_⟩
  · intro I hI
    dsimp only
    obtain ⟨hmem, hsub, hsup⟩ := hmain (toF I) (hindep I hI).1 (hindep I hI).2
    refine ⟨⟨gf (toF I), hmem, rfl⟩, ?_, ?_⟩
    · exact (Finset.coe_subset.2 hsub).trans (htoF I hI.1).subset
    · rw [htoFfin _ (hfing _ hmem).1]
      exact (htoF I hI.1).symm.subset.trans (Finset.coe_subset.2 hsup)
  · rintro S ⟨Sf, hSf, rfl⟩
    dsimp only
    obtain ⟨hSV, hfV, hcard, 𝓕, h𝓕sub, h𝓕cov, h𝓕wt⟩ := hfing Sf hSf
    rw [htoFfin Sf hSV]
    refine ⟨by rw [← hVcoe]; exact_mod_cast hSV, ?_, ?_, ?_⟩
    · rw [← hVcoe]
      exact_mod_cast hfV
    · -- convert the round count into a logarithmic bound
      have hround := roundCount_le V.card r
      have hVR : (0 : ℝ) ≤ (V.card : ℝ) := Nat.cast_nonneg _
      have hq : (0 : ℝ) < q := hq₀
      have hstep : 640 * ((roundCount V.card r : ℕ) : ℝ) * q * V.card / δ
          ≤ 5000 * q * (1 + Real.log V.card) * (1 + Real.log r) * V.card / δ := by
        have hA1 : (1 : ℝ) ≤ 1 + Real.log V.card := one_le_one_add_log _
        have hB1 : (1 : ℝ) ≤ 1 + Real.log r := one_le_one_add_log _
        have hqn : (0 : ℝ) ≤ q * V.card := by positivity
        have hABqn : (0 : ℝ) ≤ (1 + Real.log V.card) * (1 + Real.log r) * (q * V.card) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) hqn
        have hnum : 640 * ((roundCount V.card r : ℕ) : ℝ) * q * V.card
            ≤ 5000 * q * (1 + Real.log V.card) * (1 + Real.log r) * V.card := by
          linarith [mul_le_mul_of_nonneg_right hround hqn, hABqn]
        have := mul_le_mul_of_nonneg_right hnum (le_of_lt (inv_pos.2 hδ₀))
        simpa [div_eq_mul_inv] using this
      rw [Set.ncard_coe_finset, ← hVcoe, Set.ncard_coe_finset]
      exact hcard.trans hstep
    · let G := Hypergraph.ofFinset (ff Sf) 𝓕 (fun E hE ↦ (h𝓕sub E hE).1)
      refine ⟨G, rfl, ?_, ?_, ?_⟩
      · intro e he
        obtain ⟨E, hE, rfl⟩ := Hypergraph.mem_edgeSet_ofFinset.1 he
        obtain ⟨x, hx⟩ := (h𝓕sub E hE).2
        exact ⟨x, hx⟩
      · intro e he
        have heV := Hypergraph.subset_vertexSet_of_mem_edgeSet he.1
        rw [← htoF e heV] at he ⊢
        obtain ⟨E, hE, hEe⟩ :=
          h𝓕cov (toF e) ((hmem𝓗₀ _).2 he.1) (Finset.coe_subset.1 he.2)
        refine ⟨(E : Set α), Hypergraph.mem_edgeSet_ofFinset.2 ⟨E, hE, rfl⟩, ?_⟩
        exact_mod_cast hEe
      · change (Hypergraph.ofFinset (ff Sf) 𝓕 _).weight q ≤ δ * q * ((ff Sf : Set α).ncard)
        rw [Hypergraph.weight_ofFinset, Set.ncard_coe_finset]
        exact h𝓕wt

/-- **The cover hypergraph container lemma.**

Let `H` be an `r`-uniform hypergraph with a finite vertex set `V`, and let `0 < q < δ < 1/2`.
There are a family `𝒮 ⊆ 2^V` of fingerprints and maps `g : ℐ(H) → 𝒮` and `f : 𝒮 → 2^V` such that:

* `g I ⊆ I ⊆ f (g I)` for every independent set `I` of `H`;
* every `S ∈ 𝒮` has `O(q (log |V|)(log r) |V| / δ)` elements;
* for every `S ∈ 𝒮`, the container `C = f S` carries a hypergraph `G` with `w_q(G) ≤ δq|C|` that
  covers `H[C]` and all of whose edges are nonempty.

The constant is made explicit and `1 + log` stands in place of `log` to handle small sizes. The
dependence on the uniformity is logarithmic, with an additional factor `log |V|`, rather than the
factor `r²` of the paper's Theorem A; the edges of the cover may in exchange be singletons, whereas
Theorem A gives at least two vertices per edge.

The requirement that the edges of `G` be nonempty is what makes the last item non-trivial: the
empty hypergraph covers nothing, and the hypergraph whose only edge is `∅` covers everything with
`q`-weight `1`.

The proof runs the sprinkling argument of `HypergraphContainers.Sprinkle` on the hypergraph
supplied by the interpolating container lemma (Theorem E),
`HypergraphContainers.exists_containers_interpolating_finset`. -/
theorem exists_containers_cover {α : Type*} {H : Hypergraph α}
    (hV : V(H).Finite) {r : ℕ} (hH : H.IsUniform r) {q δ : ℝ}
    (hq₀ : 0 < q) (hqδ : q < δ) (hδ : δ < 1 / 2) :
    ∃ F : ContainerFingerprintFamily H, ∀ S ∈ F.fingerprints,
      (S.ncard : ℝ) ≤
          5000 * q * (1 + Real.log V(H).ncard) * (1 + Real.log r) * V(H).ncard / δ ∧
      ∃ G : Hypergraph α, V(G) = F.container S ∧ (∀ e ∈ E(G), e.Nonempty) ∧
        G.Covers (H.induce (F.container S)) ∧ G.weight q ≤ δ * q * (F.container S).ncard := by
  obtain ⟨𝒮, g, f, hmain, hrest⟩ := exists_containers_cover_raw hV hH hq₀ hqδ hδ
  exact ⟨{
    fingerprints := 𝒮
    fingerprint := g
    fingerprint_subset_vertexSet := fun S hS ↦ (hrest S hS).1
    fingerprint_mem := fun I hI ↦ (hmain I hI).1
    fingerprint_subset := fun I hI ↦ (hmain I hI).2.1
    container := f
    container_subset_vertexSet := fun S hS ↦ (hrest S hS).2.1
    subset_container := fun I hI ↦ (hmain I hI).2.2
  }, fun S hS ↦ (hrest S hS).2.2⟩

/-- **A hypergraph with no light cover is rarely independent.**

Let `H` be a hypergraph of rank at most `r` with a finite vertex set `V`, let `0 < q < δ < 1/2`
and `0 < p < 1`, and suppose that

* every hypergraph on `V` with nonempty edges covering `H` has `q`-weight at least `2δq|V|`, and
* `10000 q (1 + log |V|)² (1 + log r) ≤ pδ²`.

Then `ℙ(V_p ∈ ℐ(H)) ≤ exp(-δp|V|/2)`.

The polylogarithmic factor in the second condition is the fingerprint size of
`Hypergraph.exists_containers_cover`: the fingerprints are so few that the union bound over
them survives the factor `exp(-δp|V|)` coming from the `δ|V|` vertices that every container
misses. -/
theorem prob_indep_le_exp {α : Type*} {H : Hypergraph α} (hV : V(H).Finite) {r : ℕ}
    (hH : ∀ e ∈ E(H), e.ncard ≤ r) {p q δ : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hqδ : q < δ) (hδ : δ < 1 / 2)
    (hq : 10000 * q * (1 + Real.log V(H).ncard) ^ 2 * (1 + Real.log r) ≤ p * δ ^ 2)
    (hcov : ∀ G : Hypergraph α, V(G) ⊆ V(H) → (∀ e ∈ E(G), e.Nonempty) → G.Covers H →
      2 * δ * q * V(H).ncard ≤ G.weight q) :
    H.indepProb p ∅ ≤ Real.exp (-(δ * p * V(H).ncard / 2)) := by
  classical
  set V : Finset α := hV.toFinset with hVdef
  have hVcoe : (V : Set α) = V(H) := hV.coe_toFinset
  have hnc : V(H).ncard = V.card := by rw [← hVcoe, Set.ncard_coe_finset]
  set toF : Set α → Finset α := fun s ↦ {v ∈ V | v ∈ s} with htoFdef
  have htoF : ∀ s ⊆ V(H), ((toF s : Finset α) : Set α) = s := by
    intro s hs
    ext x
    simp only [htoFdef, Finset.coe_filter, Set.mem_ofPred_eq, ← Finset.mem_coe, hVcoe]
    exact ⟨And.right, fun hx ↦ ⟨hs hx, hx⟩⟩
  set 𝓗₀ : Finset (Finset α) := {E ∈ V.powerset | (E : Set α) ∈ E(H)} with h𝓗₀def
  have hmem𝓗₀ : ∀ E : Finset α, E ∈ 𝓗₀ ↔ (E : Set α) ∈ E(H) := by
    intro E
    rw [h𝓗₀def, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨And.right, fun hE ↦ ⟨fun x hx ↦ ?_, hE⟩⟩
    rw [← Finset.mem_coe, hVcoe]
    exact Hypergraph.subset_vertexSet_of_mem_edgeSet hE hx
  have hsub : ∀ E ∈ 𝓗₀, E ⊆ V := fun E hE ↦
    Finset.mem_powerset.1 (Finset.mem_filter.1 hE).1
  have hrank : ∀ E ∈ 𝓗₀, E.card ≤ r := by
    intro E hE
    rw [← Set.ncard_coe_finset]
    exact hH _ ((hmem𝓗₀ E).1 hE)
  -- independent sets of `H` are exactly the independent members of `V.powerset`
  have hindep_iff : ∀ K : Finset α, H.IsIndep (K : Set α) ↔ K ∈ indep V 𝓗₀ := by
    intro K
    rw [mem_indep]
    constructor
    · rintro ⟨hKV, hK⟩
      refine ⟨?_, fun E hE hEK ↦ hK _ ((hmem𝓗₀ E).1 hE) (by exact_mod_cast hEK)⟩
      rw [← Finset.coe_subset, hVcoe]
      exact hKV
    · rintro ⟨hKV, hK⟩
      refine ⟨by rw [← hVcoe]; exact_mod_cast hKV, fun e he heK ↦ ?_⟩
      have heV : e ⊆ V(H) := Hypergraph.subset_vertexSet_of_mem_edgeSet he
      refine hK (toF e) ((hmem𝓗₀ _).2 (by rw [htoF e heV]; exact he)) ?_
      rw [← Finset.coe_subset, htoF e heV]
      exact heK
  -- the two ways of writing the probability agree
  have hbridge : H.indepProb p ∅ = prob p V (indep V 𝓗₀) := by
    have hset : {J : Set α | H.IsIndep J ∧ (∅ : Set α) ⊆ J}
        = (fun K : Finset α ↦ (K : Set α)) '' ↑(indep V 𝓗₀) := by
      ext J
      constructor
      · rintro ⟨hJ, -⟩
        refine ⟨toF J, Finset.mem_coe.2 ?_, htoF J hJ.1⟩
        rw [← hindep_iff, htoF J hJ.1]
        exact hJ
      · rintro ⟨K, hK, rfl⟩
        exact ⟨(hindep_iff K).2 (Finset.mem_coe.1 hK), Set.empty_subset _⟩
    rw [Hypergraph.indepProb_def, hset,
      finsum_mem_image (fun _ _ _ _ h ↦ Finset.coe_injective h), finsum_mem_coe_finset,
      prob_eq_sum_wgt]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [wgt, Set.ncard_coe_finset, ← hVcoe, ← Finset.coe_sdiff, Set.ncard_coe_finset]
  -- transport the hypothesis on covers
  have hcovF : ∀ 𝓖 : Finset (Finset α), (∀ E ∈ 𝓖, E ⊆ V) → (∀ E ∈ 𝓖, E.Nonempty) →
      (∀ F ∈ 𝓗₀, ∃ E ∈ 𝓖, E ⊆ F) → 2 * δ * q * V.card ≤ wt q 𝓖 := by
    intro 𝓖 h1 h2 h3
    have hG1 : V(Hypergraph.ofFinset V 𝓖 h1) ⊆ V(H) := by
      rw [Hypergraph.vertexSet_ofFinset, hVcoe]
    have hG2 : ∀ e ∈ E(Hypergraph.ofFinset V 𝓖 h1), e.Nonempty := by
      intro e he
      obtain ⟨E, hE, rfl⟩ := Hypergraph.mem_edgeSet_ofFinset.1 he
      obtain ⟨x, hx⟩ := h2 E hE
      exact ⟨x, hx⟩
    have hG3 : (Hypergraph.ofFinset V 𝓖 h1).Covers H := by
      intro e he
      have heV : e ⊆ V(H) := Hypergraph.subset_vertexSet_of_mem_edgeSet he
      obtain ⟨E, hE, hEe⟩ := h3 (toF e) ((hmem𝓗₀ _).2 (by rw [htoF e heV]; exact he))
      refine ⟨(E : Set α), Hypergraph.mem_edgeSet_ofFinset.2 ⟨E, hE, rfl⟩, ?_⟩
      rw [← htoF e heV]
      exact_mod_cast hEe
    have hw : (Hypergraph.ofFinset V 𝓖 h1).weight q = wt q 𝓖 := by
      rw [Hypergraph.weight_ofFinset]
      rfl
    have := hcov _ hG1 hG2 hG3
    rwa [hnc, hw] at this
  rw [hbridge, hnc]
  rw [hnc] at hq
  exact HypergraphContainers.Sprinkle.prob_indep_le_exp hsub hrank hp₀ hp₁ hq₀ hqδ hδ hq hcovF

/-- `Hypergraph.exists_containers_cover`, stated with Mathlib's `Hypergraph` API alone. -/
theorem exists_fingerprints_containers_cover {α : Type*} {H : Hypergraph α}
    (hV : V(H).Finite) {r : ℕ} (hH : ∀ e ∈ E(H), e.ncard = r) {q δ : ℝ}
    (hq₀ : 0 < q) (hqδ : q < δ) (hδ : δ < 1 / 2) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I ⊆ V(H), (∀ e ∈ E(H), ¬ e ⊆ I) → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧
        S.ncard ≤ 5000 * q * (1 + Real.log V(H).ncard) * (1 + Real.log r) * V(H).ncard / δ ∧
        ∃ G : Hypergraph α, V(G) = f S ∧ (∀ e ∈ E(G), e.Nonempty) ∧
          (∀ e ∈ E(H), e ⊆ f S → ∃ e' ∈ E(G), e' ⊆ e) ∧
          ∑ᶠ e ∈ E(G), q ^ e.ncard ≤ δ * q * (f S).ncard := by
  obtain ⟨F, hF⟩ := exists_containers_cover hV hH hq₀ hqδ hδ
  refine ⟨F.fingerprints, F.fingerprint, F.container, ?_, ?_⟩
  · intro I hIV hI
    exact ⟨F.fingerprint_mem I ⟨hIV, hI⟩, F.sandwich ⟨hIV, hI⟩⟩
  · intro S hS
    obtain ⟨hcard, G, hGV, hGne, hGcov, hGwt⟩ := hF S hS
    exact ⟨F.fingerprint_subset_vertexSet S hS, F.container_subset_vertexSet S hS, hcard, G, hGV,
      hGne, fun e he hsub ↦ hGcov e ⟨he, hsub⟩, hGwt⟩

/-- `Hypergraph.prob_indep_le_exp`, stated with Mathlib's `Hypergraph` API alone. -/
theorem finsum_prob_indep_le_exp {α : Type*} {H : Hypergraph α} (hV : V(H).Finite) {r : ℕ}
    (hH : ∀ e ∈ E(H), e.ncard ≤ r) {p q δ : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hqδ : q < δ) (hδ : δ < 1 / 2)
    (hq : 10000 * q * (1 + Real.log V(H).ncard) ^ 2 * (1 + Real.log r) ≤ p * δ ^ 2)
    (hcov : ∀ G : Hypergraph α, V(G) ⊆ V(H) → (∀ e ∈ E(G), e.Nonempty) →
      (∀ e ∈ E(H), ∃ e' ∈ E(G), e' ⊆ e) →
      2 * δ * q * V(H).ncard ≤ ∑ᶠ e ∈ E(G), q ^ e.ncard) :
    ∑ᶠ J ∈ {J : Set α | J ⊆ V(H) ∧ ∀ e ∈ E(H), ¬ e ⊆ J},
        p ^ J.ncard * (1 - p) ^ (V(H) \ J).ncard ≤
      Real.exp (-(δ * p * V(H).ncard / 2)) := by
  simpa [indepProb, IsIndep] using prob_indep_le_exp hV hH hp₀ hp₁ hq₀ hqδ hδ hq hcov

end Hypergraph
