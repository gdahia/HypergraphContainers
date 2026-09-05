/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The `p`-random subset of a finite set

The container lemma that interpolates between the cover and the hardcore container lemmas of
Campos and Samotij, *Towards an optimal hypergraph container lemma*
([Combinatorica 46, article 24 (2026)](https://link.springer.com/article/10.1007/s00493-026-00214-1)),
measures how independent a container is by a property of the `p`-random subset of its vertices.
This file develops the small amount of infrastructure that the corresponding algorithm needs.

Everything is finite: the vertex set is a `Finset α` and a family of sets is a
`Finset (Finset α)`. The `p`-random subset `V_p` of `V` contains each vertex of `V` independently
with probability `p`, so it takes the value `J ⊆ V` with probability `p ^ |J| * (1 - p) ^ |V \ J|`.
Rather than building a measure, we define `prob p V 𝓐` to be the corresponding finite sum; the
sanity check that this is a probability is `HypergraphContainers.prob_powerset`.

## Main definitions

* `HypergraphContainers.prob p V 𝓐` : the probability `ℙ(V_p ∈ 𝓐)`.
* `HypergraphContainers.indep V 𝓗` : the family `ℐ(𝓗)` of subsets of `V` containing no member
  of `𝓗`.
* `HypergraphContainers.sdiffEdges L 𝓗` : the family `∂*_L(𝓗) = {E \ L : E ∈ 𝓗}`, whose
  independent sets are the sets `J` with `J ∪ L ∈ ℐ(𝓗)`.

## Main results

* `HypergraphContainers.prob_indep_sdiffEdges` : the identity
  `ℙ(L ⊆ V_p ∈ ℐ(𝓗)) = p ^ |L| * ℙ(V_p ∈ ℐ(∂*_L 𝓗))`, which drives the analysis of the
  algorithm.
* `HypergraphContainers.card_le_of_pow_le_pow` : if `(1 - p) ^ |V| ≤ (1 - δ) ^ k` and
  `0 < p ≤ δ < 1`, then `δ * k ≤ p * |V|`. This is where Bernoulli's inequality enters.
-/

open Finset

namespace HypergraphContainers

variable {α : Type*} [DecidableEq α] {p : ℝ} {V W L J E : Finset α} {𝓐 𝓑 𝓗 𝓖 : Finset (Finset α)}

/-! ### The distribution of the `p`-random subset -/

/-- The probability `ℙ(V_p ∈ 𝓐)` that the `p`-random subset `V_p` of `V`, which contains each
vertex of `V` independently with probability `p`, belongs to the family `𝓐`. Only the members of
`𝓐` that are subsets of `V` contribute a meaningful term. -/
noncomputable def prob (p : ℝ) (V : Finset α) (𝓐 : Finset (Finset α)) : ℝ :=
  ∑ J ∈ 𝓐, p ^ J.card * (1 - p) ^ (V \ J).card

lemma prob_def (p : ℝ) (V : Finset α) (𝓐 : Finset (Finset α)) :
    prob p V 𝓐 = ∑ J ∈ 𝓐, p ^ J.card * (1 - p) ^ (V \ J).card := rfl

@[simp]
lemma prob_empty (p : ℝ) (V : Finset α) : prob p V ∅ = 0 := Finset.sum_empty

/-- The `p`-random subset of `V` is a subset of `V`, so the total mass is one. -/
@[simp]
lemma prob_powerset (p : ℝ) (V : Finset α) : prob p V V.powerset = 1 := by
  have h := Finset.prod_add (fun _ : α ↦ p) (fun _ : α ↦ 1 - p) V
  simp only [prod_const] at h
  rw [prob_def, ← h]
  simp

lemma prob_nonneg (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (V : Finset α) (𝓐 : Finset (Finset α)) :
    0 ≤ prob p V 𝓐 :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

lemma prob_mono (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (h : 𝓐 ⊆ 𝓑) : prob p V 𝓐 ≤ prob p V 𝓑 :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ by positivity

lemma prob_pos (hp₀ : 0 < p) (hp₁ : p < 1) (h : 𝓐.Nonempty) : 0 < prob p V 𝓐 :=
  Finset.sum_pos (fun _ _ ↦ by positivity) h

/-! ### Independent sets -/

/-- The family `ℐ(𝓗)` of subsets of the vertex set `V` that contain no member of `𝓗`. -/
def indep (V : Finset α) (𝓗 : Finset (Finset α)) : Finset (Finset α) :=
  {J ∈ V.powerset | ∀ E ∈ 𝓗, ¬ E ⊆ J}

@[simp]
lemma mem_indep : J ∈ indep V 𝓗 ↔ J ⊆ V ∧ ∀ E ∈ 𝓗, ¬ E ⊆ J := by
  rw [indep, Finset.mem_filter, Finset.mem_powerset]

lemma indep_subset_powerset : indep V 𝓗 ⊆ V.powerset := Finset.filter_subset ..

lemma empty_mem_indep (h : ∅ ∉ 𝓗) : ∅ ∈ indep V 𝓗 :=
  mem_indep.2 ⟨Finset.empty_subset _, fun _ hE hsub ↦ h (Finset.subset_empty.1 hsub ▸ hE)⟩

lemma indep_nonempty (h : ∅ ∉ 𝓗) : (indep V 𝓗).Nonempty := ⟨∅, empty_mem_indep h⟩

/-- Adding edges shrinks the family of independent sets; more generally, so does replacing every
edge by a subset of it. -/
lemma indep_subset_indep (h : ∀ E ∈ 𝓗, ∃ F ∈ 𝓖, F ⊆ E) : indep V 𝓖 ⊆ indep V 𝓗 := by
  intro J hJ
  obtain ⟨hJV, hJ⟩ := mem_indep.1 hJ
  refine mem_indep.2 ⟨hJV, fun E hE hEJ ↦ ?_⟩
  obtain ⟨F, hF, hFE⟩ := h E hE
  exact hJ F hF (hFE.trans hEJ)

/-- The `p`-random subset of `V` is empty with probability `(1 - p) ^ |V|`, and the empty set is
independent as soon as `∅` is not an edge. -/
lemma pow_card_le_prob_indep (hp₀ : 0 < p) (hp₁ : p < 1) (h : ∅ ∉ 𝓗) (V : Finset α) :
    (1 - p) ^ V.card ≤ prob p V (indep V 𝓗) := by
  refine le_trans (le_of_eq ?_)
    (Finset.single_le_sum (f := fun J ↦ p ^ J.card * (1 - p) ^ (V \ J).card)
      (fun J _ ↦ by positivity) (empty_mem_indep h))
  simp

/-! ### Removing a set from every edge -/

/-- The family `∂*_L(𝓗) = {E \ L : E ∈ 𝓗}`, obtained by removing the vertices of `L` from every
edge of `𝓗`. A set `J` is independent in it exactly when `J ∪ L` is independent in `𝓗`. -/
def sdiffEdges (L : Finset α) (𝓗 : Finset (Finset α)) : Finset (Finset α) := 𝓗.image (· \ L)

@[simp]
lemma mem_sdiffEdges {F : Finset α} : F ∈ sdiffEdges L 𝓗 ↔ ∃ E ∈ 𝓗, E \ L = F :=
  Finset.mem_image

lemma exists_subset_mem_sdiffEdges (hE : E ∈ 𝓗) : ∃ F ∈ sdiffEdges L 𝓗, F ⊆ E :=
  ⟨E \ L, mem_sdiffEdges.2 ⟨E, hE, rfl⟩, Finset.sdiff_subset⟩

/-- Removing `L` from an edge leaves it inside `J` exactly when the edge lies in `J ∪ L`. -/
lemma sdiff_subset_union_right {E : Finset α} : E \ L ⊆ J ↔ E ⊆ J ∪ L := by
  rw [Finset.union_comm, ← Finset.sup_eq_union]
  exact sdiff_le_iff

lemma mem_indep_sdiffEdges (hLV : L ⊆ V) :
    J ∈ indep V (sdiffEdges L 𝓗) ↔ J ⊆ V ∧ J ∪ L ∈ indep V 𝓗 := by
  simp only [mem_indep, mem_sdiffEdges, Finset.union_subset_iff]
  constructor
  · rintro ⟨hJV, h⟩
    exact ⟨hJV, ⟨hJV, hLV⟩, fun E hE hEJL ↦ h _ ⟨E, hE, rfl⟩ (sdiff_subset_union_right.2 hEJL)⟩
  · rintro ⟨hJV, -, h⟩
    exact ⟨hJV, by rintro _ ⟨E, hE, rfl⟩ hsub; exact h E hE (sdiff_subset_union_right.1 hsub)⟩

/-! ### Conditioning and marginalising -/

/-- The probability weight of `J` in `V` factors along the partition of `V` into `V \ W` and `W`. -/
lemma pow_mul_pow_sdiff_eq (hWV : W ⊆ V) (p : ℝ) (J : Finset α) :
    p ^ J.card * (1 - p) ^ (V \ J).card
      = (p ^ (J \ W).card * (1 - p) ^ ((V \ W) \ (J \ W)).card) *
        (p ^ (J ∩ W).card * (1 - p) ^ (W \ (J ∩ W)).card) := by
  have hcard : J.card = (J \ W).card + (J ∩ W).card :=
    (Finset.card_sdiff_add_card_inter J W).symm
  have hsplit : V \ J = ((V \ W) \ (J \ W)) ∪ (W \ (J ∩ W)) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    exact ⟨fun h ↦ by by_cases hx : x ∈ W <;> tauto,
      fun h ↦ by rcases h with h | h; exacts [⟨h.1.1, fun hxJ ↦ h.2 ⟨hxJ, h.1.2⟩⟩,
        ⟨hWV h.1, fun hxJ ↦ h.2 ⟨hxJ, h.1⟩⟩]⟩
  have hdisj : Disjoint ((V \ W) \ (J \ W)) (W \ (J ∩ W)) :=
    Finset.disjoint_left.2 fun x hx hx' ↦ (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hx).1).2
      (Finset.mem_sdiff.1 hx').1
  rw [hcard, hsplit, Finset.card_union_of_disjoint hdisj, pow_add, pow_add]
  ring

/-- **Restricting the ground set.** If every member of `𝓐` avoids `V \ W`, then sampling from `V`
and from `W` give the same probabilities up to the constant factor `(1 - p) ^ |V \ W|` recording
that the vertices outside `W` were not sampled. -/
lemma prob_eq_pow_mul_prob (hWV : W ⊆ V) (h𝓐 : ∀ J ∈ 𝓐, J ⊆ W) (p : ℝ) :
    prob p V 𝓐 = (1 - p) ^ (V \ W).card * prob p W 𝓐 := by
  rw [prob_def, prob_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  have hsplit : V \ J = (V \ W) ∪ (W \ J) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun h ↦ by by_cases hx : x ∈ W <;> tauto,
      fun h ↦ by rcases h with h | h; exacts [⟨h.1, fun hxJ ↦ h.2 (h𝓐 J hJ hxJ)⟩, ⟨hWV h.1, h.2⟩]⟩
  have hdisj : Disjoint (V \ W) (W \ J) :=
    Finset.disjoint_left.2 fun x hx hx' ↦ (Finset.mem_sdiff.1 hx).2 (Finset.mem_sdiff.1 hx').1
  rw [hsplit, Finset.card_union_of_disjoint hdisj, pow_add]
  ring

/-- **Marginalising over `W`.** If membership in `𝓐` does not depend on the intersection with `W`,
then sampling the vertices of `W` contributes nothing: the probability that `V_p ∈ 𝓐` equals the
probability that `(V \ W)_p` lies in the part of `𝓐` that avoids `W`. -/
lemma prob_eq_prob_sdiff (hWV : W ⊆ V) (h𝓐V : ∀ J ∈ 𝓐, J ⊆ V)
    (h𝓐 : ∀ J ⊆ V, (J ∈ 𝓐 ↔ J \ W ∈ 𝓐)) (p : ℝ) :
    prob p V 𝓐 = prob p (V \ W) {K ∈ 𝓐 | K ⊆ V \ W} := by
  classical
  have hprod : prob p V 𝓐 = ∑ x ∈ {K ∈ 𝓐 | K ⊆ V \ W} ×ˢ W.powerset,
      (p ^ x.1.card * (1 - p) ^ ((V \ W) \ x.1).card) *
        (p ^ x.2.card * (1 - p) ^ (W \ x.2).card) := by
    rw [prob_def]
    refine Finset.sum_nbij' (i := fun J ↦ (J \ W, J ∩ W)) (j := fun x ↦ x.1 ∪ x.2) ?_ ?_ ?_ ?_ ?_
    · intro J hJ
      exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨(h𝓐 J (h𝓐V J hJ)).1 hJ,
        Finset.sdiff_subset_sdiff (h𝓐V J hJ) le_rfl⟩,
        Finset.mem_powerset.2 Finset.inter_subset_right⟩
    · rintro ⟨K, M⟩ hx
      obtain ⟨hK, hM⟩ := Finset.mem_product.1 hx
      obtain ⟨hK𝓐, hKV⟩ := Finset.mem_filter.1 hK
      have hMW : M ⊆ W := Finset.mem_powerset.1 hM
      have hKW : Disjoint K W :=
        Finset.disjoint_left.2 fun x hx ↦ (Finset.mem_sdiff.1 (hKV hx)).2
      have hsub : K ∪ M ⊆ V :=
        Finset.union_subset (hKV.trans Finset.sdiff_subset) (hMW.trans hWV)
      refine (h𝓐 _ hsub).2 ?_
      rwa [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hKW,
        Finset.sdiff_eq_empty_iff_subset.2 hMW, Finset.union_empty]
    · intro J _
      exact Finset.sdiff_union_inter J W
    · rintro ⟨K, M⟩ hx
      obtain ⟨hK, hM⟩ := Finset.mem_product.1 hx
      have hMW : M ⊆ W := Finset.mem_powerset.1 hM
      have hKW : Disjoint K W :=
        Finset.disjoint_left.2 fun x hx ↦ (Finset.mem_sdiff.1 ((Finset.mem_filter.1 hK).2 hx)).2
      have h₁ : (K ∪ M) \ W = K := by
        rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hKW,
          Finset.sdiff_eq_empty_iff_subset.2 hMW, Finset.union_empty]
      have h₂ : (K ∪ M) ∩ W = M := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hMW,
          Finset.disjoint_iff_inter_eq_empty.1 hKW, Finset.empty_union]
      rw [h₁, h₂]
    · intro J _
      exact pow_mul_pow_sdiff_eq hWV p J
  have hone : ∑ M ∈ W.powerset, p ^ M.card * (1 - p) ^ (W \ M).card = 1 := prob_powerset p W
  rw [hprod, Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum, hone, mul_one, prob_def]

/-- **Conditioning on `L ⊆ V_p`.** The probability that the `p`-random subset of `V` contains `L`
and is independent in `𝓗` equals `p ^ |L|` times the probability that it is independent in
`∂*_L 𝓗`.

Indeed, `J ↦ J \ L` matches the independent sets of `𝓗` containing `L` with the independent sets
of `∂*_L 𝓗` that avoid `L`, and the independent sets of `∂*_L 𝓗` are insensitive to `L`. -/
lemma prob_indep_sdiffEdges (hLV : L ⊆ V) (p : ℝ) (𝓗 : Finset (Finset α)) :
    prob p V {J ∈ indep V 𝓗 | L ⊆ J} = p ^ L.card * prob p V (indep V (sdiffEdges L 𝓗)) := by
  classical
  have hfree : ∀ J ⊆ V, (J ∈ indep V (sdiffEdges L 𝓗) ↔ J \ L ∈ indep V (sdiffEdges L 𝓗)) := by
    intro J hJV
    rw [mem_indep_sdiffEdges hLV, mem_indep_sdiffEdges hLV, Finset.sdiff_union_self_eq_union]
    exact ⟨fun h ↦ ⟨Finset.sdiff_subset.trans hJV, h.2⟩, fun h ↦ ⟨hJV, h.2⟩⟩
  rw [prob_eq_prob_sdiff hLV (fun _ hJ ↦ (mem_indep.1 hJ).1) hfree p, prob_def, prob_def,
    Finset.mul_sum]
  refine Finset.sum_nbij' (i := fun J ↦ J \ L) (j := fun K ↦ K ∪ L) ?_ ?_ ?_ ?_ ?_
  · intro J hJ
    obtain ⟨hJ, hLJ⟩ := Finset.mem_filter.1 hJ
    refine Finset.mem_filter.2 ⟨(mem_indep_sdiffEdges hLV).2
      ⟨Finset.sdiff_subset.trans (mem_indep.1 hJ).1, ?_⟩,
      Finset.sdiff_subset_sdiff (mem_indep.1 hJ).1 le_rfl⟩
    rwa [Finset.sdiff_union_of_subset hLJ]
  · intro K hK
    obtain ⟨hK, -⟩ := Finset.mem_filter.1 hK
    exact Finset.mem_filter.2 ⟨((mem_indep_sdiffEdges hLV).1 hK).2, Finset.subset_union_right⟩
  · intro J hJ
    exact Finset.sdiff_union_of_subset (Finset.mem_filter.1 hJ).2
  · intro K hK
    have : Disjoint K L :=
      Finset.disjoint_left.2 fun x hx ↦ (Finset.mem_sdiff.1 ((Finset.mem_filter.1 hK).2 hx)).2
    rw [Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint this]
  · intro J hJ
    obtain ⟨hJ, hLJ⟩ := Finset.mem_filter.1 hJ
    rw [pow_mul_pow_sdiff_eq hLV p J, Finset.inter_eq_right.2 hLJ, Finset.sdiff_self]
    simp only [Finset.card_empty, pow_zero, mul_one]
    ring

/-! ### A consequence of Bernoulli's inequality -/

/-- If the probability that the `p`-random subset of `V` is empty is at most `(1 - δ) ^ k`, then
`δk ≤ p|V|`.

This is the analytic heart of the bound on the size of a fingerprint: it is the statement that
`x ↦ (1 - x) ^ (1 / x)` is nonincreasing on `(0, 1)`, which for `p ≤ δ` follows from Bernoulli's
inequality `(1 - δ) ^ (p / δ) ≤ 1 - (p / δ) * δ`. -/
lemma le_of_pow_le_pow {δ : ℝ} {n k : ℕ} (hp₀ : 0 < p) (hpδ : p ≤ δ) (hδ : δ < 1)
    (h : (1 - p) ^ n ≤ (1 - δ) ^ k) : δ * k ≤ p * n := by
  have hδ₀ : 0 < δ := hp₀.trans_le hpδ
  have hδne : δ ≠ 0 := hδ₀.ne'
  have hb : (0 : ℝ) < 1 - δ := by linarith
  have ht₁ : p / δ ≤ 1 := (div_le_one hδ₀).2 hpδ
  have hbern : (1 - δ) ^ (p / δ) ≤ 1 - p := by
    have hB := rpow_one_add_le_one_add_mul_self (s := -δ) (by linarith) (by positivity) ht₁
    rw [show (1 : ℝ) + -δ = 1 - δ by ring,
      show (1 : ℝ) + p / δ * -δ = 1 - p by
        rw [mul_neg, div_mul_cancel₀ _ hδne]; ring] at hB
    exact hB
  have key : (1 - δ) ^ ((p / δ) * n) ≤ (1 - δ) ^ (k : ℝ) := by
    rw [Real.rpow_mul hb.le, Real.rpow_natCast, Real.rpow_natCast]
    refine le_trans (pow_le_pow_left₀ (Real.rpow_nonneg hb.le _) hbern n) h
  have hk : (k : ℝ) ≤ p / δ * n :=
    (Real.rpow_le_rpow_left_iff_of_base_lt_one hb (by linarith)).1 key
  calc δ * k ≤ δ * (p / δ * n) := by gcongr
    _ = p * n := by field_simp

end HypergraphContainers
