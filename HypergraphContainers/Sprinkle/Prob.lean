/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Probability

/-!
# Further estimates for the `p`-random subset of a finite set

`HypergraphContainers.Probability` introduces the probability `ℙ(C_p ∈ 𝓐) = prob p C 𝓐` that the
`p`-random subset of a finite set `C` lies in a family `𝓐`, the family `indep C 𝓗` of independent
sets and the reduced family `sdiffEdges L 𝓗 = {E \ L : E ∈ 𝓗}`. This file adds the estimates that
the *sprinkling* argument of `HypergraphContainers.Sprinkle.Cover` needs.

## Main definitions

* `HypergraphContainers.Sprinkle.wgt p C J` : the weight `p ^ |J| * (1 - p) ^ |C \ J|` of the
  single outcome `J`, so that `prob p C 𝓐 = ∑ J ∈ 𝓐, wgt p C J`.
* `HypergraphContainers.Sprinkle.sing C 𝓗` : the set of vertices `v ∈ C` with `{v} ∈ 𝓗`.

## Main results

* `prob_indep_le_pow` : `ℙ(C_p ∈ ℐ(𝓗)) ≤ (1 - p) ^ |sing C 𝓗|`; a random set can only be
  independent if it misses every singleton edge.
* `sum_card_wgt_le` : `𝔼[|C_p| ; C_p ∈ ℐ(𝓗)] ≤ p|C| · ℙ(C_p ∈ ℐ(𝓗))`. Conditioning on the
  decreasing family `ℐ(𝓗)` does not increase the density, so the sampled sets are not too large.
* `exists_le_of_sum_le` : the averaging principle used to replace the random sample by a single
  good one.
-/

@[expose] public section

open Finset

namespace HypergraphContainers.Sprinkle

open HypergraphContainers

variable {α : Type*} [DecidableEq α] {p : ℝ} {C W L J K E : Finset α}
  {𝓐 𝓑 𝓗 𝓖 : Finset (Finset α)}

/-! ### The weight of a single outcome -/

/-- The probability that the `p`-random subset of `C` takes the value `J`. -/
noncomputable def wgt (p : ℝ) (C J : Finset α) : ℝ := p ^ J.card * (1 - p) ^ (C \ J).card

lemma prob_eq_sum_wgt (p : ℝ) (C : Finset α) (𝓐 : Finset (Finset α)) :
    prob p C 𝓐 = ∑ J ∈ 𝓐, wgt p C J := rfl

lemma wgt_nonneg (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (C J : Finset α) : 0 ≤ wgt p C J := by
  have : (0 : ℝ) ≤ 1 - p := by linarith
  unfold wgt; positivity

lemma wgt_pos (hp₀ : 0 < p) (hp₁ : p < 1) (C J : Finset α) : 0 < wgt p C J := by
  have : (0 : ℝ) < 1 - p := by linarith
  unfold wgt; positivity

/-! ### Complements to the basic API -/

/-- The family of independent sets is decreasing. -/
lemma indep_mono_subset (hJ : J ∈ indep C 𝓗) (hKJ : K ⊆ J) : K ∈ indep C 𝓗 := by
  obtain ⟨hJC, h⟩ := mem_indep.1 hJ
  exact mem_indep.2 ⟨hKJ.trans hJC, fun E hE hEK ↦ h E hE (hEK.trans hKJ)⟩

/-- Two families generating the same up-set have the same independent sets. -/
lemma indep_eq_indep (h₁ : ∀ E ∈ 𝓗, ∃ F ∈ 𝓖, F ⊆ E) (h₂ : ∀ E ∈ 𝓖, ∃ F ∈ 𝓗, F ⊆ E) :
    indep C 𝓖 = indep C 𝓗 :=
  Finset.Subset.antisymm (indep_subset_indep h₁) (indep_subset_indep h₂)

@[simp]
lemma sdiffEdges_empty (𝓗 : Finset (Finset α)) : sdiffEdges ∅ 𝓗 = 𝓗 := by
  simp [sdiffEdges, Finset.image_id']

lemma sdiffEdges_sdiffEdges (L L' : Finset α) (𝓗 : Finset (Finset α)) :
    sdiffEdges L' (sdiffEdges L 𝓗) = sdiffEdges (L ∪ L') 𝓗 := by
  simp only [sdiffEdges, Finset.image_image, Function.comp_def]
  refine Finset.image_congr fun E _ ↦ ?_
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

lemma sdiffEdges_mono (h : 𝓗 ⊆ 𝓖) : sdiffEdges L 𝓗 ⊆ sdiffEdges L 𝓖 := Finset.image_subset_image h

lemma subset_of_mem_sdiffEdges {F : Finset α} (h𝓗 : ∀ E ∈ 𝓗, E ⊆ C) (hF : F ∈ sdiffEdges L 𝓗) :
    F ⊆ C := by
  obtain ⟨E, hE, rfl⟩ := mem_sdiffEdges.1 hF
  exact Finset.sdiff_subset.trans (h𝓗 E hE)

/-! ### Singletons -/

/-- The vertices of `C` that are singleton edges of `𝓗`. -/
def sing (C : Finset α) (𝓗 : Finset (Finset α)) : Finset α := {v ∈ C | {v} ∈ 𝓗}

@[simp]
lemma mem_sing {v : α} : v ∈ sing C 𝓗 ↔ v ∈ C ∧ {v} ∈ 𝓗 := Finset.mem_filter

lemma sing_subset : sing C 𝓗 ⊆ C := Finset.filter_subset ..

/-- A random set can only be independent if it misses every singleton edge, so
`ℙ(C_p ∈ ℐ(𝓗)) ≤ (1 - p) ^ |sing C 𝓗|`. -/
lemma prob_indep_le_pow (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (C : Finset α) (𝓗 : Finset (Finset α)) :
    prob p C (indep C 𝓗) ≤ (1 - p) ^ (sing C 𝓗).card := by
  classical
  have hsub : indep C 𝓗 ⊆ (C \ sing C 𝓗).powerset := by
    intro J hJ
    obtain ⟨hJC, h⟩ := mem_indep.1 hJ
    refine Finset.mem_powerset.2 fun x hx ↦ Finset.mem_sdiff.2 ⟨hJC hx, fun hxS ↦ ?_⟩
    exact h {x} (mem_sing.1 hxS).2 (Finset.singleton_subset_iff.2 hx)
  refine (prob_mono hp₀ hp₁ hsub).trans ?_
  rw [prob_eq_pow_mul_prob Finset.sdiff_subset (fun _ hJ ↦ Finset.mem_powerset.1 hJ) p,
    prob_powerset, mul_one]
  have hcompl : C \ (C \ sing C 𝓗) = sing C 𝓗 := by
    ext x
    simp only [Finset.mem_sdiff, not_and, not_not]
    exact ⟨fun h ↦ h.2 h.1, fun h ↦ ⟨sing_subset h, fun _ ↦ h⟩⟩
  rw [hcompl]

/-! ### Conditioning on a decreasing family does not increase the density -/

/-- Erasing a vertex from a sampled set rescales its weight. -/
lemma wgt_erase {v : α} (hvC : v ∈ C) (hvJ : v ∈ J) :
    (1 - p) * wgt p C J = p * wgt p C (J.erase v) := by
  have hcard : J.card = (J.erase v).card + 1 := by
    have h1 : 1 ≤ J.card := Finset.card_pos.2 ⟨v, hvJ⟩
    rw [Finset.card_erase_of_mem hvJ]
    omega
  have hsdiff : C \ J.erase v = insert v (C \ J) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_and]
    constructor
    · rintro ⟨hxC, h⟩
      by_cases hxv : x = v
      · exact Or.inl hxv
      · exact Or.inr ⟨hxC, h hxv⟩
    · rintro (rfl | ⟨hxC, hxJ⟩)
      · exact ⟨hvC, fun h ↦ absurd rfl h⟩
      · exact ⟨hxC, fun _ ↦ hxJ⟩
  have hvnot : v ∉ C \ J := by simp [hvJ]
  simp only [wgt]
  rw [hsdiff, Finset.card_insert_of_notMem hvnot, hcard]
  ring

/-- **The conditional density is at most `p`.** For a fixed vertex `v`, the weight of the
independent sets containing `v` is at most `p` times the total weight. -/
lemma sum_wgt_filter_mem_le (hp₀ : 0 ≤ p) (hp₁ : p < 1) {v : α} (hvC : v ∈ C)
    (𝓗 : Finset (Finset α)) :
    ∑ J ∈ {J ∈ indep C 𝓗 | v ∈ J}, wgt p C J ≤ p * prob p C (indep C 𝓗) := by
  classical
  set A := ∑ J ∈ {J ∈ indep C 𝓗 | v ∈ J}, wgt p C J with hA
  set B := ∑ J ∈ {J ∈ indep C 𝓗 | v ∉ J}, wgt p C J with hB
  have hsplit : prob p C (indep C 𝓗) = A + B := by
    rw [hA, hB, prob_eq_sum_wgt,
      ← Finset.sum_filter_add_sum_filter_not (indep C 𝓗) (fun J ↦ v ∈ J)]
  have hkey : (1 - p) * A ≤ p * B := by
    have hrw : (1 - p) * A = p * ∑ J ∈ {J ∈ indep C 𝓗 | v ∈ J}, wgt p C (J.erase v) := by
      rw [hA, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      obtain ⟨-, hvJ⟩ := Finset.mem_filter.1 hJ
      exact wgt_erase hvC hvJ
    have himg : ∑ J ∈ {J ∈ indep C 𝓗 | v ∈ J}, wgt p C (J.erase v)
        = ∑ K ∈ ({J ∈ indep C 𝓗 | v ∈ J}).image (fun J ↦ J.erase v), wgt p C K := by
      refine (Finset.sum_image ?_).symm
      intro J hJ K hK h
      obtain ⟨-, hvJ⟩ := Finset.mem_filter.1 hJ
      obtain ⟨-, hvK⟩ := Finset.mem_filter.1 hK
      rw [← Finset.insert_erase hvJ, ← Finset.insert_erase hvK]
      exact congrArg (insert v) h
    have hsub : ({J ∈ indep C 𝓗 | v ∈ J}).image (fun J ↦ J.erase v)
        ⊆ {J ∈ indep C 𝓗 | v ∉ J} := by
      intro K hK
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hK
      obtain ⟨hJ, hvJ⟩ := Finset.mem_filter.1 hJ
      exact Finset.mem_filter.2
        ⟨indep_mono_subset hJ (Finset.erase_subset _ _), Finset.notMem_erase _ _⟩
    have hmap : ∑ J ∈ {J ∈ indep C 𝓗 | v ∈ J}, wgt p C (J.erase v) ≤ B := by
      rw [himg, hB]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ wgt_nonneg hp₀ hp₁.le _ _
    nlinarith [hmap, hp₀]
  have hAnonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ wgt_nonneg hp₀ hp₁.le _ _
  rw [hsplit]
  nlinarith [hkey]

/-- The expected size of the sample, written as a sum over vertices. -/
lemma sum_card_wgt_eq (C : Finset α) (𝓗 : Finset (Finset α)) :
    ∑ J ∈ indep C 𝓗, wgt p C J * J.card
      = ∑ v ∈ C, ∑ J ∈ {J ∈ indep C 𝓗 | v ∈ J}, wgt p C J := by
  classical
  have hpt : ∀ J ∈ indep C 𝓗,
      wgt p C J * J.card = ∑ v ∈ C, (if v ∈ J then wgt p C J else 0) := by
    intro J hJ
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 (mem_indep.1 hJ).1, Finset.sum_const, nsmul_eq_mul]
    ring
  calc ∑ J ∈ indep C 𝓗, wgt p C J * J.card
      = ∑ J ∈ indep C 𝓗, ∑ v ∈ C, (if v ∈ J then wgt p C J else 0) :=
        Finset.sum_congr rfl hpt
    _ = ∑ v ∈ C, ∑ J ∈ indep C 𝓗, (if v ∈ J then wgt p C J else 0) := Finset.sum_comm
    _ = ∑ v ∈ C, ∑ J ∈ {J ∈ indep C 𝓗 | v ∈ J}, wgt p C J :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm

/-- **The expected size of a conditioned random subset.** Since `ℐ(𝓗)` is a decreasing family,
`𝔼[|C_p| ; C_p ∈ ℐ(𝓗)] ≤ p|C| · ℙ(C_p ∈ ℐ(𝓗))`. -/
lemma sum_card_wgt_le (hp₀ : 0 ≤ p) (hp₁ : p < 1) (C : Finset α) (𝓗 : Finset (Finset α)) :
    ∑ J ∈ indep C 𝓗, wgt p C J * J.card ≤ p * C.card * prob p C (indep C 𝓗) := by
  classical
  calc ∑ J ∈ indep C 𝓗, wgt p C J * J.card
      = ∑ v ∈ C, ∑ J ∈ {J ∈ indep C 𝓗 | v ∈ J}, wgt p C J := sum_card_wgt_eq C 𝓗
    _ ≤ ∑ _v ∈ C, p * prob p C (indep C 𝓗) :=
        Finset.sum_le_sum fun v hv ↦ sum_wgt_filter_mem_le hp₀ hp₁ hv 𝓗
    _ = p * C.card * prob p C (indep C 𝓗) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### Subadditivity -/

@[simp]
lemma indep_empty (C : Finset α) : indep C (∅ : Finset (Finset α)) = C.powerset :=
  Finset.filter_true_of_mem fun _ _ ↦ by simp

lemma prob_le_one (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (h : 𝓐 ⊆ C.powerset) : prob p C 𝓐 ≤ 1 := by
  have := prob_mono (V := C) hp₀ hp₁ h
  rwa [prob_powerset] at this

lemma prob_union_le (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (𝓐 𝓑 : Finset (Finset α)) :
    prob p C (𝓐 ∪ 𝓑) ≤ prob p C 𝓐 + prob p C 𝓑 := by
  classical
  simp only [prob_eq_sum_wgt]
  linarith [Finset.sum_union_inter (s₁ := 𝓐) (s₂ := 𝓑) (f := fun J ↦ wgt p C J),
    Finset.sum_nonneg (fun J (_ : J ∈ 𝓐 ∩ 𝓑) ↦ wgt_nonneg hp₀ hp₁ C J)]

lemma prob_biUnion_le (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {ι : Type*} (s : Finset ι)
    (B : ι → Finset (Finset α)) : prob p C (s.biUnion B) ≤ ∑ i ∈ s, prob p C (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (prob_union_le hp₀ hp₁ _ _).trans (by linarith)

/-! ### Averaging -/

/-- If a weighted average of `f` over a family is at most `b`, then some member of the family has
`f`-value at most `b`. -/
lemma exists_le_of_sum_le {ι : Type*} {s : Finset ι} {w f : ι → ℝ} {b : ℝ}
    (hs : s.Nonempty) (hw : ∀ i ∈ s, 0 < w i) (h : ∑ i ∈ s, w i * f i ≤ (∑ i ∈ s, w i) * b) :
    ∃ i ∈ s, f i ≤ b := by
  by_contra hcon
  push Not at hcon
  have : (∑ i ∈ s, w i) * b < ∑ i ∈ s, w i * f i := by
    rw [Finset.sum_mul]
    exact Finset.sum_lt_sum_of_nonempty hs fun i hi ↦
      mul_lt_mul_of_pos_left (hcon i hi) (hw i hi)
  linarith

end HypergraphContainers.Sprinkle
