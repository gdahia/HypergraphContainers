/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Probability.Distributions.SetBernoulli

/-!
# Basic properties of random sets

This file complements `Mathlib.Probability.Distributions.SetBernoulli`. Let `V_p` be the random
subset `setBer(u, p)` of `u`, which contains each element of `u` independently with probability
`p`, so that each `v ∈ u` lies in `V_p` with probability `p`. When `u` is finite, `V_p` takes the
value `J ⊆ u` with probability `p ^ #J * (1 - p) ^ #(u \ J)`, so the probability of a family of
sets is a finite sum. The file records how this probability behaves under restricting the ground
set and conditioning on `L ⊆ V_p`.

## Main statements

* `ProbabilityTheory.setBernoulli_real_setOf_mem`: `ℙ(v ∈ V_p) = p` for `v ∈ u`.
* `ProbabilityTheory.setBernoulli_real_eq_finsum_pow_of_subset`: the probability of a family `𝓐`
  of subsets of `u` is the sum of `p ^ #J * (1 - p) ^ #(u \ J)` over `J ∈ 𝓐`.
* `ProbabilityTheory.setBernoulli_real_eq_pow_mul`: restricting the ground set from `u` to `w`.
* `ProbabilityTheory.setBernoulli_real_sep_subset_eq_pow_mul`: conditioning on `L ⊆ V_p`.
* `ProbabilityTheory.setBernoulli_real_singleton_mul_pow`: adding a disjoint set `T ⊆ u` to a value
  of `V_p` multiplies its probability by `(p / (1 - p)) ^ #T`.
-/

public section

open MeasureTheory Measure Set unitInterval

namespace ProbabilityTheory

variable {ι : Type*}

/-! ### Membership of a single element -/

private lemma map_mem_setBernoulli (u : Set ι) (p : I) (i : ι) :
    setBer(u, p).map (fun s ↦ i ∈ s) = Ber(i ∈ u, False, p) := by
  rw [setBernoulli_eq_map, Measure.map_map (by fun_prop) (by fun_prop)]
  exact infinitePi_map_eval _ i

/-- The probability that `v ∈ V_p` is `p` for every `v ∈ u`. -/
lemma setBernoulli_real_setOf_mem {u : Set ι} {v : ι} (hv : v ∈ u) (p : I) :
    setBer(u, p).real {J | v ∈ J} = p := by
  rw [(by ext; simp : {J : Set ι | v ∈ J} = (fun J ↦ v ∈ J) ⁻¹' {True}),
    ← map_measureReal_apply (by fun_prop) .of_discrete, map_mem_setBernoulli,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ .of_discrete (by simpa) (by simp)]

private lemma finite_sep_subset {u : Set ι} (hu : u.Finite) (𝓐 : Set (Set ι)) :
    {J ∈ 𝓐 | J ⊆ u}.Finite :=
  hu.finite_subsets.subset fun _ ↦ And.right

variable [Countable ι] {u w J K L T W : Set ι} {𝓐 𝓑 : Set (Set ι)} {p : I}

/-- The random set `V_p` takes a value `J ⊈ u` with probability zero. -/
@[simp]
private lemma setBernoulli_real_singleton_of_not_subset (p : I) (hJ : ¬J ⊆ u) :
    setBer(u, p).real {J} = 0 := by
  simp [measureReal_def, setBernoulli_singleton_of_not_subset p hJ]

/-- A value that `V_p` takes with positive probability is a subset of `u`. -/
lemma subset_of_setBernoulli_real_singleton_ne_zero (hJ : setBer(u, p).real {J} ≠ 0) : J ⊆ u := by
  by_contra hJu
  simp [hJu] at hJ

/-! ### Families that agree on subsets of `u` -/

/-- Two families that contain the same subsets of `u` have the same probability under
`setBer(u, p)`. -/
lemma setBernoulli_real_congr (h : ∀ J ⊆ u, J ∈ 𝓐 ↔ J ∈ 𝓑) :
    setBer(u, p).real 𝓐 = setBer(u, p).real 𝓑 := by
  rw [measureReal_def, measureReal_def, setBernoulli_apply_eq_apply_subsets,
    setBernoulli_apply_eq_apply_subsets u p 𝓑]
  congr 2
  ext J
  grind

/-- If every subset of `u` in `𝓐` lies in `𝓑`, then `𝓐` has at most the probability of `𝓑` under
`setBer(u, p)`. -/
lemma setBernoulli_real_mono (h : ∀ J ⊆ u, J ∈ 𝓐 → J ∈ 𝓑) :
    setBer(u, p).real 𝓐 ≤ setBer(u, p).real 𝓑 := by
  rw [setBernoulli_real_congr (𝓑 := {J ∈ 𝓐 | J ⊆ u}) (by grind)]
  exact measureReal_mono fun J ⟨hJ, hJu⟩ ↦ h J hJu hJ

/-- The random set `V_p` is a subset of `u`. -/
@[simp]
private lemma setBernoulli_real_setOf_subset_self (u : Set ι) (p : I) :
    setBer(u, p).real {J | J ⊆ u} = 1 := by
  rw [setBernoulli_real_congr (𝓑 := univ) (by simp)]
  simp

/-- For finite `u`, the complement of a family has the complementary probability. -/
lemma setBernoulli_real_compl (hu : u.Finite) (p : I) (𝓐 : Set (Set ι)) :
    setBer(u, p).real 𝓐ᶜ = 1 - setBer(u, p).real 𝓐 := by
  rw [setBernoulli_real_congr (𝓐 := 𝓐) (𝓑 := {J ∈ 𝓐 | J ⊆ u}) (by grind),
    setBernoulli_real_congr (𝓑 := {J ∈ 𝓐 | J ⊆ u}ᶜ) (by grind),
    probReal_compl_eq_one_sub (finite_sep_subset hu 𝓐).measurableSet]

/-- For finite `u`, the probability of `𝓐` splits into the probabilities of `𝓐 ∩ 𝓑` and
`𝓐 \ 𝓑`. -/
lemma setBernoulli_real_inter_add_sdiff (hu : u.Finite) (p : I) (𝓐 𝓑 : Set (Set ι)) :
    setBer(u, p).real (𝓐 ∩ 𝓑) + setBer(u, p).real (𝓐 \ 𝓑) = setBer(u, p).real 𝓐 := by
  rw [setBernoulli_real_congr (𝓐 := 𝓐 ∩ 𝓑) (𝓑 := 𝓐 ∩ {J ∈ 𝓑 | J ⊆ u}) (by grind),
    setBernoulli_real_congr (𝓐 := 𝓐 \ 𝓑) (𝓑 := 𝓐 \ {J ∈ 𝓑 | J ⊆ u}) (by grind),
    measureReal_inter_add_sdiff (finite_sep_subset hu 𝓑).measurableSet]

/-! ### The probability of a family as a finite sum -/

/-- For finite `u`, the probability of `𝓐` is the sum of the probabilities of its members. -/
lemma setBernoulli_real_eq_finsum (hu : u.Finite) (p : I) (𝓐 : Set (Set ι)) :
    setBer(u, p).real 𝓐 = ∑ᶠ J ∈ 𝓐, setBer(u, p).real {J} := by
  rw [setBernoulli_real_congr (𝓑 := {J ∈ 𝓐 | J ⊆ u}) (by grind),
    ← (finite_sep_subset hu 𝓐).coe_toFinset, ← sum_measureReal_singleton,
    ← finsum_mem_coe_finset, (finite_sep_subset hu 𝓐).coe_toFinset]
  refine finsum_mem_inter_support_eq' _ _ _ fun J hJ ↦ ?_
  simp [subset_of_setBernoulli_real_singleton_ne_zero hJ]

/-- For finite `u`, the probability that `V_p ∈ 𝓐` is the sum of `p ^ #J * (1 - p) ^ #(u \ J)` over
the members `J ⊆ u` of `𝓐`. -/
private lemma setBernoulli_real_eq_finsum_pow (hu : u.Finite) (p : I) (𝓐 : Set (Set ι)) :
    setBer(u, p).real 𝓐 =
      ∑ᶠ J ∈ {J ∈ 𝓐 | J ⊆ u}, (p : ℝ) ^ J.ncard * (1 - p) ^ (u \ J).ncard := by
  rw [setBernoulli_real_congr (𝓑 := {J ∈ 𝓐 | J ⊆ u}) (by grind), setBernoulli_real_eq_finsum hu]
  exact finsum_mem_congr rfl fun J ⟨_, hJ⟩ ↦ setBernoulli_real_singleton p hJ hu

/-- For finite `u` and a family `𝓐` of subsets of `u`, the probability that `V_p ∈ 𝓐` is the sum of
`p ^ #J * (1 - p) ^ #(u \ J)` over `J ∈ 𝓐`. -/
lemma setBernoulli_real_eq_finsum_pow_of_subset (hu : u.Finite) (h𝓐 : ∀ J ∈ 𝓐, J ⊆ u) (p : I) :
    setBer(u, p).real 𝓐 = ∑ᶠ J ∈ 𝓐, (p : ℝ) ^ J.ncard * (1 - p) ^ (u \ J).ncard := by
  rw [setBernoulli_real_eq_finsum_pow hu, sep_eq_self_iff_mem_true.2 h𝓐]

/-! ### Restricting and conditioning -/

private lemma setBernoulli_real_singleton_eq_pow_mul (hu : u.Finite) (hwu : w ⊆ u) (hJw : J ⊆ w)
    (p : I) :
    setBer(u, p).real {J} = (1 - p) ^ (u \ w).ncard * setBer(w, p).real {J} := by
  rw [setBernoulli_real_singleton p (hJw.trans hwu) hu, setBernoulli_real_singleton p hJw
    (hu.subset hwu), (by grind : u \ J = (u \ w) ∪ (w \ J)),
    ncard_union_eq (by grind) (hu.sdiff) ((hu.subset hwu).sdiff), pow_add]
  ring

/-- **Restricting the ground set.** If `w ⊆ u` and every member of `𝓐` lies in `w`, then
`setBer(u, p).real 𝓐 = (1 - p) ^ #(u \ w) * setBer(w, p).real 𝓐`: the factor records that `V_p`
avoids `u \ w`. -/
lemma setBernoulli_real_eq_pow_mul (hu : u.Finite) (hwu : w ⊆ u) (h𝓐 : ∀ J ∈ 𝓐, J ⊆ w) (p : I) :
    setBer(u, p).real 𝓐 = (1 - p) ^ (u \ w).ncard * setBer(w, p).real 𝓐 := by
  rw [setBernoulli_real_eq_finsum hu, setBernoulli_real_eq_finsum (hu.subset hwu), mul_finsum_mem]
  exact finsum_mem_congr rfl fun J hJ ↦ setBernoulli_real_singleton_eq_pow_mul hu hwu (h𝓐 J hJ) p

/-- The probability that `V_p` avoids `u \ w` is `(1 - p) ^ #(u \ w)`. -/
lemma setBernoulli_real_setOf_subset (hu : u.Finite) (hwu : w ⊆ u) (p : I) :
    setBer(u, p).real {J | J ⊆ w} = (1 - p) ^ (u \ w).ncard := by
  simp [setBernoulli_real_eq_pow_mul (𝓐 := {J | J ⊆ w}) hu hwu (fun _ ↦ id) p]

private lemma setBernoulli_real_singleton_union (hu : u.Finite) (hL : L ⊆ u) (hKL : Disjoint K L)
    (p : I) :
    setBer(u, p).real {K ∪ L} = p ^ L.ncard * setBer(u \ L, p).real {K} := by
  by_cases hK : K ⊆ u \ L
  · rw [setBernoulli_real_singleton p (union_subset (hK.trans sdiff_subset) hL) hu,
      setBernoulli_real_singleton p hK hu.sdiff, ncard_union_eq hKL (hu.subset (hK.trans
      sdiff_subset)) (hu.subset hL), sdiff_sdiff, union_comm L, pow_add]
    ring
  · have hKL' : ¬K ∪ L ⊆ u := fun h ↦ hK (subset_sdiff.2 ⟨subset_union_left.trans h, hKL⟩)
    simp [hK, hKL']

/-- **Conditioning on `L ⊆ V_p`.** For `L ⊆ u`, the probability that `V_p` contains `L` and lies in
`𝓐` is `p ^ #L` times the probability that `(u \ L)_p ∪ L` lies in `𝓐`. -/
lemma setBernoulli_real_sep_subset_eq_pow_mul (hu : u.Finite) (hL : L ⊆ u) (p : I)
    (𝓐 : Set (Set ι)) :
    setBer(u, p).real {J ∈ 𝓐 | L ⊆ J} = p ^ L.ncard * setBer(u \ L, p).real {K | K ∪ L ∈ 𝓐} := by
  have himage : {J ∈ 𝓐 | L ⊆ J} = (· ∪ L) '' {K | K ∪ L ∈ 𝓐 ∧ Disjoint K L} := by
    ext J
    constructor
    · rintro ⟨hJ, hLJ⟩
      refine ⟨J \ L, ⟨?_, disjoint_sdiff_left⟩, sdiff_union_of_subset hLJ⟩
      simpa [sdiff_union_of_subset hLJ] using hJ
    · rintro ⟨K, ⟨hK, -⟩, rfl⟩
      exact ⟨hK, subset_union_right⟩
  rw [setBernoulli_real_eq_finsum hu, setBernoulli_real_eq_finsum hu.sdiff, mul_finsum_mem,
    himage, finsum_mem_image fun K hK K' hK' h ↦ by
      simpa [hK.2.sdiff_eq_left, hK'.2.sdiff_eq_left] using congr(($h) \ L),
    finsum_mem_congr rfl fun _ (hK : _ ∈ {K | K ∪ L ∈ 𝓐 ∧ Disjoint K L}) ↦
      setBernoulli_real_singleton_union hu hL hK.2 p]
  refine finsum_mem_inter_support_eq' _ _ _ fun K hK ↦ ?_
  simp [subset_sdiff.1 (subset_of_setBernoulli_real_singleton_ne_zero (right_ne_zero_of_mul hK))]

/-- Adding to `W` a disjoint set `T ⊆ u` multiplies the probability of `W` under `setBer(u, p)` by
`(p / (1 - p)) ^ #T`. -/
lemma setBernoulli_real_singleton_mul_pow (hu : u.Finite) (hTu : T ⊆ u) (h : Disjoint T W)
    (p : I) :
    setBer(u, p).real {W} * p ^ T.ncard = setBer(u, p).real {W ∪ T} * (1 - p) ^ T.ncard := by
  rw [setBernoulli_real_singleton_union hu hTu h.symm]
  by_cases hW : W ⊆ u
  · rw [setBernoulli_real_singleton_eq_pow_mul hu sdiff_subset (subset_sdiff.2 ⟨hW, h.symm⟩),
      sdiff_sdiff_cancel_left hTu]
    ring
  · have hW' : ¬W ⊆ u \ T := fun h ↦ hW (h.trans sdiff_subset)
    simp [hW, hW']

end ProbabilityTheory
