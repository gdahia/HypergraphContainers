/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Probability.Distributions.SetBernoulli
import HypergraphContainers.Probability.Distributions.SetBernoulli
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Harris' inequality for random sets

Let `V_p` be the random subset `setBer(u, p)` of a finite set `u`. Harris' inequality says that an
increasing family and a decreasing family of sets are negatively correlated:
`ℙ(V_p ∈ 𝓐 ∩ 𝓑) ≤ ℙ(V_p ∈ 𝓐) * ℙ(V_p ∈ 𝓑)` for an upper set `𝓐` and a lower set `𝓑`. It follows from
the FKG inequality on the finite distributive lattice `Set u`.

Applied to the upper sets `{J | v ∈ J}`, it shows that conditioning `V_p` on a lower set does not
increase its expected size.

## Main statements

* `ProbabilityTheory.setBernoulli_real_inter_le_mul`: **Harris' inequality**.
* `ProbabilityTheory.finsum_mem_ncard_mul_setBernoulli_real_le`: the expected size of `V_p` on a
  lower set `𝓑` is at most `p * #u * ℙ(V_p ∈ 𝓑)`.
-/

public section

open MeasureTheory Set unitInterval

namespace ProbabilityTheory

variable {ι : Type*} {u : Set ι} {𝓐 𝓑 : Set (Set ι)}

/-- A sum over the subsets of a finite set `u` is a sum over the sets of the subtype `u`. -/
private lemma finsum_mem_eq_sum_image_val [Fintype (Set u)] {M : Type*} [AddCommMonoid M]
    (𝓐 : Set (Set ι)) {g : Set ι → M} (hg : ∀ J, g J ≠ 0 → J ⊆ u) :
    ∑ᶠ J ∈ 𝓐, g J = ∑ s : Set u, 𝓐.indicator g ((↑) '' s) := by
  rw [finsum_mem_def, ← finsum_mem_univ, finsum_mem_inter_support_eq' _ univ
    (range (image ((↑) : u → ι))) fun J hJ ↦ ?_, finsum_mem_range image_val_injective,
    finsum_eq_sum_of_fintype]
  simp [range_image, hg J (indicator_apply_ne_zero.1 hJ).2]

private lemma monotone_indicator_image_val (h𝓐 : IsUpperSet 𝓐) :
    Monotone fun s : Set u ↦ 𝓐.indicator (1 : Set ι → ℝ) ((↑) '' s) := by
  intro s t hst
  by_cases hs : (↑) '' s ∈ 𝓐
  · simp [hs, h𝓐 (image_mono hst) hs]
  · simp [hs, indicator_nonneg]

variable [Countable ι]

private lemma setBernoulli_real_eq_sum [Fintype (Set u)] (hu : u.Finite) (p : I)
    (𝓐 : Set (Set ι)) :
    setBer(u, p).real 𝓐 =
      ∑ s : Set u, setBer(u, p).real {(↑) '' s} * 𝓐.indicator 1 ((↑) '' s) := by
  rw [setBernoulli_real_eq_finsum hu,
    finsum_mem_eq_sum_image_val 𝓐 fun _ ↦ subset_of_setBernoulli_real_singleton_ne_zero]
  congr with s
  by_cases hs : (↑) '' s ∈ 𝓐 <;> simp [hs]

private lemma setBernoulli_real_singleton_image_val (hu : u.Finite) (p : I) (s : Set u) :
    setBer(u, p).real {(↑) '' s} = p ^ s.ncard * (1 - p : ℝ) ^ sᶜ.ncard := by
  rw [setBernoulli_real_singleton p (Subtype.coe_image_subset u s) hu, ← image_val_compl,
    ncard_image_of_injective _ Subtype.val_injective,
    ncard_image_of_injective _ Subtype.val_injective]

/-- The law of `V_p` is log-modular on the lattice of subsets of `u`. -/
private lemma setBernoulli_real_singleton_image_val_mul (hu : u.Finite) (p : I) (a b : Set u) :
    setBer(u, p).real {(↑) '' a} * setBer(u, p).real {(↑) '' b} =
      setBer(u, p).real {(↑) '' (a ⊓ b)} * setBer(u, p).real {(↑) '' (a ⊔ b)} := by
  have := hu.to_subtype
  simp only [setBernoulli_real_singleton_image_val hu, compl_inter,
    compl_union]
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add, mul_mul_mul_comm (_ ^ (a ∩ b).ncard), ← pow_add,
    ← pow_add, ncard_inter_add_ncard_union, ncard_union_add_ncard_inter]

/-- **Harris' inequality.** An upper set `𝓐` and a lower set `𝓑` are negatively correlated under
`setBer(u, p)`: `ℙ(V_p ∈ 𝓐 ∩ 𝓑) ≤ ℙ(V_p ∈ 𝓐) * ℙ(V_p ∈ 𝓑)`. -/
lemma setBernoulli_real_inter_le_mul (hu : u.Finite) (h𝓐 : IsUpperSet 𝓐) (h𝓑 : IsLowerSet 𝓑)
    (p : I) :
    setBer(u, p).real (𝓐 ∩ 𝓑) ≤ setBer(u, p).real 𝓐 * setBer(u, p).real 𝓑 := by
  classical
  have := hu.fintype
  have hfkg := fkg (fun s : Set u ↦ 𝓐.indicator 1 ((↑) '' s))
    (fun s : Set u ↦ 𝓑ᶜ.indicator 1 ((↑) '' s)) (fun s : Set u ↦ setBer(u, p).real {(↑) '' s})
    (fun _ ↦ measureReal_nonneg) (fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _) (monotone_indicator_image_val h𝓐)
    (monotone_indicator_image_val h𝓑.compl)
    fun a b ↦ (setBernoulli_real_singleton_image_val_mul hu p a b).le
  have h𝓐𝓑 := setBernoulli_real_eq_sum hu p (𝓐 ∩ 𝓑ᶜ)
  simp only [inter_indicator_one, Pi.mul_apply] at h𝓐𝓑
  rw [← setBernoulli_real_eq_sum hu, ← setBernoulli_real_eq_sum hu, ← h𝓐𝓑,
    (by simpa using (setBernoulli_real_eq_sum hu p univ).symm :
      ∑ s : Set u, setBer(u, p).real {(↑) '' s} = 1),
    setBernoulli_real_compl hu, ← sdiff_eq] at hfkg
  linarith [setBernoulli_real_inter_add_sdiff hu p 𝓐 𝓑]

/-- The expected size of `V_p` on `𝓑` counts each `v ∈ u` with the probability that `v ∈ V_p ∈ 𝓑`.
-/
private lemma finsum_mem_ncard_mul_setBernoulli_real_eq_sum [Fintype u] (p : I)
    (𝓑 : Set (Set ι)) :
    ∑ᶠ J ∈ 𝓑, J.ncard * setBer(u, p).real {J} = ∑ v : u, setBer(u, p).real ({J | ↑v ∈ J} ∩ 𝓑) := by
  classical
  have h (v : u) : setBer(u, p).real ({J | ↑v ∈ J} ∩ 𝓑) =
      ∑ s : Set u, ({J | ↑v ∈ J} ∩ 𝓑).indicator (fun J ↦ setBer(u, p).real {J}) ((↑) '' s) := by
    rw [setBernoulli_real_eq_finsum u.toFinite,
      finsum_mem_eq_sum_image_val _ fun _ ↦ subset_of_setBernoulli_real_singleton_ne_zero]
  simp only [h]
  rw [Finset.sum_comm, finsum_mem_eq_sum_image_val _ fun _ hJ ↦
    subset_of_setBernoulli_real_singleton_ne_zero (right_ne_zero_of_mul hJ)]
  congr with s
  by_cases hs : (↑) '' s ∈ 𝓑 <;> simp [hs, indicator_apply, Finset.sum_ite,
    ncard_image_of_injective _ Subtype.val_injective, ncard_eq_toFinset_card']

/-- Conditioning `V_p` on a lower set `𝓑` does not increase its expected size:
`𝔼[#V_p ; V_p ∈ 𝓑] ≤ p * #u * ℙ(V_p ∈ 𝓑)`. -/
lemma finsum_mem_ncard_mul_setBernoulli_real_le (hu : u.Finite) (h𝓑 : IsLowerSet 𝓑) (p : I) :
    ∑ᶠ J ∈ 𝓑, J.ncard * setBer(u, p).real {J} ≤ p * u.ncard * setBer(u, p).real 𝓑 := by
  have := hu.fintype
  rw [finsum_mem_ncard_mul_setBernoulli_real_eq_sum]
  grw [Finset.sum_le_sum fun v _ ↦ setBernoulli_real_inter_le_mul hu
    (isUpperSet_setOfPred.2 fun _ _ h hv ↦ h hv) h𝓑 p]
  simp [setBernoulli_real_setOf_mem]
  linarith

end ProbabilityTheory
