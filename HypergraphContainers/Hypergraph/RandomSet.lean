/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Hypergraph.Basic
public import Mathlib.Probability.Distributions.SetBernoulli
import HypergraphContainers.Probability.Distributions.SetBernoulli
import HypergraphContainers.Probability.Distributions.SetBernoulli.Entropy
import HypergraphContainers.Probability.Distributions.SetBernoulli.Harris

/-!
# The probability that a random set is independent

Let `H` be a hypergraph with finitely many vertices and let `V_p` be the random subset
`setBer(V(H), p)` of `V(H)`, which contains each vertex independently with probability `p`. This
file studies the probability `ℙ(V_p ∈ ℐ(H))` that `V_p` is independent in `H`.

## Main statements

* `Hypergraph.setBernoulli_real_sep_indepSets_eq_pow_mul`: the identity
  `ℙ(L ⊆ V_p ∈ ℐ(H)) = p ^ #L * ℙ(V_p ∈ ℐ(∂*_L H))`.
* `Hypergraph.setBernoulli_real_indepSets_le_one_sub_pow`: an independent `V_p` misses every
  singleton edge.
* `Hypergraph.Covers.setBernoulli_real_indepSets_le`: if `G` covers `H`, then `V_p` is independent
  in `H` at least as often as in `G`.
* `Hypergraph.finsum_mem_indepSets_ncard_mul_setBernoulli_real_le`: the expected size of `V_p` on
  `ℐ(H)` is at most `p * #V(H) * ℙ(V_p ∈ ℐ(H))`.
* `Hypergraph.mul_log_one_sub_le_log_setBernoulli_real_indepSets`: under the hardcore condition of
  Theorem E of Campos and Samotij, `(1 - p) ^ (δ * #V(H)) ≤ ℙ(V_p ∈ ℐ(H))`.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval

namespace Hypergraph

variable {α : Type*} {G H : Hypergraph α} {J L : Set α}

private lemma setOf_singleton_mem_edgeSet_subset : {v | {v} ∈ E(H)} ⊆ V(H) :=
  fun _ hv ↦ singleton_subset_iff.1 (subset_vertexSet_of_mem_edgeSet hv)

private lemma IsIndep.subset_sdiff_setOf_singleton_mem (hJ : H.IsIndep J) :
    J ⊆ V(H) \ {v | {v} ∈ E(H)} :=
  subset_sdiff.2 ⟨hJ.subset_vertexSet,
    disjoint_left.2 fun _ hv hvE ↦ hJ.not_subset hvE (singleton_subset_iff.2 hv)⟩

/-- If `G` covers `H`, then `V_p` is independent in `H` at least as often as in `G`. -/
lemma Covers.setBernoulli_real_indepSets_le [Countable α] (h : G.Covers H) (p : I) :
    setBer(V(H), p).real G.indepSets ≤ setBer(V(H), p).real H.indepSets :=
  setBernoulli_real_mono fun _ hJ hG ↦ h.isIndep hG hJ

variable [Countable α] (hV : V(H).Finite)
include hV

/-- **Conditioning on `L ⊆ V_p`.** For `L ⊆ V(H)`, the identity
`ℙ(L ⊆ V_p ∈ ℐ(H)) = p ^ #L * ℙ(V_p ∈ ℐ(∂*_L H))` holds, where on the right `V_p` is the random
subset of `V(∂*_L H) = V(H) \ L`. -/
lemma setBernoulli_real_sep_indepSets_eq_pow_mul (hL : L ⊆ V(H)) (p : I) :
    setBer(V(H), p).real {J ∈ H.indepSets | L ⊆ J} =
      p ^ L.ncard * setBer(V(H) \ L, p).real (H.sdiff L).indepSets := by
  rw [setBernoulli_real_sep_subset_eq_pow_mul hV hL]
  congr 1
  exact setBernoulli_real_congr fun K hK ↦ by simp [isIndep_sdiff_iff hL, (subset_sdiff.1 hK).2]

/-- An independent set of `H` misses every vertex `v` with `{v} ∈ E(H)`, so
`ℙ(V_p ∈ ℐ(H)) ≤ (1 - p) ^ #{v | {v} ∈ E(H)}`. -/
lemma setBernoulli_real_indepSets_le_one_sub_pow (p : I) :
    setBer(V(H), p).real H.indepSets ≤ (1 - p) ^ {v | {v} ∈ E(H)}.ncard := by
  grw [setBernoulli_real_mono (𝓐 := H.indepSets) (𝓑 := {J | J ⊆ V(H) \ {v | ({v} : Set α) ∈ E(H)}})
    fun _ _ hJ ↦ IsIndep.subset_sdiff_setOf_singleton_mem hJ,
    setBernoulli_real_setOf_subset hV sdiff_subset,
    sdiff_sdiff_cancel_left setOf_singleton_mem_edgeSet_subset]

/-- Conditioning `V_p` on being independent in `H` does not increase its expected size:
`𝔼[#V_p ; V_p ∈ ℐ(H)] ≤ p * #V(H) * ℙ(V_p ∈ ℐ(H))`. -/
lemma finsum_mem_indepSets_ncard_mul_setBernoulli_real_le (p : I) :
    ∑ᶠ J ∈ H.indepSets, J.ncard * setBer(V(H), p).real {J} ≤
      p * V(H).ncard * setBer(V(H), p).real H.indepSets :=
  finsum_mem_ncard_mul_setBernoulli_real_le hV H.isLowerSet_indepSets p

/-- If `∅` is not an edge of `H` and `p < 1`, then `V_p` is independent with positive
probability. -/
lemma setBernoulli_real_indepSets_pos {p : I} (h : ∅ ∉ E(H)) (hp₁ : (p : ℝ) < 1) :
    0 < setBer(V(H), p).real H.indepSets := by
  have h₀ : ∅ ∈ H.indepSets := ⟨empty_subset _, fun e he he₀ ↦ h (subset_empty_iff.1 he₀ ▸ he)⟩
  grw [← measureReal_mono (singleton_subset_iff.2 h₀),
    setBernoulli_real_singleton p (empty_subset _) hV]
  simp only [ncard_empty, pow_zero, one_mul, sdiff_empty]
  exact pow_pos (sub_pos.2 hp₁) _

variable {p : I} {δ : ℝ}

omit [Countable α] in
/-- The hardcore condition at the singletons makes `V_p` dense conditioned on being independent: the
expected size of `V_p` on `ℐ(H)` is at least `(1 - δ) * p * #V(H) * ℙ(ℐ(H))`. -/
private lemma mul_le_finsum_setBernoulli_real_sep_mem (hH2 : ∀ e ∈ E(H), 2 ≤ e.ncard)
    (hhc : ∀ L, H.IsIndep L → (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(H), p).real H.indepSets ≤
      setBer(V(H), p).real {J ∈ H.indepSets | L ⊆ J}) :
    (1 - δ) * p * V(H).ncard * setBer(V(H), p).real H.indepSets ≤
      ∑ᶠ v ∈ V(H), setBer(V(H), p).real {J ∈ H.indepSets | v ∈ J} := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hV, ncard_eq_toFinset_card _ hV]
  have h := Finset.card_nsmul_le_sum hV.toFinset
    (fun v ↦ setBer(V(H), p).real {J ∈ H.indepSets | v ∈ J})
    ((1 - δ) * p * setBer(V(H), p).real H.indepSets) ?_
  · rw [nsmul_eq_mul] at h
    linarith
  intro v hv
  have hv' : H.IsIndep {v} := ⟨singleton_subset_iff.2 (hV.mem_toFinset.1 hv), fun e he hev ↦ by
    rcases subset_singleton_iff_eq.1 hev with rfl | rfl <;> simpa using hH2 _ he⟩
  simpa using hhc {v} hv'

/-- **The hardcore condition bounds the probability of independence from below.** If all edges of
`H` have at least two vertices and `H` satisfies the hardcore condition of Theorem E of Campos and
Samotij, then Proposition 2.2 gives `(1 - p) ^ (δ * #V(H)) ≤ ℙ(V_p ∈ ℐ(H))`, written with
logarithms. -/
lemma mul_log_one_sub_le_log_setBernoulli_real_indepSets (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (hH2 : ∀ e ∈ E(H), 2 ≤ e.ncard)
    (hhc : ∀ L, H.IsIndep L → (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(H), p).real H.indepSets ≤
      setBer(V(H), p).real {J ∈ H.indepSets | L ⊆ J}) :
    δ * V(H).ncard * Real.log (1 - p) ≤ Real.log (setBer(V(H), p).real H.indepSets) := by
  have hZ := setBernoulli_real_indepSets_pos hV (fun h ↦ by simpa using hH2 ∅ h) hp₁
  refine le_of_mul_le_mul_left ?_ (mul_pos hp₀ hZ)
  nlinarith [mul_le_finsum_setBernoulli_real_sep_mem hV hH2 hhc,
    mul_log_one_sub_le_mul_log_setBernoulli_real hV H.isLowerSet_indepSets p,
    Real.log_neg (sub_pos.2 hp₁) (by linarith : 1 - (p : ℝ) < 1)]

end Hypergraph
