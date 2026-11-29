/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Hypergraph.Basic
public import Mathlib.Probability.Distributions.SetBernoulli
import HypergraphContainers.Probability.Distributions.SetBernoulli
import HypergraphContainers.Probability.Distributions.SetBernoulli.Harris

/-!
# The probability that a random set is independent

Let `H` be a hypergraph with finitely many vertices and let `V_p` be the random subset
`setBer(V(H), p)` of `V(H)`, which contains each vertex independently with probability `p`. This
file studies the probability `ℙ(V_p ∈ ℐ(H))` that `V_p` is independent in `H`.

## Main statements

* `Hypergraph.setBernoulli_real_indepSets_eq_finsum`: `ℙ(V_p ∈ ℐ(H))` is the sum of
  `p ^ #J * (1 - p) ^ #(V(H) \ J)` over the independent sets `J`.
* `Hypergraph.setBernoulli_real_upperClosure_edgeSet`: `V_p` contains an edge of `H` if and only if
  it is not independent.
* `Hypergraph.setBernoulli_real_sep_indepSets_eq_pow_mul`: the identity
  `ℙ(L ⊆ V_p ∈ ℐ(H)) = p ^ #L * ℙ(V_p ∈ ℐ(∂*_L H))`.
* `Hypergraph.setBernoulli_real_indepSets_le_one_sub_pow`: an independent `V_p` misses every
  singleton edge.
* `Hypergraph.Covers.setBernoulli_real_indepSets_le`: if `G` covers `H`, then `V_p` is independent
  in `H` at least as often as in `G`.
* `Hypergraph.setBernoulli_real_inter_indepSets_le_mul`: Harris' inequality for `ℐ(H)`.
* `Hypergraph.finsum_mem_indepSets_ncard_mul_setBernoulli_real_le`: the expected size of `V_p` on
  `ℐ(H)` is at most `p * #V(H) * ℙ(V_p ∈ ℐ(H))`.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval

namespace Hypergraph

variable {α : Type*} {G H : Hypergraph α} {J L : Set α} {𝓐 : Set (Set α)}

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

/-- The probability that `V_p` is independent in `H` is the sum of `p ^ #J * (1 - p) ^ #(V(H) \ J)`
over the independent sets `J` of `H`. -/
lemma setBernoulli_real_indepSets_eq_finsum (p : I) :
    setBer(V(H), p).real H.indepSets =
      ∑ᶠ J ∈ H.indepSets, (p : ℝ) ^ J.ncard * (1 - p) ^ (V(H) \ J).ncard :=
  setBernoulli_real_eq_finsum_pow_of_subset hV (fun _ (hJ : H.IsIndep _) ↦ hJ.subset_vertexSet) p

/-- The random set `V_p` contains an edge of `H` if and only if it is not independent in `H`. -/
lemma setBernoulli_real_upperClosure_edgeSet (p : I) :
    setBer(V(H), p).real (upperClosure E(H)) = 1 - setBer(V(H), p).real H.indepSets := by
  rw [← setBernoulli_real_compl hV]
  exact setBernoulli_real_congr fun J hJ ↦ by simp [isIndep_iff_notMem_upperClosure hJ]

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

/-- **Harris' inequality** for independent sets: an upper set `𝓐` and `ℐ(H)` are negatively
correlated under `setBer(V(H), p)`. -/
lemma setBernoulli_real_inter_indepSets_le_mul (h𝓐 : IsUpperSet 𝓐) (p : I) :
    setBer(V(H), p).real (𝓐 ∩ H.indepSets) ≤
      setBer(V(H), p).real 𝓐 * setBer(V(H), p).real H.indepSets :=
  setBernoulli_real_inter_le_mul hV h𝓐 H.isLowerSet_indepSets p

/-- Conditioning `V_p` on being independent in `H` does not increase its expected size:
`𝔼[#V_p ; V_p ∈ ℐ(H)] ≤ p * #V(H) * ℙ(V_p ∈ ℐ(H))`. -/
lemma finsum_mem_indepSets_ncard_mul_setBernoulli_real_le (p : I) :
    ∑ᶠ J ∈ H.indepSets, J.ncard * setBer(V(H), p).real {J} ≤
      p * V(H).ncard * setBer(V(H), p).real H.indepSets :=
  finsum_mem_ncard_mul_setBernoulli_real_le hV H.isLowerSet_indepSets p

end Hypergraph
