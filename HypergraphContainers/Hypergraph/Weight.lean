/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Hypergraph.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic

/-!
# The weight of a hypergraph, its uniform parts and its links

The weight `w_q(G) = ∑ᶠ e ∈ E(G), q ^ #e` of a hypergraph `G` is, for `0 ≤ q ≤ 1`, the expected
number of edges of `G` contained in a `q`-random set. A cover of small weight witnesses that the
covered hypergraph is likely to be independent. The weight is subadditive, and it is the sum of the
weights of the uniform parts of `G`.

## Main definitions

* `Hypergraph.weight G q`: the weight `w_q(G)`.
* `Hypergraph.slice G r`: the `r`-uniform part of `G`, made of its edges with `r` vertices.
* `Hypergraph.link G L`: the link `∂_L G` of `L` in `G`, with edges `e \ L` for the edges `e ⊇ L`.

## Main statements

* `Hypergraph.weight_sup_le`: the weight is subadditive.
* `Hypergraph.weight_restrict_le`: removing edges does not increase the weight.
* `Hypergraph.sum_weight_slice`: the weight is the sum of the weights of the uniform parts.
-/

@[expose] public section

open Set

namespace Hypergraph

variable {α : Type*} {G H : Hypergraph α} {L : Set α} {F : Set (Set α)} {q : ℝ} {r : ℕ}

/-! ### The weight -/

/-- The weight `w_q(G) = ∑ᶠ e ∈ E(G), q ^ #e` of a hypergraph `G`. For `0 ≤ q ≤ 1`, it is the
expected number of edges of `G` contained in a `q`-random set. -/
noncomputable def weight (G : Hypergraph α) (q : ℝ) : ℝ :=
  ∑ᶠ e ∈ E(G), q ^ e.ncard

@[simp]
lemma weight_bot (q : ℝ) : (⊥ : Hypergraph α).weight q = 0 := by
  simp [weight]

lemma weight_nonneg (hq : 0 ≤ q) (G : Hypergraph α) : 0 ≤ G.weight q :=
  finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ pow_nonneg hq _

/-- The weight is subadditive: `w_q(G ⊔ H) ≤ w_q(G) + w_q(H)`. -/
lemma weight_sup_le (hG : E(G).Finite) (hH : E(H).Finite) (hq : 0 ≤ q) :
    (G ⊔ H).weight q ≤ G.weight q + H.weight q := by
  rw [weight, weight, weight, edgeSet_sup, ← finsum_mem_union_inter hG hH]
  exact le_add_of_nonneg_right (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ pow_nonneg hq _)

/-- Removing edges does not increase the weight. -/
lemma weight_restrict_le (hG : E(G).Finite) (hq : 0 ≤ q) (F : Set (Set α)) :
    (G.restrict F).weight q ≤ G.weight q := by
  rw [weight, weight, restrict_edgeSet, ← finsum_mem_inter_add_sdiff F hG]
  exact le_add_of_nonneg_right (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ pow_nonneg hq _)

/-! ### Uniform parts -/

variable (G r) in
/-- The `r`-uniform part of `G`: the hypergraph with the vertices of `G` and the edges of `G` with
`r` vertices. -/
def slice : Hypergraph α :=
  G.restrict {e | e.ncard = r}

lemma mem_edgeSet_slice {e : Set α} : e ∈ E(G.slice r) ↔ e ∈ E(G) ∧ e.ncard = r := .rfl

lemma isUniform_slice : (G.slice r).IsUniform r :=
  fun _ he ↦ he.2

/-- If `G` has finitely many edges and the sizes of its edges lie in `t`, then the weight of `G` is
the sum of the weights of its uniform parts. -/
lemma sum_weight_slice (hG : E(G).Finite) {t : Finset ℕ} (ht : ∀ e ∈ E(G), e.ncard ∈ t)
    (q : ℝ) : ∑ r ∈ t, (G.slice r).weight q = G.weight q := by
  classical
  simp_rw [weight, slice, restrict_edgeSet, finsum_mem_eq_finite_toFinset_sum _ hG,
    finsum_mem_eq_finite_toFinset_sum _ (hG.inter_of_left _)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := ncard) fun e he ↦ ht e (hG.mem_toFinset.1 he)]
  congr with r
  congr
  ext e
  simp

/-! ### Links -/

variable (G L) in
/-- The link `∂_L G` of a set `L` in `G`: the hypergraph on `V(G) \ L` with an edge `e \ L` for
every edge `e ⊇ L` of `G`. -/
def link : Hypergraph α :=
  (G.restrict {e | L ⊆ e}).sdiff L

lemma mem_edgeSet_link {f : Set α} : f ∈ E(G.link L) ↔ ∃ e ∈ E(G), L ⊆ e ∧ e \ L = f := by
  simp [link, and_assoc]

end Hypergraph
