/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Weights, links and uniform parts of finite set families

The container algorithms of this development manipulate finite families of finite sets. This file
develops the small amount of infrastructure that they need: the `p`-weight of a family, the link of
a set in a family, and the decomposition of a family into its uniform parts.

## Main definitions

For `𝓕 : Finset (Finset α)`, a real `p` and `L : Finset α`:

* `HypergraphContainers.wt p 𝓕` is the *`p`-weight* `w_p(𝓕) = ∑_{E ∈ 𝓕} p ^ |E|`.
* `HypergraphContainers.unif s 𝓕` is the family `𝓕^s` of members of `𝓕` of cardinality `s`.
* `HypergraphContainers.link L 𝓕` is the *link* `∂_L 𝓕 = {E \ L : L ⊆ E ∈ 𝓕}`.
-/

@[expose] public section

open Finset

namespace HypergraphContainers

variable {α : Type*} {p : ℝ} {s : ℕ} {L : Finset α} {𝓕 𝓖 : Finset (Finset α)}

/-! ### The `p`-weight of a family -/

/-- The *`p`-weight* `w_p(𝓕) = ∑_{E ∈ 𝓕} p ^ |E|` of a finite family of finite sets. -/
noncomputable def wt (p : ℝ) (𝓕 : Finset (Finset α)) : ℝ := ∑ E ∈ 𝓕, p ^ E.card

@[simp]
lemma wt_empty (p : ℝ) : wt p (∅ : Finset (Finset α)) = 0 := Finset.sum_empty

lemma wt_union_le [DecidableEq α] (hp : 0 ≤ p) (𝓕 𝓖 : Finset (Finset α)) :
    wt p (𝓕 ∪ 𝓖) ≤ wt p 𝓕 + wt p 𝓖 := by
  simp only [wt]
  linarith [Finset.sum_union_inter (s₁ := 𝓕) (s₂ := 𝓖) (f := fun E : Finset α ↦ p ^ E.card),
    Finset.sum_nonneg (fun E (_ : E ∈ 𝓕 ∩ 𝓖) ↦ pow_nonneg hp E.card)]

/-! ### Uniform parts -/

/-- The `s`-uniform part `𝓕^s = {E ∈ 𝓕 : |E| = s}` of a family. -/
def unif (s : ℕ) (𝓕 : Finset (Finset α)) : Finset (Finset α) := {E ∈ 𝓕 | E.card = s}

@[simp]
lemma mem_unif {E : Finset α} : E ∈ unif s 𝓕 ↔ E ∈ 𝓕 ∧ E.card = s := Finset.mem_filter

/-- The weights of the uniform parts of a family sum to its weight. -/
lemma sum_wt_unif (t : Finset ℕ) (h : ∀ E ∈ 𝓕, E.card ∈ t) :
    ∑ s ∈ t, wt p (unif s 𝓕) = wt p 𝓕 :=
  Finset.sum_fiberwise_of_maps_to h _

/-! ### Links -/

/-- The *link* `∂_L 𝓕 = {E \ L : L ⊆ E ∈ 𝓕}` of `L` in `𝓕`. -/
def link [DecidableEq α] (L : Finset α) (𝓕 : Finset (Finset α)) : Finset (Finset α) :=
  {E ∈ 𝓕 | L ⊆ E}.image (· \ L)

end HypergraphContainers
