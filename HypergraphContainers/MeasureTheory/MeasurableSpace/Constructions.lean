/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Measurable maps and sets on the measurable space of sets

This file complements the measurable space on `Set α` of
`Mathlib.MeasureTheory.MeasurableSpace.Constructions`. Intersecting with a fixed set and taking the
union of a countable family of sets are measurable, and the sets containing a given finite set, or
disjoint from it, form measurable sets.

## Main statements

* `measurable_inter_const`: the map `W ↦ W ∩ u` is measurable.
* `measurable_iUnion`: the map `A ↦ ⋃ j, A j` on countable families of sets is measurable.
* `measurableSet_setOf_coe_finset_subset`: the sets containing a finite set `t` form a measurable
  set.
* `measurableSet_setOf_disjoint_coe_finset`: the sets disjoint from a finite set `t` form a
  measurable set.
-/

public section

variable {α ι : Type*}

@[fun_prop]
lemma measurable_inter_const (u : Set α) : Measurable fun W : Set α ↦ W ∩ u :=
  .of_mem fun i ↦ by simpa using (measurable_set_mem i).and measurable_const

@[fun_prop]
lemma measurable_iUnion [Countable ι] : Measurable fun A : ι → Set α ↦ ⋃ j, A j :=
  .of_mem fun i ↦ by
    simpa using Measurable.exists fun j ↦ (measurable_set_mem i).comp (measurable_pi_apply j)

lemma setOf_coe_finset_subset (t : Finset α) :
    {s : Set α | ↑t ⊆ s} = ⋂ i ∈ t, {s | i ∈ s} := by
  ext
  simp [Set.subset_def]

lemma measurableSet_setOf_coe_finset_subset (t : Finset α) :
    MeasurableSet {s : Set α | ↑t ⊆ s} := by
  rw [setOf_coe_finset_subset]
  exact t.measurableSet_biInter fun i _ ↦ measurableSet_mem i

/-- The sets disjoint from a finite set `t` form a measurable set. -/
lemma measurableSet_setOf_disjoint_coe_finset (t : Finset α) :
    MeasurableSet {s : Set α | Disjoint (t : Set α) s} := by
  rw [(by ext; simp [Set.disjoint_left] :
    {s : Set α | Disjoint (t : Set α) s} = ⋂ i ∈ t, {s | i ∈ s}ᶜ)]
  exact t.measurableSet_biInter fun i _ ↦ (measurableSet_mem i).compl
