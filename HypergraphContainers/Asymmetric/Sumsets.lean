/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import HypergraphContainers.Asymmetric.Phase
import Mathlib.Data.Finset.Prod

/-!
# The tripartite encoding of product and sumset problems

For a map `mul : α → β → γ`, the relation hypergraph has one edge
`{in₁ a, in₂ b, in₃ (mul a b)}` for every allowed pair.  The independent set associated with
`X₁, X₂, B` contains `X₁`, `X₂`, and the complement of `B` in the product universe.  Its
independence is exactly the assertion `mul '' (X₁ × X₂) ⊆ B`.

This is the formal reduction used to pass from the multipartite asymmetric container theorem to
the Campos--Coulson--Serra--Wötzel product-set container theorem.  Addition is obtained by taking
`mul := (· + ·)`.
-/

open Finset

namespace HypergraphContainers.Asymmetric

/-- Three disjoint labelled copies of the vertex types. -/
abbrev RelVertex (α β γ : Type*) := α ⊕ (β ⊕ γ)

namespace Relation

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- The tripartite edge encoding the equation `mul a b = c`. -/
def edge (mul : α → β → γ) (a : α) (b : β) : Finset (RelVertex α β γ) :=
  {Sum.inl a, Sum.inr (Sum.inl b), Sum.inr (Sum.inr (mul a b))}

@[simp]
lemma mem_edge {mul : α → β → γ} {a : α} {b : β} {x : RelVertex α β γ} :
    x ∈ edge mul a b ↔
      x = Sum.inl a ∨ x = Sum.inr (Sum.inl b) ∨ x = Sum.inr (Sum.inr (mul a b)) := by
  simp [edge]

/-- The finite multiplication/relation hypergraph induced by three finite parts. -/
def family (mul : α → β → γ) (U₁ : Finset α) (U₂ : Finset β) (U₃ : Finset γ) :
    MultiFamily (RelVertex α β γ) :=
  ((U₁ ×ˢ U₂).filter fun p ↦ mul p.1 p.2 ∈ U₃).image
    fun p ↦ (edge mul p.1 p.2, 0)

lemma mem_family {mul : α → β → γ} {U₁ : Finset α} {U₂ : Finset β} {U₃ : Finset γ}
    {e : TaggedEdge (RelVertex α β γ)} :
    e ∈ family mul U₁ U₂ U₃ ↔
      ∃ a ∈ U₁, ∃ b ∈ U₂, mul a b ∈ U₃ ∧ (edge mul a b, 0) = e := by
  simp [family, and_assoc]

/-- The independent set encoding `X₁`, `X₂`, and the complement of the proposed product set `B`. -/
def encodedSet (U₃ : Finset γ) (X₁ : Finset α) (X₂ : Finset β) (B : Finset γ) :
    Finset (RelVertex α β γ) :=
  X₁.image Sum.inl ∪ X₂.image (Sum.inr ∘ Sum.inl) ∪
    (U₃ \ B).image (Sum.inr ∘ Sum.inr)

@[simp]
lemma inl_mem_encodedSet {U₃ : Finset γ} {X₁ : Finset α} {X₂ : Finset β} {B : Finset γ}
    {a : α} : Sum.inl a ∈ encodedSet U₃ X₁ X₂ B ↔ a ∈ X₁ := by
  simp [encodedSet]

@[simp]
lemma inr_inl_mem_encodedSet {U₃ : Finset γ} {X₁ : Finset α} {X₂ : Finset β}
    {B : Finset γ} {b : β} : Sum.inr (Sum.inl b) ∈ encodedSet U₃ X₁ X₂ B ↔ b ∈ X₂ := by
  simp [encodedSet]

@[simp]
lemma inr_inr_mem_encodedSet {U₃ : Finset γ} {X₁ : Finset α} {X₂ : Finset β}
    {B : Finset γ} {c : γ} :
    Sum.inr (Sum.inr c) ∈ encodedSet U₃ X₁ X₂ B ↔ c ∈ U₃ ∧ c ∉ B := by
  simp [encodedSet]

lemma edge_subset_encodedSet_iff {mul : α → β → γ} {U₃ : Finset γ} {X₁ : Finset α}
    {X₂ : Finset β} {B : Finset γ} {a : α} {b : β} :
    edge mul a b ⊆ encodedSet U₃ X₁ X₂ B ↔
      a ∈ X₁ ∧ b ∈ X₂ ∧ mul a b ∈ U₃ ∧ mul a b ∉ B := by
  simp only [Finset.subset_iff, mem_edge]
  aesop

/-- The fundamental product-set encoding equivalence. -/
theorem family_isIndep_encodedSet_iff {mul : α → β → γ} {U₁ : Finset α}
    {U₂ : Finset β} {U₃ : Finset γ} {X₁ : Finset α} {X₂ : Finset β} {B : Finset γ}
    (hX₁ : X₁ ⊆ U₁) (hX₂ : X₂ ⊆ U₂) :
    (family mul U₁ U₂ U₃).IsIndep (encodedSet U₃ X₁ X₂ B) ↔
      ∀ a ∈ X₁, ∀ b ∈ X₂, mul a b ∈ U₃ → mul a b ∈ B := by
  constructor
  · intro hind a ha b hb hab
    by_contra hnB
    apply hind (edge mul a b, 0)
    · exact mem_family.2 ⟨a, hX₁ ha, b, hX₂ hb, hab, rfl⟩
    · exact edge_subset_encodedSet_iff.2 ⟨ha, hb, hab, hnB⟩
  · intro hprod e he hsub
    obtain ⟨a, haU, b, hbU, habU, rfl⟩ := mem_family.1 he
    have hdata := edge_subset_encodedSet_iff.1 hsub
    exact hdata.2.2.2 (hprod a hdata.1 b hdata.2.1 habU)

/-- A multipartite container containing the encoded independent set gives outer containers for
the factors and an inner container for their product set. -/
theorem decode_container {U₃ : Finset γ} {X₁ : Finset α}
    {X₂ : Finset β} {B A₃ : Finset γ} {A₁ : Finset α} {A₂ : Finset β}
    (hsub : encodedSet U₃ X₁ X₂ B ⊆
      A₁.image Sum.inl ∪ A₂.image (Sum.inr ∘ Sum.inl) ∪ A₃.image (Sum.inr ∘ Sum.inr)) :
    X₁ ⊆ A₁ ∧ X₂ ⊆ A₂ ∧ U₃ \ A₃ ⊆ B := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have := hsub (inl_mem_encodedSet.2 ha)
    simpa using this
  · intro b hb
    have := hsub (inr_inl_mem_encodedSet.2 hb)
    simpa using this
  · intro c hc
    by_contra hcB
    have hcenc : Sum.inr (Sum.inr c) ∈ encodedSet U₃ X₁ X₂ B :=
      inr_inr_mem_encodedSet.2 ⟨(Finset.mem_sdiff.1 hc).1, hcB⟩
    have hcA := hsub hcenc
    have : c ∈ A₃ := by simpa using hcA
    exact (Finset.mem_sdiff.1 hc).2 this

/-- Additive version of the independent-set encoding. -/
theorem sum_family_isIndep_encodedSet_iff [Add γ] {U₁ U₂ U₃ X₁ X₂ B : Finset γ}
    (hX₁ : X₁ ⊆ U₁) (hX₂ : X₂ ⊆ U₂) :
    (family (· + ·) U₁ U₂ U₃).IsIndep (encodedSet U₃ X₁ X₂ B) ↔
      ∀ a ∈ X₁, ∀ b ∈ X₂, a + b ∈ U₃ → a + b ∈ B :=
  family_isIndep_encodedSet_iff hX₁ hX₂

end Relation

end HypergraphContainers.Asymmetric
