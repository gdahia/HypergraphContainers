/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import HypergraphContainers.Asymmetric.Sumsets

/-!
# Packaged asymmetric rank reduction

This file packages the phase algorithm in the form used at every grade of the asymmetric
container proof.  It records termination, the fingerprint/container decisions, preservation of
independence, and transfer of all lower-rank codegrees in one theorem.
-/

open Finset

namespace HypergraphContainers.Asymmetric

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] [Inhabited α]

/-- Output specification for one asymmetric rank reduction. -/
structure RankReductionSpec (P : PhaseParams α ι) (I : Finset α) (st : PhaseState α) : Prop where
  stopped : P.Stopped st
  links_uniform : st.links.IsUniform P.part (countProfile P.tail)
  links_indep : st.links.IsIndep I
  positive_subset : st.positive ⊆ I
  negative_disjoint : Disjoint st.negative I
  positive_card : st.positive.card ≤ P.budget
  degree_bound : ∀ T, T.Nonempty → T ⊆ P.V → st.links.degree T ≤ P.threshold T

/-- **Asymmetric rank-reduction theorem.**  This is the typed, multiplicity-preserving phase of
the Morris--Samotij--Saxton algorithm. -/
theorem asymmetric_rank_reduction (P : PhaseParams α ι) {I : Finset α} {A : MultiFamily α}
    (hunif : A.IsUniform P.part (countProfile (P.active :: P.tail)))
    (hind : A.IsIndep I) (hwork : P.WorkBound A)
    (hpos : ∀ T, T.Nonempty → T ⊆ P.V → 0 < P.threshold T) :
    RankReductionSpec P I (P.run I A) := by
  have hstruct := P.run_correct hunif hind
  exact ⟨P.stopped_run hunif hind, hstruct.links_uniform, hstruct.links_indep,
    hstruct.positive_subset, hstruct.negative_disjoint, hstruct.positive_card,
    P.degree_transfer hunif hind hwork hpos⟩

/-- The output family and excluded set are functions of the positive fingerprint. -/
theorem asymmetric_rank_reduction_deterministic (P : PhaseParams α ι)
    {I I' : Finset α} {A : MultiFamily α}
    (hunif : A.IsUniform P.part (countProfile (P.active :: P.tail)))
    (hind : A.IsIndep I) (hind' : A.IsIndep I')
    (hfingerprint : (P.run I A).positive = (P.run I' A).positive) :
    (P.run I A).links = (P.run I' A).links ∧
      (P.run I A).negative = (P.run I' A).negative := by
  have h := P.run_congr hunif hind hind' hfingerprint
  exact ⟨congrArg PhaseState.links h, congrArg PhaseState.negative h⟩

/-! ## The two reductions used by the applications -/

/-- Satisfying Boolean assignments are precisely the inputs to which the literal-lift rank
reduction applies.  This is the formal bridge from the multipartite algorithm to the MSS Boolean
constraint language. -/
theorem mss_literal_independence {β : Type*} [DecidableEq β] {V : Finset β}
    {H : ConstraintFamily β} {h : β → Bool}
    (hHV : ∀ E ∈ H, E.zero ⊆ V ∧ E.one ⊆ V) :
    H.Satisfies h ↔ H.literalLift.IsIndep (Constraint.literalSet V h) := by
  exact (ConstraintFamily.literalLift_isIndep_iff hHV).symm

/-- The product-set instance of the asymmetric statement: the target triple gives an independent
set in the multiplication hypergraph, and any multipartite container decodes to outer factor
containers and an inner product-set container. -/
theorem product_set_container_reduction {β γ κ : Type*}
    [DecidableEq β] [DecidableEq γ] [DecidableEq κ]
    {mul : β → γ → κ} {U₁ : Finset β} {U₂ : Finset γ} {U₃ : Finset κ}
    {X₁ : Finset β} {X₂ : Finset γ} {B A₃ : Finset κ}
    {A₁ : Finset β} {A₂ : Finset γ}
    (hX₁ : X₁ ⊆ U₁) (hX₂ : X₂ ⊆ U₂)
    (hprod : ∀ a ∈ X₁, ∀ b ∈ X₂, mul a b ∈ U₃ → mul a b ∈ B)
    (hcontainer : Relation.encodedSet U₃ X₁ X₂ B ⊆
      A₁.image Sum.inl ∪ A₂.image (Sum.inr ∘ Sum.inl) ∪
        A₃.image (Sum.inr ∘ Sum.inr)) :
    (Relation.family mul U₁ U₂ U₃).IsIndep (Relation.encodedSet U₃ X₁ X₂ B) ∧
      X₁ ⊆ A₁ ∧ X₂ ⊆ A₂ ∧ U₃ \ A₃ ⊆ B := by
  exact ⟨(Relation.family_isIndep_encodedSet_iff hX₁ hX₂).2 hprod,
    Relation.decode_container hcontainer⟩

/-- The Campos--Coulson--Serra--Wötzel sumset reduction is the preceding theorem for addition. -/
theorem sumset_container_reduction {β : Type*} [DecidableEq β] [Add β]
    {U₁ U₂ U₃ X₁ X₂ B A₁ A₂ A₃ : Finset β}
    (hX₁ : X₁ ⊆ U₁) (hX₂ : X₂ ⊆ U₂)
    (hsum : ∀ a ∈ X₁, ∀ b ∈ X₂, a + b ∈ U₃ → a + b ∈ B)
    (hcontainer : Relation.encodedSet U₃ X₁ X₂ B ⊆
      A₁.image Sum.inl ∪ A₂.image (Sum.inr ∘ Sum.inl) ∪
        A₃.image (Sum.inr ∘ Sum.inr)) :
    (Relation.family (· + ·) U₁ U₂ U₃).IsIndep (Relation.encodedSet U₃ X₁ X₂ B) ∧
      X₁ ⊆ A₁ ∧ X₂ ⊆ A₂ ∧ U₃ \ A₃ ⊆ B :=
  product_set_container_reduction hX₁ hX₂ hsum hcontainer

end HypergraphContainers.Asymmetric
