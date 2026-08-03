/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import HypergraphContainers.Asymmetric.Defs
import Mathlib.Data.Nat.Pairing

/-!
# Multipartite profiles and tagged links

The rank-reduction algorithm is driven by a list of active parts.  The multiplicity of a part in
the list is the number of vertices from that part in every current edge.  Removing a queried
vertex removes the head of this schedule.
-/

open Finset

namespace HypergraphContainers.Asymmetric

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- The multipartite profile encoded by a phase schedule. -/
def countProfile (schedule : List ι) (i : ι) : ℕ := schedule.count i

@[simp]
lemma countProfile_nil (i : ι) : countProfile ([] : List ι) i = 0 := rfl

@[simp]
lemma countProfile_cons (c : ι) (schedule : List ι) (i : ι) :
    countProfile (c :: schedule) i = countProfile schedule i + if c = i then 1 else 0 := by
  rw [countProfile, countProfile]
  by_cases hci : c = i
  · subst i
    rw [List.count_cons_self, if_pos rfl]
  · rw [List.count_cons_of_ne hci, if_neg hci, Nat.add_zero]

lemma profile_erase_head {part : α → ι} {c i : ι} {schedule : List ι}
    {E : Finset α} {v : α} (hprof : MultiFamily.HasProfile part (countProfile (c :: schedule)) E)
    (hpart : part v = c) (hv : v ∈ E) :
    MultiFamily.profile part (E.erase v) i = countProfile schedule i := by
  rw [MultiFamily.profile, Finset.filter_erase]
  by_cases hci : c = i
  · subst i
    have hp := hprof c
    rw [MultiFamily.profile] at hp
    have hvf : v ∈ E.filter fun x ↦ part x = c := Finset.mem_filter.2 ⟨hv, hpart⟩
    rw [Finset.card_erase_of_mem hvf, hp]
    simp [countProfile]
  · have hvf : v ∉ E.filter fun x ↦ part x = i := by
      simp only [Finset.mem_filter, not_and]
      intro _ hvi
      exact hci (hpart ▸ hvi)
    have hp := hprof i
    rw [MultiFamily.profile] at hp
    rw [Finset.erase_eq_of_notMem hvf, hp]
    simp [countProfile, hci]

/-- The tagged link inserted at query number `j`. -/
def taggedLink (j : ℕ) (v : α) (A : MultiFamily α) : MultiFamily α :=
  (A.filter fun e ↦ v ∈ e.1).image fun e ↦ (e.1.erase v, Nat.pair j e.2)

lemma mem_taggedLink {j : ℕ} {v : α} {A : MultiFamily α} {f : TaggedEdge α} :
    f ∈ taggedLink j v A ↔
      ∃ e ∈ A, v ∈ e.1 ∧ (e.1.erase v, Nat.pair j e.2) = f := by
  simp [taggedLink, and_assoc]

lemma taggedLink_map_injective (j : ℕ) (v : α) :
    Set.InjOn (fun e : TaggedEdge α ↦ (e.1.erase v, Nat.pair j e.2))
      {e | v ∈ e.1} := by
  intro e he f hf hef
  have htag : e.2 = f.2 := (Nat.pair_eq_pair.1 (congrArg Prod.snd hef)).2
  apply Prod.ext
  · exact Finset.erase_injOn' v he hf (congrArg Prod.fst hef)
  · exact htag

lemma card_taggedLink (j : ℕ) (v : α) (A : MultiFamily α) :
    (taggedLink j v A).card = A.degree {v} := by
  rw [taggedLink, Finset.card_image_iff.mpr]
  · simp [MultiFamily.degree]
  · intro e he f hf hef
    exact taggedLink_map_injective j v (Finset.mem_filter.1 he).2
      (Finset.mem_filter.1 hf).2 hef

/-- A codegree in a tagged link is the corresponding old codegree with the queried vertex
adjoined.  The disjointness hypothesis is automatic for sets of the lower profile that can occur
in the link. -/
lemma degree_taggedLink {j : ℕ} {v : α} {A : MultiFamily α} {T : Finset α} (hvT : v ∉ T) :
    (taggedLink j v A).degree T = A.degree (insert v T) := by
  classical
  rw [MultiFamily.degree, taggedLink, Finset.filter_image]
  rw [Finset.card_image_iff.mpr]
  · congr 1
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨heA, hve⟩, hTerase⟩
      refine ⟨heA, Finset.insert_subset_iff.2 ⟨hve, ?_⟩⟩
      exact fun x hx ↦ Finset.mem_of_mem_erase (hTerase hx)
    · rintro ⟨heA, hins⟩
      have hi := Finset.insert_subset_iff.1 hins
      refine ⟨⟨heA, hi.1⟩, ?_⟩
      intro x hx
      exact Finset.mem_erase.2 ⟨fun hxv ↦ hvT (hxv ▸ hx), hi.2 hx⟩
  · intro e he f hf hef
    exact taggedLink_map_injective j v (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).2
      (Finset.mem_filter.1 (Finset.mem_filter.1 hf).1).2 hef

lemma taggedLink_uniform {j : ℕ} {part : α → ι} {c : ι} {schedule : List ι}
    {v : α} {A : MultiFamily α}
    (hunif : A.IsUniform part (countProfile (c :: schedule))) (hpart : part v = c) :
    (taggedLink j v A).IsUniform part (countProfile schedule) := by
  intro f hf i
  obtain ⟨e, he, hve, rfl⟩ := mem_taggedLink.1 hf
  exact profile_erase_head (hunif e he) hpart hve

lemma taggedLink_isIndep {j : ℕ} {v : α} {A : MultiFamily α} {I : Finset α}
    (hind : A.IsIndep I) (hvI : v ∈ I) : (taggedLink j v A).IsIndep I := by
  intro f hf hfI
  obtain ⟨e, he, hve, rfl⟩ := mem_taggedLink.1 hf
  apply hind e he
  intro x hx
  by_cases hxv : x = v
  · simpa [hxv] using hvI
  · exact hfI (Finset.mem_erase.2 ⟨hxv, hx⟩)

end HypergraphContainers.Asymmetric
