/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Hypergraph.Image
import Mathlib.Data.Set.Finite.Powerset

/-!
# Fingerprints and containers

A container lemma describes the independent sets of a hypergraph `H` by a family `𝒮` of
fingerprints and maps `g` and `f` such that `g I ∈ 𝒮` and `g I ⊆ I ⊆ f (g I)` for every
independent set `I`. The set `f S` is the container of the fingerprint `S`. This file bundles
these data into structures and shows that a container statement for a hypergraph `H` on `β`
transfers to the image of `H` under an injective map `β → α`.

## Main definitions

* `Hypergraph.FingerprintCollection H`: fingerprints with a choice of a fingerprint inside each
  independent set of `H`.
* `Hypergraph.ContainerFamily H`: a family of sets of vertices that contain all independent sets.
* `Hypergraph.ContainerFingerprintFamily H`: containers indexed by fingerprints.

## Main statements

* `Hypergraph.exists_containerFingerprintFamily_iff`: a `ContainerFingerprintFamily` is a family of
  fingerprints together with maps `g` and `f`.
* `Hypergraph.exists_fingerprints_image`: fingerprints and containers of `H` give fingerprints and
  containers of the image of `H` under an injective map.
-/

@[expose] public section

open Set

namespace Hypergraph

variable {α β : Type*} {H : Hypergraph α} {I : Set α}

/-- A collection of fingerprints for the independent sets of `H`, together with a choice of
fingerprint contained in each independent set. -/
structure FingerprintCollection (H : Hypergraph α) where
  /-- The available fingerprints. -/
  fingerprints : Set (Set α)
  /-- The fingerprint chosen for an independent set. -/
  fingerprint : Set α → Set α
  /-- Fingerprints consist of vertices of `H`. -/
  fingerprint_subset_vertexSet : ∀ S ∈ fingerprints, S ⊆ V(H)
  /-- The chosen fingerprint belongs to the collection. -/
  fingerprint_mem : ∀ I, H.IsIndep I → fingerprint I ∈ fingerprints
  /-- The chosen fingerprint is contained in the independent set. -/
  fingerprint_subset : ∀ I, H.IsIndep I → fingerprint I ⊆ I

/-- A family of sets of vertices that contain all independent sets of `H`. -/
structure ContainerFamily (H : Hypergraph α) where
  /-- The available containers. -/
  containers : Set (Set α)
  /-- Containers consist of vertices of `H`. -/
  container_subset_vertexSet : ∀ C ∈ containers, C ⊆ V(H)
  /-- Every independent set lies in a container. -/
  exists_container : ∀ I, H.IsIndep I → ∃ C ∈ containers, I ⊆ C

/-- A container family indexed by fingerprints. The container of an independent set depends only
on its fingerprint. -/
structure ContainerFingerprintFamily (H : Hypergraph α) extends FingerprintCollection H where
  /-- The container assigned to a fingerprint. -/
  container : Set α → Set α
  /-- Containers consist of vertices of `H`. -/
  container_subset_vertexSet : ∀ S ∈ fingerprints, container S ⊆ V(H)
  /-- An independent set lies in the container assigned to its fingerprint. -/
  subset_container : ∀ I, H.IsIndep I → I ⊆ container (fingerprint I)

namespace FingerprintCollection

/-- On a finite vertex set, there are finitely many fingerprints. -/
lemma finite (F : FingerprintCollection H) (hV : V(H).Finite) : F.fingerprints.Finite :=
  hV.finite_subsets.subset F.fingerprint_subset_vertexSet

end FingerprintCollection

namespace ContainerFamily

/-- On a finite vertex set, there are finitely many containers. -/
lemma finite (F : ContainerFamily H) (hV : V(H).Finite) : F.containers.Finite :=
  hV.finite_subsets.subset F.container_subset_vertexSet

end ContainerFamily

namespace ContainerFingerprintFamily

/-- Forget the fingerprints and keep the image of the container map. -/
def toContainerFamily (F : ContainerFingerprintFamily H) : ContainerFamily H where
  containers := F.container '' F.fingerprints
  container_subset_vertexSet := by
    rintro C ⟨S, hS, rfl⟩
    exact F.container_subset_vertexSet S hS
  exists_container I hI :=
    ⟨F.container (F.fingerprint I), ⟨F.fingerprint I, F.fingerprint_mem I hI, rfl⟩,
      F.subset_container I hI⟩

/-- The chosen fingerprint and container sandwich each independent set. -/
lemma sandwich (F : ContainerFingerprintFamily H) (hI : H.IsIndep I) :
    F.fingerprint I ⊆ I ∧ I ⊆ F.container (F.fingerprint I) :=
  ⟨F.fingerprint_subset I hI, F.subset_container I hI⟩

end ContainerFingerprintFamily

/-- A `ContainerFingerprintFamily` whose containers have a property `P` is a family `𝒮` of
fingerprints together with maps `g` and `f` with `g I ∈ 𝒮` and `g I ⊆ I ⊆ f (g I)` for every
independent set `I`, such that `S` and `f S` are sets of vertices with `P S (f S)` for `S ∈ 𝒮`. -/
lemma exists_containerFingerprintFamily_iff (P : Set α → Set α → Prop) :
    (∃ F : ContainerFingerprintFamily H, ∀ S ∈ F.fingerprints, P S (F.container S)) ↔
      ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
        (∀ I, H.IsIndep I → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
        ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧ P S (f S) := by
  refine ⟨fun ⟨F, hF⟩ ↦ ⟨F.fingerprints, F.fingerprint, F.container,
    fun I hI ↦ ⟨F.fingerprint_mem I hI, F.sandwich hI⟩,
    fun S hS ↦ ⟨F.fingerprint_subset_vertexSet S hS, F.container_subset_vertexSet S hS, hF S hS⟩⟩,
    fun ⟨𝒮, g, f, hg, hf⟩ ↦ ⟨{ fingerprints := 𝒮
                               fingerprint := g
                               fingerprint_subset_vertexSet S hS := (hf S hS).1
                               fingerprint_mem I hI := (hg I hI).1
                               fingerprint_subset I hI := (hg I hI).2.1
                               container := f
                               container_subset_vertexSet S hS := (hf S hS).2.1
                               subset_container I hI := (hg I hI).2.2 },
      fun S hS ↦ (hf S hS).2.2⟩⟩

/-- **Transferring fingerprints and containers along an injective map.** Let `φ : β → α` be
injective and let `H` be a hypergraph on `β`. If the independent sets of `H` have fingerprints and
containers such that `P S (f S)` for every fingerprint `S`, and `P S C` implies
`Q (φ '' S) (φ '' C)`, then the independent sets of the image of `H` have fingerprints and
containers with
`Q S (f S)`. -/
lemma exists_fingerprints_image {φ : β → α} (hφ : Function.Injective φ) {H : Hypergraph β}
    {P : Set β → Set β → Prop} {Q : Set α → Set α → Prop}
    (hPQ : ∀ S C, S ⊆ V(H) → C ⊆ V(H) → P S C → Q (φ '' S) (φ '' C))
    (h : ∃ (𝒮 : Set (Set β)) (g f : Set β → Set β),
      (∀ I, H.IsIndep I → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧ P S (f S)) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I, (H.image φ).IsIndep I → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H.image φ) ∧ f S ⊆ V(H.image φ) ∧ Q S (f S) := by
  obtain ⟨𝒮, g, f, hg, hf⟩ := h
  refine ⟨image φ '' 𝒮, fun I ↦ φ '' g (φ ⁻¹' I), fun S ↦ φ '' f (φ ⁻¹' S), fun I hI ↦ ?_, ?_⟩
  · have hIφ : φ '' (φ ⁻¹' I) = I :=
      image_preimage_eq_of_subset (hI.subset_vertexSet.trans (image_subset_range _ _))
    have hI' : H.IsIndep (φ ⁻¹' I) := by
      refine ⟨by simpa [← image_subset_image_iff hφ, hIφ] using hI.subset_vertexSet,
        fun e he heI ↦ hI.not_subset ⟨e, he, rfl⟩ ?_⟩
      rw [← hIφ]
      exact image_mono heI
    obtain ⟨hgI, hgsub, hsubf⟩ := hg _ hI'
    refine ⟨mem_image_of_mem _ hgI, (image_mono hgsub).trans hIφ.subset, ?_⟩
    dsimp only
    rw [preimage_image_eq _ hφ]
    exact hIφ.symm.subset.trans (image_mono hsubf)
  · rintro _ ⟨S, hS, rfl⟩
    obtain ⟨hSV, hfV, hP⟩ := hf S hS
    dsimp only
    rw [preimage_image_eq _ hφ]
    exact ⟨image_mono hSV, image_mono hfV, hPQ S (f S) hSV hfV hP⟩

/-- **Cover container statements on the subtype `V(H)`.** If the independent sets of the hypergraph
`H.comap (↑)` on the subtype `V(H)` have fingerprints of size at most `b` whose containers `C` are
covered by hypergraphs on `C` of `q`-weight at most `c * #C` whose edges have the property `R`, then
the same holds for `H`, with edges having a property `R'` that `R` implies for images. -/
lemma exists_fingerprints_containers_cover_of_comap {H : Hypergraph α} {b c q : ℝ}
    {R : Set V(H) → Prop} {R' : Set α → Prop} (hR : ∀ e, R e → R' ((↑) '' e))
    (h : ∃ (𝒮 : Set (Set V(H))) (g f : Set V(H) → Set V(H)),
      (∀ I, (H.comap (↑)).IsIndep I → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H.comap (↑)) ∧ f S ⊆ V(H.comap (↑)) ∧ S.ncard ≤ b ∧
        ∃ G : Hypergraph V(H), V(G) = f S ∧ (∀ e ∈ E(G), R e) ∧
          G.Covers ((H.comap (↑)).induce (f S)) ∧ G.weight q ≤ c * (f S).ncard) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I, H.IsIndep I → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧ S.ncard ≤ b ∧
        ∃ G : Hypergraph α, V(G) = f S ∧ (∀ e ∈ E(G), R' e) ∧ G.Covers (H.induce (f S)) ∧
          G.weight q ≤ c * (f S).ncard := by
  have key := exists_fingerprints_image Subtype.val_injective
    (P := fun S C ↦ S.ncard ≤ b ∧ ∃ G : Hypergraph V(H), V(G) = C ∧ (∀ e ∈ E(G), R e) ∧
      G.Covers ((H.comap (↑)).induce C) ∧ G.weight q ≤ c * C.ncard)
    (Q := fun S C ↦ S.ncard ≤ b ∧ ∃ G : Hypergraph α, V(G) = C ∧ (∀ e ∈ E(G), R' e) ∧
      G.Covers (H.induce C) ∧ G.weight q ≤ c * C.ncard) ?_ h
  · rwa [image_comap_val] at key
  · intro S C _ _ ⟨hS, G, hGV, hGR, hGcov, hGw⟩
    have hcov := hGcov.image ((↑) : V(H) → α)
    rw [image_induce Subtype.val_injective, image_comap_val] at hcov
    refine ⟨by rwa [ncard_image_of_injective _ Subtype.val_injective], G.image (↑),
      by rw [Hypergraph.image_vertexSet, hGV], ?_, hcov, ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      exact hR e (hGR e he)
    · rwa [weight_image Subtype.val_injective, ncard_image_of_injective _ Subtype.val_injective]

end Hypergraph
