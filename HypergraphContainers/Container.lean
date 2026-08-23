/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import Mathlib.Data.Set.Lattice
import Mathlib.Order.Interval.Set.Basic

/-!
# Fingerprints and containers

The conclusion of a container theorem is always the same shape: a family `𝓘` of objects (the
independent sets of a hypergraph, say) is described by a much smaller family `𝒮` of
*fingerprints*, in the sense that every `I ∈ 𝓘` is sandwiched between its fingerprint and a
*container* depending only on that fingerprint. This file isolates that shape, once, for an
arbitrary preordered type of objects.

## Main definitions

For `𝓘 : Set σ` a family of objects of a preorder `σ`:

* `HypergraphContainers.FingerprintFamily 𝓘` bundles a family `𝒮` of fingerprints with a map
  `fingerprint` sending each `I ∈ 𝓘` to a fingerprint `fingerprint I ∈ 𝒮` with
  `fingerprint I ≤ I`.
* `HypergraphContainers.ContainerFamily 𝓘` extends it by a map `container` sending each
  fingerprint to a container, subject to `I ≤ container (fingerprint I)`.
* `HypergraphContainers.ContainerFamily.containers` is the family of containers,
  `container '' 𝒮`.
* `HypergraphContainers.FingerprintFamily.fiber S` is the set of objects with fingerprint `S`;
  `ContainerFamily.fiber_subset_Icc` is the sandwich property `fiber S ⊆ Set.Icc S (container S)`.
* `HypergraphContainers.FingerprintFamily.FingerprintsSatisfy` and
  `HypergraphContainers.ContainerFamily.ContainersSatisfy` say that every fingerprint,
  respectively every container, satisfies a given predicate. Container theorems are statements of
  the form "there is a container family whose fingerprints are small and whose containers are
  almost independent"; the two predicates are what varies between them.

## Main results

* `HypergraphContainers.ContainerFamily.subset_iUnion_Icc` : the intervals
  `[S, container S]`, for `S` a fingerprint, cover `𝓘`. This is the property that makes container
  theorems useful for counting.
* `HypergraphContainers.ContainerFamily.comap` transports a container family along a pair of maps
  that are mutually inverse on the objects and fingerprints involved. It is what lets one prove a
  container theorem for `Finset`s and deduce the one for `Set`s.

## Implementation notes

The almost-independence property of the containers is deliberately *not* a field of
`ContainerFamily`: keeping it separate means that one structure serves every container theorem,
and that weakening the property (as in the passage from the cover container lemma to the packaged
one) is `ContainerFamily.ContainersSatisfy.mono` rather than a new construction.
-/

namespace HypergraphContainers

variable {σ τ : Type*}

section Preorder

variable [Preorder σ] {𝓘 𝓙 : Set σ} {I S C : σ} {P Q : σ → Prop}

/-! ### Fingerprint families -/

/-- A *fingerprint family* for a family `𝓘` of objects of a preorder: a family `𝒮` of
*fingerprints* together with a map assigning to every `I ∈ 𝓘` a fingerprint `fingerprint I ∈ 𝒮`
that is a subobject of `I`. -/
structure FingerprintFamily (𝓘 : Set σ) where
  /-- The family `𝒮` of fingerprints. -/
  fingerprints : Set σ
  /-- The map sending an object to its fingerprint. -/
  fingerprint : σ → σ
  /-- The fingerprint of an object of `𝓘` is a fingerprint of the family. -/
  fingerprint_mem : ∀ ⦃I⦄, I ∈ 𝓘 → fingerprint I ∈ fingerprints
  /-- An object of `𝓘` contains its fingerprint. -/
  fingerprint_le : ∀ ⦃I⦄, I ∈ 𝓘 → fingerprint I ≤ I

namespace FingerprintFamily

variable (𝒮 : FingerprintFamily 𝓘)

/-- The set of objects of `𝓘` whose fingerprint is `S`. Every object of `𝓘` lies in exactly one
fiber, so a fingerprint family with few fingerprints splits `𝓘` into few pieces. -/
def fiber (S : σ) : Set σ := {I ∈ 𝓘 | 𝒮.fingerprint I = S}

variable {𝒮}

@[simp]
lemma mem_fiber : I ∈ 𝒮.fiber S ↔ I ∈ 𝓘 ∧ 𝒮.fingerprint I = S := .rfl

lemma fiber_subset : 𝒮.fiber S ⊆ 𝓘 := fun _ hI ↦ hI.1

lemma mem_fiber_fingerprint (hI : I ∈ 𝓘) : I ∈ 𝒮.fiber (𝒮.fingerprint I) := ⟨hI, rfl⟩

variable (𝒮) in
/-- The fibers over the fingerprints cover `𝓘`. -/
@[simp]
lemma iUnion_fiber : ⋃ S ∈ 𝒮.fingerprints, 𝒮.fiber S = 𝓘 := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ ↦ fiber_subset) fun I hI ↦ ?_
  exact Set.mem_biUnion (𝒮.fingerprint_mem hI) (mem_fiber_fingerprint hI)

/-- Every fingerprint of `𝒮` satisfies `P`. Container theorems assert this for a predicate `P`
bounding the size of a fingerprint. -/
def FingerprintsSatisfy (P : σ → Prop) : Prop := ∀ S ∈ 𝒮.fingerprints, P S

lemma FingerprintsSatisfy.mono (h : 𝒮.FingerprintsSatisfy P) (hPQ : ∀ S, P S → Q S) :
    𝒮.FingerprintsSatisfy Q := fun S hS ↦ hPQ S (h S hS)

lemma FingerprintsSatisfy.and (hP : 𝒮.FingerprintsSatisfy P) (hQ : 𝒮.FingerprintsSatisfy Q) :
    𝒮.FingerprintsSatisfy fun S ↦ P S ∧ Q S := fun S hS ↦ ⟨hP S hS, hQ S hS⟩

lemma FingerprintsSatisfy.fingerprint (h : 𝒮.FingerprintsSatisfy P) (hI : I ∈ 𝓘) :
    P (𝒮.fingerprint I) := h _ (𝒮.fingerprint_mem hI)

/-- A fingerprint family for `𝓘` is one for any subfamily of `𝓘`. -/
@[simps]
def restrict (𝒮 : FingerprintFamily 𝓘) (h : 𝓙 ⊆ 𝓘) : FingerprintFamily 𝓙 where
  fingerprints := 𝒮.fingerprints
  fingerprint := 𝒮.fingerprint
  fingerprint_mem _ hI := 𝒮.fingerprint_mem (h hI)
  fingerprint_le _ hI := 𝒮.fingerprint_le (h hI)

end FingerprintFamily

/-! ### Container families -/

/-- A *container family* for a family `𝓘` of objects of a preorder: a fingerprint family together
with a map sending each fingerprint to a *container*, in such a way that every `I ∈ 𝓘` is
sandwiched between its fingerprint and the container of that fingerprint,
`fingerprint I ≤ I ≤ container (fingerprint I)`.

On its own this is no restriction — see `HypergraphContainers.ContainerFamily.id`. Container
theorems produce a container family whose fingerprints are additionally *small* and whose
containers are additionally *almost independent*; see
`HypergraphContainers.FingerprintFamily.FingerprintsSatisfy` and
`HypergraphContainers.ContainerFamily.ContainersSatisfy`. -/
structure ContainerFamily (𝓘 : Set σ) extends FingerprintFamily 𝓘 where
  /-- The map sending a fingerprint to its container. -/
  container : σ → σ
  /-- An object of `𝓘` is contained in the container of its fingerprint. -/
  le_container : ∀ ⦃I⦄, I ∈ 𝓘 → I ≤ container (fingerprint I)

namespace ContainerFamily

variable (𝒞 : ContainerFamily 𝓘)

/-- The family of containers of `𝒞`: the containers of its fingerprints. -/
def containers : Set σ := 𝒞.container '' 𝒞.fingerprints

variable {𝒞}

@[simp]
lemma mem_containers : C ∈ 𝒞.containers ↔ ∃ S ∈ 𝒞.fingerprints, 𝒞.container S = C := .rfl

lemma container_mem_containers (hS : S ∈ 𝒞.fingerprints) : 𝒞.container S ∈ 𝒞.containers :=
  ⟨S, hS, rfl⟩

lemma container_fingerprint_mem_containers (hI : I ∈ 𝓘) :
    𝒞.container (𝒞.fingerprint I) ∈ 𝒞.containers :=
  container_mem_containers (𝒞.fingerprint_mem hI)

/-- Each object of `𝓘` is contained in one of the containers. -/
lemma exists_mem_containers (hI : I ∈ 𝓘) : ∃ C ∈ 𝒞.containers, I ≤ C :=
  ⟨_, container_fingerprint_mem_containers hI, 𝒞.le_container hI⟩

lemma fingerprint_le_container (hI : I ∈ 𝓘) :
    𝒞.fingerprint I ≤ 𝒞.container (𝒞.fingerprint I) :=
  (𝒞.fingerprint_le hI).trans (𝒞.le_container hI)

/-- **The sandwich property**: an object with fingerprint `S` lies between `S` and the container
of `S`. -/
lemma fiber_subset_Icc (S : σ) : 𝒞.fiber S ⊆ Set.Icc S (𝒞.container S) := by
  rintro I ⟨hI, rfl⟩
  exact ⟨𝒞.fingerprint_le hI, 𝒞.le_container hI⟩

variable (𝒞) in
/-- The intervals from a fingerprint to its container cover `𝓘`. This is the form in which
container theorems are applied to counting problems: `𝓘` is covered by `#𝒮` intervals, each of
which is small when the container of `S` exceeds `S` by little. -/
lemma subset_iUnion_Icc : 𝓘 ⊆ ⋃ S ∈ 𝒞.fingerprints, Set.Icc S (𝒞.container S) := fun _ hI ↦
  Set.mem_biUnion (𝒞.fingerprint_mem hI) (fiber_subset_Icc _ (𝒞.mem_fiber_fingerprint hI))

/-- Every container of `𝒞` satisfies `P`. Container theorems assert this for a predicate `P`
expressing that a container is almost independent. -/
def ContainersSatisfy (P : σ → Prop) : Prop := ∀ C ∈ 𝒞.containers, P C

lemma containersSatisfy_iff : 𝒞.ContainersSatisfy P ↔ ∀ S ∈ 𝒞.fingerprints, P (𝒞.container S) :=
  Set.forall_mem_image

alias ⟨ContainersSatisfy.forall_fingerprints, ContainersSatisfy.of_forall_fingerprints⟩ :=
  containersSatisfy_iff

lemma ContainersSatisfy.mono (h : 𝒞.ContainersSatisfy P) (hPQ : ∀ C, P C → Q C) :
    𝒞.ContainersSatisfy Q := fun C hC ↦ hPQ C (h C hC)

lemma ContainersSatisfy.and (hP : 𝒞.ContainersSatisfy P) (hQ : 𝒞.ContainersSatisfy Q) :
    𝒞.ContainersSatisfy fun C ↦ P C ∧ Q C := fun C hC ↦ ⟨hP C hC, hQ C hC⟩

/-- Every object of `𝓘` is contained in a container satisfying `P`. -/
lemma ContainersSatisfy.exists_container (h : 𝒞.ContainersSatisfy P) (hI : I ∈ 𝓘) :
    ∃ C, I ≤ C ∧ P C :=
  ⟨_, 𝒞.le_container hI, h.forall_fingerprints _ (𝒞.fingerprint_mem hI)⟩

/-- A container family for `𝓘` is one for any subfamily of `𝓘`. -/
@[simps toFingerprintFamily container]
def restrict (𝒞 : ContainerFamily 𝓘) (h : 𝓙 ⊆ 𝓘) : ContainerFamily 𝓙 where
  toFingerprintFamily := 𝒞.toFingerprintFamily.restrict h
  container := 𝒞.container
  le_container _ hI := 𝒞.le_container (h hI)

variable (𝓘) in
/-- The trivial container family, in which every object of `𝓘` is its own fingerprint and its own
container. It witnesses that the sandwich property alone has no content: what a container theorem
provides is a *small* family of fingerprints. -/
@[simps]
def id : ContainerFamily 𝓘 where
  fingerprints := 𝓘
  fingerprint := _root_.id
  fingerprint_mem _ hI := hI
  fingerprint_le _ _ := le_rfl
  container := _root_.id
  le_container _ _ := le_rfl

end ContainerFamily

end Preorder

/-! ### Transport along a pair of maps -/

section comap

variable [Preorder σ] [Preorder τ] {𝓘 : Set σ} {𝓙 : Set τ} {φ : σ → τ} {ψ : τ → σ}

namespace ContainerFamily

/-- Transport a container family for `𝓙 : Set τ` to one for `𝓘 : Set σ` along maps `φ : σ → τ`
and `ψ : τ → σ` such that `φ` maps `𝓘` into `𝓙`, `ψ` is monotone and undoes `φ` on `𝓘`, and `φ`
undoes `ψ` on the fingerprints.

This is how a container theorem proved for finite families of `Finset`s is transferred to one for
`Set`s: take `φ` to be the passage to a `Finset` of vertices and `ψ` the coercion back. -/
@[simps]
def comap (𝒞 : ContainerFamily 𝓙) (hψ : Monotone ψ) (hmap : ∀ I ∈ 𝓘, φ I ∈ 𝓙)
    (hleft : ∀ I ∈ 𝓘, ψ (φ I) = I) (hright : ∀ S ∈ 𝒞.fingerprints, φ (ψ S) = S) :
    ContainerFamily 𝓘 where
  fingerprints := ψ '' 𝒞.fingerprints
  fingerprint I := ψ (𝒞.fingerprint (φ I))
  container C := ψ (𝒞.container (φ C))
  fingerprint_mem _ hI := ⟨_, 𝒞.fingerprint_mem (hmap _ hI), rfl⟩
  fingerprint_le _ hI := by
    simpa only [hleft _ hI] using hψ (𝒞.fingerprint_le (hmap _ hI))
  le_container _ hI := by
    rw [hright _ (𝒞.fingerprint_mem (hmap _ hI))]
    simpa only [hleft _ hI] using hψ (𝒞.le_container (hmap _ hI))

variable {𝒞 : ContainerFamily 𝓙} {hψ : Monotone ψ} {hmap : ∀ I ∈ 𝓘, φ I ∈ 𝓙}
  {hleft : ∀ I ∈ 𝓘, ψ (φ I) = I} {hright : ∀ S ∈ 𝒞.fingerprints, φ (ψ S) = S} {P : σ → Prop}

@[simp]
lemma comap_containers : (𝒞.comap hψ hmap hleft hright).containers = ψ '' 𝒞.containers := by
  simp only [containers, comap_fingerprints, Set.image_image]
  exact Set.image_congr fun S hS ↦ by simp only [comap_container, hright S hS]

lemma comap_fingerprintsSatisfy (h : 𝒞.FingerprintsSatisfy fun S ↦ P (ψ S)) :
    (𝒞.comap hψ hmap hleft hright).FingerprintsSatisfy P := by
  intro S hS
  rw [comap_fingerprints] at hS
  obtain ⟨T, hT, rfl⟩ := hS
  exact h T hT

lemma comap_containersSatisfy (h : 𝒞.ContainersSatisfy fun C ↦ P (ψ C)) :
    (𝒞.comap hψ hmap hleft hright).ContainersSatisfy P := by
  intro C hC
  rw [comap_containers] at hC
  obtain ⟨D, hD, rfl⟩ := hC
  exact h D hD

end ContainerFamily

end comap

end HypergraphContainers
