/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Notions used by the hypergraph container lemmas

This file collects the definitions needed to state the hypergraph container lemmas of
Campos and Samotij, *Towards an optimal hypergraph container lemma*
([Combinatorica 46, article 24 (2026)](https://link.springer.com/article/10.1007/s00493-026-00214-1)).
The lemmas themselves are stated in
`HypergraphContainers.Challenge`.

## Main definitions

For `H : Hypergraph α`:

* `H.IsIndep I` : the set of vertices `I` is *independent*, i.e. `I ⊆ V(H)` and `I` contains no
  edge of `H`. `H.indepSets` is the family `ℐ(H)` of independent sets.
* `FingerprintCollection H`, `ContainerFamily H`, and `ContainerFingerprintFamily H` bundle
  fingerprint choices, covering families, and containers indexed by fingerprints.
* `H.IsUniform r` : every edge of `H` has exactly `r` vertices.
* `H.induce C` : the induced subhypergraph `H[C]`, whose vertex set is `C` and whose edges are
  the edges of `H` contained in `C`.
* `G.Covers H` : every edge of `H` contains an edge of `G`, i.e. `H ⊆ ⟨G⟩` in the notation of
  the paper.
* `H.weight p` : the *`p`-weight* `w_p(H) = ∑_{E ∈ H} p ^ |E|`, the expected number of edges of
  `H` induced by the `p`-random subset of `V(H)`.
* `H.degree L` : the degree `deg_H L` of a set `L` of vertices, i.e. the number of edges of `H`
  containing `L`; `H.maxDegree ℓ` is the maximum degree `Δ_ℓ(H)` of an `ℓ`-element set of
  vertices.
* `H.indepProb p L` : the probability `ℙ(L ⊆ V_p ∈ ℐ(H))` that the `p`-random subset of `V(H)`
  contains `L` and is independent.

## Implementation notes

Sums over edge sets are written as `finsum`s, since `Hypergraph.edgeSet` is a `Set (Set α)` rather
than a `Finset`. Every such sum in this development is taken over a finite index set: the edges of
a hypergraph with a finite vertex set form a finite family. For the same reason `Hypergraph.degree`
and `Hypergraph.maxDegree` are defined by `Set.ncard` and `sSup` rather than by `Finset.card` and
`Finset.max`.
-/

@[expose] public section

open scoped Hypergraph

variable {α : Type*}

namespace Hypergraph

variable {H G : Hypergraph α} {I e : Set α}

/-! ### Independent sets -/

/-- A set of vertices is *independent* in `H` if it is a set of vertices of `H` that contains no
edge of `H`. -/
def IsIndep (H : Hypergraph α) (I : Set α) : Prop :=
  I ⊆ V(H) ∧ ∀ e ∈ E(H), ¬ e ⊆ I

/-- The family `ℐ(H)` of independent sets of `H`. -/
def indepSets (H : Hypergraph α) : Set (Set α) := {I | H.IsIndep I}

@[simp]
lemma mem_indepSets : I ∈ H.indepSets ↔ H.IsIndep I := .rfl

lemma IsIndep.subset_vertexSet (hI : H.IsIndep I) : I ⊆ V(H) := hI.1

lemma IsIndep.not_subset (hI : H.IsIndep I) (he : e ∈ E(H)) : ¬ e ⊆ I := hI.2 e he

/-- The family of independent sets is decreasing: a subset of an independent set is independent. -/
lemma IsIndep.mono {J : Set α} (hI : H.IsIndep I) (hJI : J ⊆ I) : H.IsIndep J :=
  ⟨hJI.trans hI.1, fun _ he hsub ↦ hI.2 _ he (hsub.trans hJI)⟩

/-! ### Fingerprints and containers -/

/-- A collection of fingerprints for the independent sets of `H`, together with a choice of
fingerprint contained in each independent set. Size bounds are supplied by container theorems. -/
structure FingerprintCollection (H : Hypergraph α) where
  /-- The available fingerprints. -/
  fingerprints : Set (Set α)
  /-- Choose a fingerprint for an independent set. -/
  fingerprint : Set α → Set α
  /-- Fingerprints consist of vertices of `H`. -/
  fingerprint_subset_vertexSet : ∀ S ∈ fingerprints, S ⊆ V(H)
  /-- The chosen fingerprint belongs to the collection. -/
  fingerprint_mem : ∀ I, H.IsIndep I → fingerprint I ∈ fingerprints
  /-- The chosen fingerprint is contained in the independent set. -/
  fingerprint_subset : ∀ I, H.IsIndep I → fingerprint I ⊆ I

/-- A family of vertex sets covering every independent set of `H`. -/
structure ContainerFamily (H : Hypergraph α) where
  /-- The available containers. -/
  containers : Set (Set α)
  /-- Containers consist of vertices of `H`. -/
  container_subset_vertexSet : ∀ C ∈ containers, C ⊆ V(H)
  /-- Every independent set lies in a container. -/
  exists_container : ∀ I, H.IsIndep I → ∃ C ∈ containers, I ⊆ C

/-- A container family indexed by fingerprints, with compatible choices for independent sets.
The container map depends only on the fingerprint. -/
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

/-- Forget fingerprints and retain the image of the container map. -/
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

/-! ### Uniformity -/

/-- A hypergraph is *`r`-uniform* if each of its edges has exactly `r` vertices. -/
def IsUniform (H : Hypergraph α) (r : ℕ) : Prop := ∀ e ∈ E(H), e.ncard = r

/-! ### Induced subhypergraphs -/

/-- The subhypergraph of `H` *induced* by a set `C` of vertices, written `H[C]` in the paper: its
vertex set is `C` and its edges are the edges of `H` that are contained in `C`. -/
@[simps]
def induce (H : Hypergraph α) (C : Set α) : Hypergraph α where
  vertexSet := C
  edgeSet := {e ∈ E(H) | e ⊆ C}
  subset_vertexSet_of_mem_edgeSet' _ he := he.2

lemma mem_edgeSet_induce {C : Set α} : e ∈ E(H.induce C) ↔ e ∈ E(H) ∧ e ⊆ C := .rfl

/-! ### Covers -/

/-- `G` *covers* `H` if every edge of `H` contains some edge of `G`; equivalently, `H` is contained
in the up-set `⟨G⟩` generated by `G`. -/
def Covers (G H : Hypergraph α) : Prop := ∀ e ∈ E(H), ∃ f ∈ E(G), f ⊆ e

lemma Covers.refl (H : Hypergraph α) : H.Covers H := fun e he ↦ ⟨e, he, subset_rfl⟩

/-! ### Finite representations -/

/-- A hypergraph presented by finite vertex and edge sets. -/
noncomputable def ofFinset (V : Finset α) (𝓔 : Finset (Finset α))
    (h𝓔 : ∀ E ∈ 𝓔, E ⊆ V) : Hypergraph α := by
  classical
  exact ⟨V, 𝓔.image (fun E : Finset α ↦ (E : Set α)), fun e he ↦ by
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.1 he
    exact_mod_cast h𝓔 E hE⟩

@[simp]
lemma vertexSet_ofFinset (V : Finset α) (𝓔 : Finset (Finset α))
    (h𝓔 : ∀ E ∈ 𝓔, E ⊆ V) : V(ofFinset V 𝓔 h𝓔) = V := rfl

lemma mem_edgeSet_ofFinset {V : Finset α} {𝓔 : Finset (Finset α)}
    {h𝓔 : ∀ E ∈ 𝓔, E ⊆ V} : e ∈ E(ofFinset V 𝓔 h𝓔) ↔
      ∃ E ∈ 𝓔, (E : Set α) = e := by
  simp only [ofFinset, Finset.mem_coe, Finset.mem_image]

/-- A hypergraph on finitely many vertices has finitely many edges. -/
lemma finite_edgeSet (hV : V(H).Finite) : E(H).Finite :=
  hV.finite_subsets.subset fun _ he ↦ Hypergraph.subset_vertexSet_of_mem_edgeSet he

/-! ### The `p`-weight of a hypergraph -/

/-- The *`p`-weight* of a hypergraph, `w_p(H) = ∑_{E ∈ H} p ^ |E|`. This is the expected number of
edges of `H` induced by the `p`-random subset of `V(H)`. -/
noncomputable def weight (H : Hypergraph α) (p : ℝ) : ℝ := ∑ᶠ e ∈ E(H), p ^ e.ncard

lemma weight_def (p : ℝ) : H.weight p = ∑ᶠ e ∈ E(H), p ^ e.ncard := rfl

lemma weight_ofFinset (V : Finset α) (𝓔 : Finset (Finset α))
    (h𝓔 : ∀ E ∈ 𝓔, E ⊆ V) (p : ℝ) :
    (ofFinset V 𝓔 h𝓔).weight p = ∑ E ∈ 𝓔, p ^ E.card := by
  classical
  rw [weight, ofFinset, finsum_mem_coe_finset,
    Finset.sum_image fun x _ y _ hxy ↦ Finset.coe_injective hxy]
  apply Finset.sum_congr rfl
  intro E hE
  rw [Set.ncard_coe_finset]

lemma weight_eq_finset_sum (𝓔 : Finset (Set α)) (h𝓔 : (𝓔 : Set (Set α)) = E(H)) (p : ℝ) :
    H.weight p = ∑ E ∈ 𝓔, p ^ E.ncard := by
  rw [weight, ← h𝓔, finsum_mem_coe_finset]

@[simp]
lemma weight_bot (p : ℝ) : (⊥ : Hypergraph α).weight p = 0 := by
  simp [weight]

/-! ### The `p`-random subset -/

/-- The probability that the `p`-random subset of `V(H)`, which retains each vertex of `V(H)`
independently with probability `p`, contains `L` and is independent in `H`.

Taking `L = ∅` gives the probability `ℙ(V_p ∈ ℐ(H))` that the random subset is independent, so
that `H.indepProb p L / H.indepProb p ∅` is the conditional probability
`ℙ(L ⊆ V_p | V_p ∈ ℐ(H))`. -/
noncomputable def indepProb (H : Hypergraph α) (p : ℝ) (L : Set α) : ℝ :=
  ∑ᶠ J ∈ {J | H.IsIndep J ∧ L ⊆ J}, p ^ J.ncard * (1 - p) ^ (V(H) \ J).ncard

lemma indepProb_def (H : Hypergraph α) (p : ℝ) (L : Set α) :
    H.indepProb p L = ∑ᶠ J ∈ {J | H.IsIndep J ∧ L ⊆ J},
      p ^ J.ncard * (1 - p) ^ (V(H) \ J).ncard := rfl

/-! ### Degrees -/

/-- The *degree* `deg_H L` of a set `L` of vertices in `H`: the number of edges of `H` that
contain `L`. -/
noncomputable def degree (H : Hypergraph α) (L : Set α) : ℕ := {e ∈ E(H) | L ⊆ e}.ncard

lemma degree_def (L : Set α) : H.degree L = {e ∈ E(H) | L ⊆ e}.ncard := rfl

/-- The *maximum `ℓ`-degree* `Δ_ℓ(H) = max {deg_H L : L ⊆ V(H), |L| = ℓ}`.

When `V(H)` is finite the supremum is over a finite set of naturals and is therefore attained; it
is `0` when `H` has fewer than `ℓ` vertices. -/
noncomputable def maxDegree (H : Hypergraph α) (ℓ : ℕ) : ℕ :=
  sSup (H.degree '' {L | L ⊆ V(H) ∧ L.ncard = ℓ})

lemma degree_le_maxDegree {ℓ : ℕ} {L : Set α} (hV : V(H).Finite) (hLV : L ⊆ V(H))
    (hL : L.ncard = ℓ) : H.degree L ≤ H.maxDegree ℓ :=
  le_csSup (((hV.finite_subsets.subset fun _ hM ↦ hM.1).image _).bddAbove) ⟨L, ⟨hLV, hL⟩, rfl⟩

end Hypergraph
