/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import HypergraphContainers.Container
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Combinatorics.Hypergraph.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Lattice.Nat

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
* `H.ContainerFamily` : a family of containers for the independent sets of `H`, in the sense of
  `HypergraphContainers.ContainerFamily`.

The two notions of *almost independence* that the container theorems establish for their
containers are properties of the induced subhypergraph `H[C]`:

* `H.HasSmallCover p` : `H` is covered by a hypergraph on the same vertex set of `p`-weight at
  most `p|V(H)|`, all of whose edges have at least two vertices. This is the conclusion of the
  cover container lemma (Theorem A).
* `H.IsBalanced p r` : `H` satisfies the balanced supersaturation condition
  `Δ_ℓ(H) < p^(ℓ-1) e(H)/|V(H)|` for every `2 ≤ ℓ ≤ r`; `H.HasNoBalancedSubhypergraph p r` says
  that no spanning subhypergraph of `H` does. The latter is the conclusion of the packaged
  container theorem (Theorem D).

## Implementation notes

Sums over edge sets are written as `finsum`s, since `Hypergraph.edgeSet` is a `Set (Set α)` rather
than a `Finset`. Every such sum in this development is taken over a finite index set: the edges of
a hypergraph with a finite vertex set form a finite family. For the same reason `Hypergraph.degree`
and `Hypergraph.maxDegree` are defined by `Set.ncard` and `sSup` rather than by `Finset.card` and
`Finset.max`.
-/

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

/-! ### Uniformity -/

/-- A hypergraph is *`r`-uniform* if each of its edges has exactly `r` vertices. -/
def IsUniform (H : Hypergraph α) (r : ℕ) : Prop := ∀ e ∈ E(H), e.ncard = r

lemma IsUniform.ncard_eq {r : ℕ} (hH : H.IsUniform r) (he : e ∈ E(H)) : e.ncard = r := hH e he

/-- Uniformity is inherited by any hypergraph whose edges are edges of `H`. -/
lemma IsUniform.mono {r : ℕ} (hH : H.IsUniform r) (hGH : E(G) ⊆ E(H)) : G.IsUniform r :=
  fun _ he ↦ hH _ (hGH he)

/-! ### Induced subhypergraphs -/

/-- The subhypergraph of `H` *induced* by a set `C` of vertices, written `H[C]` in the paper: its
vertex set is `C` and its edges are the edges of `H` that are contained in `C`. -/
@[simps]
def induce (H : Hypergraph α) (C : Set α) : Hypergraph α where
  vertexSet := C
  edgeSet := {e ∈ E(H) | e ⊆ C}
  subset_vertexSet_of_mem_edgeSet' _ he := he.2

lemma mem_edgeSet_induce {C : Set α} : e ∈ E(H.induce C) ↔ e ∈ E(H) ∧ e ⊆ C := .rfl

lemma edgeSet_induce_subset {C : Set α} : E(H.induce C) ⊆ E(H) := fun _ he ↦ he.1

/-- An induced subhypergraph of an `r`-uniform hypergraph is `r`-uniform. -/
lemma IsUniform.induce {r : ℕ} (hH : H.IsUniform r) (C : Set α) : (H.induce C).IsUniform r :=
  hH.mono edgeSet_induce_subset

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

/-! ### Almost independence

The container theorems all have the shape "the independent sets of `H` admit a container family
whose fingerprints are small and whose containers `C` are almost independent". They differ only in
the meaning given to *almost independent*, which is always a property of the induced subhypergraph
`H[C]`; the two used here are the following.
-/

/-- `H` *has a small `p`-cover*: it is covered by a hypergraph `G` on the same vertex set, all of
whose edges have at least two vertices, of `p`-weight at most `p|V(H)|`.

Requiring the edges of `G` to have at least two vertices is what gives the notion content: every
hypergraph is covered by the hypergraph of the singletons of its vertices, whose `p`-weight is
exactly `p|V(H)|`. -/
def HasSmallCover (H : Hypergraph α) (p : ℝ) : Prop :=
  ∃ G : Hypergraph α, V(G) = V(H) ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧ G.Covers H ∧
    G.weight p ≤ p * V(H).ncard

/-- `H` is *`(p, r)`-balanced* if it satisfies the balanced supersaturation condition
`Δ_ℓ(H) < p^(ℓ-1) e(H)/|V(H)|` for every `ℓ` with `2 ≤ ℓ ≤ r`.

This is the hypothesis under which a basic container lemma produces a nontrivial family of
containers for the independent sets of `H`; a hypergraph carrying no such subhypergraph is
therefore one for which recursing would gain nothing. -/
def IsBalanced (H : Hypergraph α) (p : ℝ) (r : ℕ) : Prop :=
  ∀ ℓ, 2 ≤ ℓ → ℓ ≤ r → (H.maxDegree ℓ : ℝ) < p ^ (ℓ - 1) * E(H).ncard / V(H).ncard

/-- `H` *has no balanced subhypergraph*: no spanning subhypergraph of `H` is `(p, r)`-balanced. -/
def HasNoBalancedSubhypergraph (H : Hypergraph α) (p : ℝ) (r : ℕ) : Prop :=
  ∀ ⦃G : Hypergraph α⦄, V(G) = V(H) → E(G) ⊆ E(H) → ¬ G.IsBalanced p r

lemma hasNoBalancedSubhypergraph_iff {p : ℝ} {r : ℕ} :
    H.HasNoBalancedSubhypergraph p r ↔
      ¬ ∃ G : Hypergraph α, V(G) = V(H) ∧ E(G) ⊆ E(H) ∧ G.IsBalanced p r := by
  simp [HasNoBalancedSubhypergraph]

/-! ### Container families -/

/-- A *container family* for `H`: a family of fingerprints, a map sending each independent set of
`H` to its fingerprint, and a map sending each fingerprint to a container, such that every
independent set lies between its fingerprint and the container of that fingerprint.

The container theorems produce such a family whose fingerprints are additionally small
(`HypergraphContainers.FingerprintFamily.FingerprintsSatisfy`) and whose containers are
additionally almost independent
(`HypergraphContainers.ContainerFamily.ContainersSatisfy`). -/
abbrev ContainerFamily (H : Hypergraph α) : Type _ :=
  HypergraphContainers.ContainerFamily H.indepSets

end Hypergraph
