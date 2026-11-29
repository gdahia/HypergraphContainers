/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Degrees in hypergraphs

The degree `deg_H L` of a set `L` of vertices of a hypergraph `H` is the number of edges of `H`
that contain `L`, and `Δ_ℓ(H)` is the largest degree of a set of `ℓ` vertices.

## Main definitions

* `Hypergraph.degree H L`: the degree `deg_H L` of `L`.
* `Hypergraph.maxDegree H ℓ`: the maximum degree `Δ_ℓ(H)` of a set of `ℓ` vertices.

## Main statements

* `Hypergraph.degree_le_maxDegree`: a set of `ℓ` vertices has degree at most `Δ_ℓ(H)`.
-/

@[expose] public section

open Set

namespace Hypergraph

variable {α : Type*} {H : Hypergraph α} {L : Set α} {ℓ : ℕ}

/-- The degree `deg_H L` of a set `L` in `H`: the number of edges of `H` that contain `L`. -/
noncomputable def degree (H : Hypergraph α) (L : Set α) : ℕ :=
  {e ∈ E(H) | L ⊆ e}.ncard

/-- The maximum degree `Δ_ℓ(H)` of a set of `ℓ` vertices of `H`. If `V(H)` is finite, the supremum
is attained, and it is `0` when `H` has fewer than `ℓ` vertices. -/
noncomputable def maxDegree (H : Hypergraph α) (ℓ : ℕ) : ℕ :=
  sSup (H.degree '' {L | L ⊆ V(H) ∧ L.ncard = ℓ})

/-- If `V(H)` is finite, then a set of `ℓ` vertices of `H` has degree at most `Δ_ℓ(H)`. -/
lemma degree_le_maxDegree (hV : V(H).Finite) (hLV : L ⊆ V(H)) (hL : L.ncard = ℓ) :
    H.degree L ≤ H.maxDegree ℓ :=
  le_csSup ((hV.finite_subsets.subset (t := {L | L ⊆ V(H) ∧ L.ncard = ℓ}) fun _ hM ↦ hM.1).image
    _).bddAbove ⟨L, ⟨hLV, hL⟩, rfl⟩

end Hypergraph
