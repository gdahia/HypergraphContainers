/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.Hypergraph.Basic

/-!
# Degrees in hypergraphs

The degree `deg_H L` of a set `L` of vertices of a hypergraph `H` is the number of edges of `H`
that contain `L`.

## Main definitions

* `Hypergraph.degree H L`: the degree `deg_H L` of `L`.
-/

@[expose] public section

namespace Hypergraph

variable {α : Type*}

/-- The degree `deg_H L` of a set `L` in `H`: the number of edges of `H` that contain `L`. -/
noncomputable def degree (H : Hypergraph α) (L : Set α) : ℕ :=
  {e ∈ E(H) | L ⊆ e}.ncard

end Hypergraph
