/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Hypergraph.Basic

/-!
# Hypergraph container lemmas with logarithmic dependence on the uniformity

Theorems 1.1 and 2.3 of Campos and Cheng, *Containers meets Park–Pham*,
[arXiv:2612.07914](https://arxiv.org/abs/2612.07914). Theorem 2.3 is the weaker version of their
Theorem 1.2 with `δ ^ 2` in place of `δ` in the condition on `p`.

Hypergraphs are Mathlib's `Hypergraph`. Bounded hypergraphs, independent sets, induced
subhypergraphs, covers and the `q`-weight are defined below. The hypothesis `2 ≤ V(ℋ).ncard` says
that `ℋ` has a finite vertex set with at least two vertices, since `Set.ncard` is `0` on infinite
sets. Probabilities are written out in the statements: the `p`-random subset of a finite set `W`
lies in a family `𝒜` with probability `∑ᶠ J ∈ 𝒜, p ^ J.ncard * (1 - p) ^ (W \ J).ncard`.

The proofs are in `Solution.lean`.
-/

@[expose] public section

open scoped Hypergraph

namespace Hypergraph

/-- A hypergraph is `r`-bounded if each of its edges has at most `r` vertices. -/
def IsBounded {α : Type*} (ℋ : Hypergraph α) (r : ℕ) : Prop :=
  ∀ e ∈ E(ℋ), e.ncard ≤ r

/-- A set `I` is independent in `ℋ` if it is a set of vertices of `ℋ` that contains no edge of `ℋ`.
-/
def IsIndep {α : Type*} (ℋ : Hypergraph α) (I : Set α) : Prop :=
  I ⊆ V(ℋ) ∧ ∀ e ∈ E(ℋ), ¬e ⊆ I

/-- The family `ℐ(ℋ)` of independent sets of `ℋ`. -/
def indepSets {α : Type*} (ℋ : Hypergraph α) : Set (Set α) :=
  {I | ℋ.IsIndep I}

/-- The subhypergraph `ℋ[C]` of `ℋ` induced by a set `C`: its vertex set is `C` and its edges are
the edges of `ℋ` contained in `C`. -/
def induce {α : Type*} (ℋ : Hypergraph α) (C : Set α) : Hypergraph α where
  vertexSet := C
  edgeSet := {e ∈ E(ℋ) | e ⊆ C}
  subset_vertexSet_of_mem_edgeSet' _ he := he.2

/-- A hypergraph `𝒢` covers `ℋ` if every edge of `ℋ` contains an edge of `𝒢`. -/
def Covers {α : Type*} (𝒢 ℋ : Hypergraph α) : Prop :=
  ∀ e ∈ E(ℋ), ∃ f ∈ E(𝒢), f ⊆ e

/-- The `q`-weight `w_q(𝒢) = ∑ᶠ e ∈ E(𝒢), q ^ #e` of a hypergraph `𝒢`. -/
noncomputable def weight {α : Type*} (𝒢 : Hypergraph α) (q : ℝ) : ℝ :=
  ∑ᶠ e ∈ E(𝒢), q ^ e.ncard

/-- **The cover container lemma with logarithmic dependence on the uniformity** (Campos and Cheng).
Let `ℋ` be an `r`-bounded hypergraph with a finite vertex set `V`, with `r ≥ 2` and `#V ≥ 2`, and
let `0 < q < δ < 1 / 2`. There are a family `𝒮 ⊆ 2 ^ V` of fingerprints and maps `f : ℐ(ℋ) → 𝒮`
and `g : 𝒮 → 2 ^ V` such that `f I ⊆ I ⊆ g (f I)` for every independent set `I`, and such that
every `S ∈ 𝒮` has at most `13000 * q * log #V * log r * #V / δ` elements and the following.
Writing `C = g S`, there is a hypergraph `𝒢` on `C`, all of whose edges are nonempty, that covers
`ℋ[C]` and has `q`-weight at most `δ * q * #C`. -/
theorem exists_fingerprints_containers_cover' {α : Type*} {ℋ : Hypergraph α}
    (hV : 2 ≤ V(ℋ).ncard) {r : ℕ} (hr : 2 ≤ r) (hH : ℋ.IsBounded r) {q δ : ℝ} (hq₀ : 0 < q)
    (hqδ : q < δ) (hδ : δ < 1 / 2) :
    ∃ 𝒮 ⊆ 𝒫 V(ℋ), ∃ (f : ℋ.indepSets → 𝒮) (g : 𝒮 → 𝒫 V(ℋ)),
      (∀ I, (f I : Set α) ⊆ I ∧ (I : Set α) ⊆ g (f I)) ∧
      ∀ S : 𝒮, (S : Set α).ncard ≤ 13000 * q * Real.log V(ℋ).ncard * Real.log r * V(ℋ).ncard / δ ∧
        ∃ 𝒢 : Hypergraph α, V(𝒢) = g S ∧ (∀ e ∈ E(𝒢), e.Nonempty) ∧
          𝒢.Covers (ℋ.induce (g S)) ∧ 𝒢.weight q ≤ δ * q * (g S : Set α).ncard :=
  sorry

/-- **A hypergraph without a light cover is rarely independent** (Campos and Cheng). Let `ℋ` be an
`r`-bounded hypergraph with a finite vertex set `V`, with `r ≥ 2` and `#V ≥ 2`, and let
`0 < q < δ < 1 / 2` and `p ≤ 1`. If `52000 * log (1 / δ) * log #V * log r * q / δ ^ 2 ≤ p` and
every hypergraph on a subset of `V` with nonempty edges that covers `ℋ` has `q`-weight at least
`4 * δ * q * #V`, then the `p`-random subset of `V` is independent in `ℋ` with probability at most
`exp (-(δ * p * #V))`. -/
theorem finsum_prob_indep_le_exp' {α : Type*} {ℋ : Hypergraph α} (hV : 2 ≤ V(ℋ).ncard) {r : ℕ}
    (hr : 2 ≤ r) (hH : ℋ.IsBounded r) {p q δ : ℝ} (hp₁ : p ≤ 1) (hq₀ : 0 < q) (hqδ : q < δ)
    (hδ : δ < 1 / 2)
    (hp : 52000 * Real.log (1 / δ) * Real.log V(ℋ).ncard * Real.log r * q / δ ^ 2 ≤ p)
    (hcov : ∀ 𝒢 : Hypergraph α, V(𝒢) ⊆ V(ℋ) → (∀ e ∈ E(𝒢), e.Nonempty) →
      𝒢.Covers ℋ → 4 * δ * q * V(ℋ).ncard ≤ 𝒢.weight q) :
    ∑ᶠ J ∈ ℋ.indepSets, p ^ J.ncard * (1 - p) ^ (V(ℋ) \ J).ncard ≤
      Real.exp (-(δ * p * V(ℋ).ncard)) :=
  sorry

end Hypergraph
