/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Hypergraph.Weight
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Hypergraph.Basic
import HypergraphContainers.Cover

/-!
# Hypergraph container lemmas with logarithmic dependence on the uniformity

The statements of `Challenge.lean`, which are the results of the library with the same names without
the prime.
-/

public section

open scoped Hypergraph

namespace Hypergraph

/-- **The cover container lemma with logarithmic dependence on the uniformity** (Campos and Cheng).
Let `ℋ` be an `r`-bounded hypergraph with a finite vertex set `V`, with `r ≥ 2` and `#V ≥ 2`, and
let `0 < q < δ < 1 / 2`. There are a family `𝒮 ⊆ 2 ^ V` of fingerprints and maps `g : ℐ(ℋ) → 𝒮`
and `f : 𝒮 → 2 ^ V` such that `g I ⊆ I ⊆ f (g I)` for every independent set `I`, and such that
every `S ∈ 𝒮` has at most `13000 * q * log #V * log r * #V / δ` elements and the following.
Writing `C = f S`, there is a hypergraph `𝒢` on `C`, all of whose edges are nonempty, that covers
`ℋ[C]` and has `q`-weight at most `δ * q * #C`. -/
theorem exists_fingerprints_containers_cover' {α : Type*} {ℋ : Hypergraph α}
    (hV : 2 ≤ V(ℋ).ncard) {r : ℕ} (hr : 2 ≤ r) (hH : ℋ.IsBounded r) {q δ : ℝ} (hq₀ : 0 < q)
    (hqδ : q < δ) (hδ : δ < 1 / 2) :
    ∃ 𝒮 ⊆ 𝒫 V(ℋ), ∃ (g : ℋ.indepSets → 𝒮) (f : 𝒮 → 𝒫 V(ℋ)),
      (∀ I, (g I : Set α) ⊆ I ∧ (I : Set α) ⊆ f (g I)) ∧
      ∀ S : 𝒮, (S : Set α).ncard ≤ 13000 * q * Real.log V(ℋ).ncard * Real.log r * V(ℋ).ncard / δ ∧
        ∃ 𝒢 : Hypergraph α, V(𝒢) = f S ∧ (∀ e ∈ E(𝒢), e.Nonempty) ∧
          𝒢.Covers (ℋ.induce (f S)) ∧ 𝒢.weight q ≤ δ * q * (f S : Set α).ncard :=
  exists_fingerprints_containers_cover hV hr hH hq₀ hqδ hδ

/-- **A hypergraph without a light cover is rarely independent** (Campos and Cheng). Let `ℋ` be an
`r`-bounded hypergraph with a finite vertex set `V`, with `r ≥ 2` and `#V ≥ 2`, and let
`0 < p < 1` and `0 < q < δ < 1 / 2`. If `52000 * q * (log #V) ^ 2 * log r ≤ p * δ ^ 2` and every
hypergraph on a subset of `V` with nonempty edges that covers `ℋ` has `q`-weight at least
`2 * δ * q * #V`, then the `p`-random subset of `V` is independent in `ℋ` with probability at most
`exp (-(δ * p * #V / 2))`. -/
theorem finsum_prob_indep_le_exp' {α : Type*} {ℋ : Hypergraph α} (hV : 2 ≤ V(ℋ).ncard) {r : ℕ}
    (hr : 2 ≤ r) (hH : ℋ.IsBounded r) {p q δ : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hqδ : q < δ) (hδ : δ < 1 / 2)
    (hq : 52000 * q * Real.log V(ℋ).ncard ^ 2 * Real.log r ≤ p * δ ^ 2)
    (hcov : ∀ 𝒢 : Hypergraph α, V(𝒢) ⊆ V(ℋ) → (∀ e ∈ E(𝒢), e.Nonempty) →
      𝒢.Covers ℋ → 2 * δ * q * V(ℋ).ncard ≤ 𝒢.weight q) :
    ∑ᶠ J ∈ ℋ.indepSets, p ^ J.ncard * (1 - p) ^ (V(ℋ) \ J).ncard ≤
      Real.exp (-(δ * p * V(ℋ).ncard / 2)) :=
  finsum_prob_indep_le_exp hV hr hH hp₀ hp₁ hq₀ hqδ hδ hq hcov

end Hypergraph
