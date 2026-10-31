/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Hypergraph.Basic

/-!
# Hypergraph container lemmas

Theorems E and A of Campos and Samotij, *Towards an optimal hypergraph container lemma*,
[Combinatorica 46, article 24 (2026)](https://link.springer.com/article/10.1007/s00493-026-00214-1),
and the two theorems of Campos and Cheng, *A hypergraph container lemma with logarithmic dependence
on the uniformity*, a note that is not publicly available.

Hypergraphs are Mathlib's `Hypergraph`, and the notions of the sources are written out in the
statements. A set `I` is independent in `H` if `I ⊆ V(H)` and `¬ e ⊆ I` for every `e ∈ E(H)`. A
hypergraph `G` covers `H[C]` if every `e ∈ E(H)` with `e ⊆ C` contains an edge of `G`. The
`p`-weight of `G` is `∑ᶠ e ∈ E(G), p ^ e.ncard`. The `p`-random subset of a finite set `W` lies in a
family `𝒜` with probability `∑ᶠ J ∈ 𝒜, p ^ J.ncard * (1 - p) ^ (W \ J).ncard`.

The proofs are in `Solution.lean`.
-/

@[expose] public section

open scoped Hypergraph

namespace Hypergraph

/-- **The interpolating container lemma** (Theorem E of Campos and Samotij). Let `H` be a hypergraph
with a finite vertex set `V` and let `0 < p ≤ δ < 1`. There are a family `𝒮` of fingerprints and
maps `g` and `f` such that `g I ∈ 𝒮` and `g I ⊆ I ⊆ f (g I)` for every independent set `I`, and such
that every `S ∈ 𝒮` satisfies `δ * #S ≤ p * #V` and the following. Writing `C = f S`, there is a
hypergraph `G` on `C \ S`, all of whose edges have at least two vertices, that covers `H[C]`, and
for every independent set `L` of `G` the `p`-random subset of `C \ S` contains `L` with conditional
probability at least `(1 - δ) ^ #L * p ^ #L`, given that it is independent in `G`. -/
theorem exists_fingerprints_containers_interpolating' {α : Type*} {H : Hypergraph α}
    (hV : V(H).Finite) {p δ : ℝ} (hp₀ : 0 < p) (hpδ : p ≤ δ) (hδ : δ < 1) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I ⊆ V(H), (∀ e ∈ E(H), ¬ e ⊆ I) → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧ δ * S.ncard ≤ p * V(H).ncard ∧
        ∃ G : Hypergraph α, V(G) = f S \ S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧
          (∀ e ∈ E(H), e ⊆ f S → ∃ e' ∈ E(G), e' ⊆ e) ∧
          ∀ L ⊆ V(G), (∀ e ∈ E(G), ¬ e ⊆ L) →
            (1 - δ) ^ L.ncard * p ^ L.ncard ≤
              (∑ᶠ J ∈ {J | J ⊆ V(G) ∧ (∀ e ∈ E(G), ¬ e ⊆ J) ∧ L ⊆ J},
                p ^ J.ncard * (1 - p) ^ (V(G) \ J).ncard) /
              ∑ᶠ J ∈ {J | J ⊆ V(G) ∧ ∀ e ∈ E(G), ¬ e ⊆ J},
                p ^ J.ncard * (1 - p) ^ (V(G) \ J).ncard :=
  sorry

/-- **The cover container lemma** (Theorem A of Campos and Samotij). Let `H` be an `s`-uniform
hypergraph with a finite vertex set `V` and let `0 < p ≤ 1 / (8 * s ^ 2)`. There are a family `𝒮` of
fingerprints and maps `g` and `f` such that `g I ∈ 𝒮` and `g I ⊆ I ⊆ f (g I)` for every independent
set `I`, and such that every `S ∈ 𝒮` has at most `8 * s ^ 2 * p * #V` elements and the following.
Writing `C = f S`, there is a hypergraph `G` on `C`, all of whose edges have at least two vertices,
that covers `H[C]` and has `p`-weight at most `p * #C`. -/
theorem exists_fingerprints_containers_cover_two_le' {α : Type*} {H : Hypergraph α}
    (hV : V(H).Finite) {s : ℕ} (hH : ∀ e ∈ E(H), e.ncard = s) {p : ℝ} (hp₀ : 0 < p)
    (hp : p ≤ 1 / (8 * s ^ 2)) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I ⊆ V(H), (∀ e ∈ E(H), ¬ e ⊆ I) → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧ S.ncard ≤ 8 * s ^ 2 * p * V(H).ncard ∧
        ∃ G : Hypergraph α, V(G) = f S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧
          (∀ e ∈ E(H), e ⊆ f S → ∃ e' ∈ E(G), e' ⊆ e) ∧
          ∑ᶠ e ∈ E(G), p ^ e.ncard ≤ p * (f S).ncard :=
  sorry

/-- **The cover container lemma with logarithmic dependence on the uniformity** (Campos and Cheng).
Let `H` be an `r`-uniform hypergraph with a finite vertex set `V` and let `0 < q < δ < 1 / 2`. There
are a family `𝒮` of fingerprints and maps `g` and `f` such that `g I ∈ 𝒮` and `g I ⊆ I ⊆ f (g I)`
for every independent set `I`, and such that every `S ∈ 𝒮` has at most
`5000 * q * (1 + log #V) * (1 + log r) * #V / δ` elements and the following. Writing `C = f S`,
there is a hypergraph `G` on `C`, all of whose edges are nonempty, that covers `H[C]` and has
`q`-weight at most `δ * q * #C`. -/
theorem exists_fingerprints_containers_cover' {α : Type*} {H : Hypergraph α}
    (hV : V(H).Finite) {r : ℕ} (hH : ∀ e ∈ E(H), e.ncard = r) {q δ : ℝ}
    (hq₀ : 0 < q) (hqδ : q < δ) (hδ : δ < 1 / 2) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I ⊆ V(H), (∀ e ∈ E(H), ¬ e ⊆ I) → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧
        S.ncard ≤ 5000 * q * (1 + Real.log V(H).ncard) * (1 + Real.log r) * V(H).ncard / δ ∧
        ∃ G : Hypergraph α, V(G) = f S ∧ (∀ e ∈ E(G), e.Nonempty) ∧
          (∀ e ∈ E(H), e ⊆ f S → ∃ e' ∈ E(G), e' ⊆ e) ∧
          ∑ᶠ e ∈ E(G), q ^ e.ncard ≤ δ * q * (f S).ncard :=
  sorry

/-- **A hypergraph without a light cover is rarely independent** (Campos and Cheng). Let `H` be a
hypergraph with a finite vertex set `V`, all of whose edges have at most `r` vertices, and let
`0 < p < 1` and `0 < q < δ < 1 / 2`. If `10000 * q * (1 + log #V) ^ 2 * (1 + log r) ≤ p * δ ^ 2` and
every hypergraph on a subset of `V` with nonempty edges that covers `H` has `q`-weight at least
`2 * δ * q * #V`, then the `p`-random subset of `V` is independent in `H` with probability at most
`exp (-(δ * p * #V / 2))`. -/
theorem finsum_prob_indep_le_exp' {α : Type*} {H : Hypergraph α} (hV : V(H).Finite) {r : ℕ}
    (hH : ∀ e ∈ E(H), e.ncard ≤ r) {p q δ : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hqδ : q < δ) (hδ : δ < 1 / 2)
    (hq : 10000 * q * (1 + Real.log V(H).ncard) ^ 2 * (1 + Real.log r) ≤ p * δ ^ 2)
    (hcov : ∀ G : Hypergraph α, V(G) ⊆ V(H) → (∀ e ∈ E(G), e.Nonempty) →
      (∀ e ∈ E(H), ∃ e' ∈ E(G), e' ⊆ e) →
      2 * δ * q * V(H).ncard ≤ ∑ᶠ e ∈ E(G), q ^ e.ncard) :
    ∑ᶠ J ∈ {J : Set α | J ⊆ V(H) ∧ ∀ e ∈ E(H), ¬ e ⊆ J},
        p ^ J.ncard * (1 - p) ^ (V(H) \ J).ncard ≤
      Real.exp (-(δ * p * V(H).ncard / 2)) :=
  sorry

end Hypergraph
