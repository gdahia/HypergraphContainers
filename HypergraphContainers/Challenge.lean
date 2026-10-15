/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.CoverFromInterpolating
public import HypergraphContainers.Interpolating
public import HypergraphContainers.Packaged

/-!
# Hypergraph container lemmas

This file states three hypergraph container lemmas and one probabilistic corollary of them. The
interpolating lemma is Theorem E of Marcelo Campos and Wojciech Samotij, *Towards an optimal
hypergraph container lemma*
([Combinatorica 46, article 24 (2026)](https://link.springer.com/article/10.1007/s00493-026-00214-1)).
The cover container lemma is not the paper's Theorem A but a strengthening of it, derived here
from Theorem E, whose fingerprint bound depends on the uniformity through `(log r)(log |V|)` rather
than through `r²`; the packaged theorem is the paper's Theorem D in the form that this strengthening
implies.

Each container statement says that the independent sets of a hypergraph `H` on a finite vertex set
`V` can be described by a family `𝒮` of *fingerprints* together with maps `g : ℐ(H) → 𝒮` and
`f : 𝒮 → 2^V` such that `g I ⊆ I ⊆ f (g I)` for every independent set `I`, each fingerprint is
small, and each *container* `C = f S` is *almost independent*. They differ in the notion of almost
independence that they use; the first two additionally assume that `H` is `r`-uniform.

* `Combinatorics.Hypergraph.exists_containers_cover'` asserts that `H[C]` is covered by a
  hypergraph of small `q`-weight all of whose edges are nonempty.
* `Combinatorics.Hypergraph.exists_containers_packaged'` asserts instead that no subhypergraph of
  `H[C]` satisfies a balanced supersaturation condition; this is the form in which container
  theorems are usually applied, since it removes the need to recurse. Its parameter `τ` bounds the
  maximum degree of the subhypergraph, and is what allows the deduction to tolerate the singleton
  edges of the cover; see `HypergraphContainers.Packaged`.
* `Combinatorics.Hypergraph.exists_containers_interpolating'` (Theorem E) asserts that `H[C]` is
  covered by a hypergraph `G` on `C \ S`, all of whose edges have at least two vertices, whose
  independent sets are all reasonably likely to be contained in the random subset of `C \ S`
  conditioned on being independent. It interpolates between the paper's cover container lemma
  (Theorem A) and its hardcore container lemma (Theorem B).
* `Combinatorics.Hypergraph.prob_indep_le_exp'` is a corollary of the cover container lemma: a
  hypergraph all of whose covers by nonempty sets are heavy is exponentially unlikely to be
  independent in the `p`-random subset of its vertex set.

## Implementation notes

The statements below are phrased using only the `Mathlib.Combinatorics.Hypergraph.Basic` API, so
that they are self-contained: the auxiliary notions of the development are spelled out inline.
Explicitly, for a hypergraph `H`, a container `C` and a real `p`:

* a set `I` is *independent* iff `I ⊆ V(H)` and `¬ e ⊆ I` for every `e ∈ E(H)`;
* `H` is *`r`-uniform* iff `e.ncard = r` for every `e ∈ E(H)`;
* the edges of the induced subhypergraph `H[C]` are the sets `{e ∈ E(H) | e ⊆ C}`;
* `G` *covers* `H[C]` iff every `e ∈ E(H)` with `e ⊆ C` contains some edge of `G`;
* the *`p`-weight* of `G` is `w_p(G) = ∑ᶠ e ∈ E(G), p ^ e.ncard`;
* the *maximum `ℓ`-degree* of `Hₛ` is the supremum of the numbers `{e ∈ E(Hₛ) | L ⊆ e}.ncard` over
  the sets `L ⊆ V(Hₛ)` with `L.ncard = ℓ`;
* the `p`-random subset `W_p` of a finite set `W` retains each element of `W` independently with
  probability `p`, so `ℙ(W_p ∈ 𝒜) = ∑ᶠ J ∈ 𝒜, p ^ |J| * (1 - p) ^ |W \ J|`, and a conditional
  probability `ℙ(W_p ∈ 𝒜 | W_p ∈ ℬ)` is the quotient of the probabilities of `𝒜 ∩ ℬ` and of `ℬ`.

The proofs are the corresponding results of `HypergraphContainers.Cover`,
`HypergraphContainers.Packaged` and `HypergraphContainers.Interpolating`, where these notions
carry names.

The paper's own cover container lemma, Theorem A, with fingerprints of `8 r² p |V|` elements and
covers whose edges have at least two vertices, is
`Combinatorics.Hypergraph.exists_containers_cover_two_le'`, derived from Theorem E in
`HypergraphContainers.CoverFromInterpolating`. It is stated with the notions of
`HypergraphContainers.Defs` (`Hypergraph.IsIndep`, `Hypergraph.IsUniform`, `Hypergraph.Covers`,
`Hypergraph.induce` and `Hypergraph.weight`), which unfold to the conditions above.

## References

* [M. Campos and W. Samotij, *Towards an optimal hypergraph container lemma*, Combinatorica 46,
  article 24 (2026)](https://link.springer.com/article/10.1007/s00493-026-00214-1)
-/

@[expose] public section

open scoped Hypergraph

/-- **The cover hypergraph container lemma**, phrased using only the
`Mathlib.Combinatorics.Hypergraph.Basic` API.

Let `H` be an `r`-uniform hypergraph with a finite vertex set `V`. For all reals
`0 < q < δ < 1/2` there are a family `𝒮 ⊆ 2^V` of fingerprints and maps `g : ℐ(H) → 𝒮` and
`f : 𝒮 → 2^V` such that:

* `g I ⊆ I ⊆ f (g I)` for every independent set `I` of `H`;
* every `S ∈ 𝒮` has at most `5000 q (1 + log |V|)(1 + log r) |V| / δ` elements;
* for every `S ∈ 𝒮`, the container `C = f S` carries a hypergraph `G` of `q`-weight at most
  `δ q |C|`, all of whose edges are nonempty, such that every edge of `H` inside `C` contains an
  edge of `G`.

The fingerprint bound depends on the uniformity only through `log r`, at the price of allowing
singletons in the cover; the paper's Theorem A gives edges with at least two vertices and
fingerprints of size `8r²p|V|`. -/
theorem Combinatorics.Hypergraph.exists_containers_cover' {α : Type*} {H : Hypergraph α}
    (hV : V(H).Finite) {r : ℕ} (hH : ∀ e ∈ E(H), e.ncard = r) {q δ : ℝ}
    (hq₀ : 0 < q) (hqδ : q < δ) (hδ : δ < 1 / 2) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I ⊆ V(H), (∀ e ∈ E(H), ¬ e ⊆ I) → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧
        (S.ncard : ℝ) ≤
          5000 * q * (1 + Real.log V(H).ncard) * (1 + Real.log r) * V(H).ncard / δ ∧
        ∃ G : Hypergraph α, V(G) = f S ∧ (∀ e ∈ E(G), e.Nonempty) ∧
          (∀ e ∈ E(H), e ⊆ f S → ∃ e' ∈ E(G), e' ⊆ e) ∧
          ∑ᶠ e ∈ E(G), q ^ e.ncard ≤ δ * q * (f S).ncard := by
  obtain ⟨F, hrest⟩ := Hypergraph.exists_containers_cover hV hH hq₀ hqδ hδ
  refine ⟨F.fingerprints, F.fingerprint, F.container, ?_, ?_⟩
  · intro I hIV hIind
    exact ⟨F.fingerprint_mem I ⟨hIV, hIind⟩, F.sandwich ⟨hIV, hIind⟩⟩
  · intro S hS
    obtain ⟨hcard, G, hGV, hGne, hGcov, hGwt⟩ := hrest S hS
    exact ⟨F.fingerprint_subset_vertexSet S hS, F.container_subset_vertexSet S hS, hcard,
      G, hGV, hGne, fun e he hsub ↦ hGcov e ⟨he, hsub⟩, hGwt⟩

/-- **The traditional (packaged) hypergraph container theorem**, phrased using only the
`Mathlib.Combinatorics.Hypergraph.Basic` API.

Let `H` be an `r`-uniform hypergraph with a finite vertex set `V`, and let `0 < q` and `2 < τ`
with `qτ < 1`. There are a family `𝒮 ⊆ 2^V` of fingerprints and maps `g : ℐ(H) → 𝒮` and
`f : 𝒮 → 2^V` such that:

* `g I ⊆ I ⊆ f (g I)` for every independent set `I` of `H`;
* every `S ∈ 𝒮` has at most `5000 τ q (1 + log |V|)(1 + log r) |V|` elements;
* for every `S ∈ 𝒮`, writing `C = f S`, there is no subhypergraph `Hₛ ⊆ H[C]` with
  `Δ_1(Hₛ) < τ e(Hₛ)/|C|` and `Δ_ℓ(Hₛ) < q^(ℓ-1) e(Hₛ)/|C|` for all `ℓ ∈ {2, …, r}`.

The last item is the negation of the balanced supersaturation condition that would let one build a
small family of containers for the independent sets of `H[C]` by applying a basic container lemma
again: the containers are already as good as recursion could make them. This is what makes the
statement `packaged`, i.e. directly applicable without an explicit recursive procedure, in the
manner of [BalMorSam15, Theorem 2.2], [BalSam20, Theorem 1.6] and [SaxTho15, Corollary 3.6].

The condition on `Δ_1` is what lets the deduction tolerate covers with singleton edges. It is
vacuous for `τ ≤ r`, since the degrees of `Hₛ` sum to `r e(Hₛ)`; taking `τ = 2r` requires `Hₛ` to
have maximum degree less than twice its average degree and gives fingerprints of size
`O(r q (log |V|)(log r)|V|)`, against the `8r²p|V|` of the paper's Theorem D. -/
theorem Combinatorics.Hypergraph.exists_containers_packaged' {α : Type*} {H : Hypergraph α}
    (hV : V(H).Finite) {r : ℕ} (hH : ∀ e ∈ E(H), e.ncard = r) {q τ : ℝ}
    (hq₀ : 0 < q) (hτ : 2 < τ) (hqτ : q * τ < 1) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I ⊆ V(H), (∀ e ∈ E(H), ¬ e ⊆ I) → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧
        (S.ncard : ℝ) ≤
          5000 * τ * q * (1 + Real.log V(H).ncard) * (1 + Real.log r) * V(H).ncard ∧
        ¬ ∃ Hₛ : Hypergraph α, V(Hₛ) = f S ∧ E(Hₛ) ⊆ {e ∈ E(H) | e ⊆ f S} ∧
          (sSup ((fun L ↦ {e ∈ E(Hₛ) | L ⊆ e}.ncard) '' {L | L ⊆ V(Hₛ) ∧ L.ncard = 1}) : ℕ)
            < τ * E(Hₛ).ncard / (f S).ncard ∧
          ∀ ℓ, 2 ≤ ℓ → ℓ ≤ r →
            (sSup ((fun L ↦ {e ∈ E(Hₛ) | L ⊆ e}.ncard) '' {L | L ⊆ V(Hₛ) ∧ L.ncard = ℓ}) : ℕ)
              < q ^ (ℓ - 1) * E(Hₛ).ncard / (f S).ncard := by
  obtain ⟨F, hrest⟩ := Hypergraph.exists_containers_packaged hV hH hq₀ hτ hqτ
  refine ⟨F.fingerprints, F.fingerprint, F.container, ?_, ?_⟩
  · intro I hIV hIind
    exact ⟨F.fingerprint_mem I ⟨hIV, hIind⟩, F.sandwich ⟨hIV, hIind⟩⟩
  · intro S hS
    exact ⟨F.fingerprint_subset_vertexSet S hS, F.container_subset_vertexSet S hS,
      hrest S hS⟩

/-- **The interpolating hypergraph container lemma** (Theorem E).

Let `H` be a hypergraph with a finite vertex set `V`. For all reals `0 < p ≤ δ < 1` there are a
family `𝒮 ⊆ 2^V` of fingerprints and maps `g : ℐ(H) → 𝒮` and `f : 𝒮 → 2^V` such that:

* `g I ⊆ I ⊆ f (g I)` for every independent set `I` of `H`;
* every `S ∈ 𝒮` satisfies `δ|S| ≤ p|V|`, that is, has at most `p|V|/δ` elements;
* for every `S ∈ 𝒮`, writing `C = f S`, there is a hypergraph `G` with vertex set `C \ S`, all of
  whose edges have at least two vertices, that covers `H[C]` and satisfies
  `ℙ(L ⊆ (C \ S)_p | (C \ S)_p ∈ ℐ(G)) ≥ (1 - δ)^|L| p^|L|` for every `L ∈ ℐ(G)`.

Campos and Samotij state this last item as a property of the random subset `C_p` of the whole
container; since no edge of `G` meets `S`, the vertices of `S` cancel from the conditional
probability, so the two readings agree.

The theorem simultaneously strengthens `Combinatorics.Hypergraph.exists_containers_cover'`
(Theorem A) and the hardcore container lemma (Theorem B) of the paper: the single hypergraph `G`
witnesses both a cover of `H[C]` of small `p`-weight and a lower bound on the probability that the
random subset of the container is independent. -/
theorem Combinatorics.Hypergraph.exists_containers_interpolating' {α : Type*} {H : Hypergraph α}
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
                p ^ J.ncard * (1 - p) ^ (V(G) \ J).ncard := by
  obtain ⟨F, hrest⟩ := Hypergraph.exists_containers_interpolating hV hp₀ hpδ hδ
  refine ⟨F.fingerprints, F.fingerprint, F.container, ?_, ?_⟩
  · intro I hIV hIind
    exact ⟨F.fingerprint_mem I ⟨hIV, hIind⟩, F.sandwich ⟨hIV, hIind⟩⟩
  · intro S hS
    obtain ⟨hcard, G, hGV, hG2, hGcov, -, hGprob⟩ := hrest S hS
    refine ⟨F.fingerprint_subset_vertexSet S hS, F.container_subset_vertexSet S hS, hcard,
      G, hGV, hG2, fun e he hsub ↦ hGcov e ⟨he, hsub⟩, fun L hLV hLind ↦ ?_⟩
    have hnum : {J | J ⊆ V(G) ∧ (∀ e ∈ E(G), ¬ e ⊆ J) ∧ L ⊆ J} = {J | G.IsIndep J ∧ L ⊆ J} := by
      ext J
      simp [Hypergraph.IsIndep, and_assoc]
    have hden : {J : Set α | J ⊆ V(G) ∧ ∀ e ∈ E(G), ¬ e ⊆ J}
        = {J | G.IsIndep J ∧ (∅ : Set α) ⊆ J} := by
      ext J
      simp [Hypergraph.IsIndep]
    rw [hnum, hden, ← Hypergraph.indepProb_def, ← Hypergraph.indepProb_def]
    exact hGprob L ⟨hLV, hLind⟩

/-- **A hypergraph with no light cover is rarely independent**, phrased using only the
`Mathlib.Combinatorics.Hypergraph.Basic` API.

Let `H` be a hypergraph of rank at most `r` with a finite vertex set `V`, let `0 < q < δ < 1/2`
and `0 < p < 1`. If every hypergraph `G` on `V` with nonempty edges such that every edge of `H`
contains an edge of `G` satisfies `∑ᶠ e ∈ E(G), q ^ |e| ≥ 2δq|V|`, and if
`10000 q (1 + log |V|)² (1 + log r) ≤ pδ²`, then the probability that the `p`-random subset of `V`
is independent in `H` is at most `exp(-δp|V|/2)`.

Here `ℙ(V_p ∈ 𝒜) = ∑ᶠ J ∈ 𝒜, p ^ |J| * (1 - p) ^ |V ∖ J|`, and `J` is independent iff `J ⊆ V` and
no edge of `H` is contained in `J`, as in
`Combinatorics.Hypergraph.exists_containers_cover'`. -/
theorem Combinatorics.Hypergraph.prob_indep_le_exp' {α : Type*} {H : Hypergraph α}
    (hV : V(H).Finite) {r : ℕ} (hH : ∀ e ∈ E(H), e.ncard ≤ r) {p q δ : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hqδ : q < δ) (hδ : δ < 1 / 2)
    (hq : 10000 * q * (1 + Real.log V(H).ncard) ^ 2 * (1 + Real.log r) ≤ p * δ ^ 2)
    (hcov : ∀ G : Hypergraph α, V(G) ⊆ V(H) → (∀ e ∈ E(G), e.Nonempty) →
      (∀ e ∈ E(H), ∃ e' ∈ E(G), e' ⊆ e) →
      2 * δ * q * V(H).ncard ≤ ∑ᶠ e ∈ E(G), q ^ e.ncard) :
    (∑ᶠ J ∈ {J : Set α | J ⊆ V(H) ∧ ∀ e ∈ E(H), ¬ e ⊆ J},
        p ^ J.ncard * (1 - p) ^ (V(H) \ J).ncard)
      ≤ Real.exp (-(δ * p * V(H).ncard / 2)) := by
  have hset : {J : Set α | H.IsIndep J ∧ (∅ : Set α) ⊆ J}
      = {J : Set α | J ⊆ V(H) ∧ ∀ e ∈ E(H), ¬ e ⊆ J} := by
    ext J
    simp [Hypergraph.IsIndep]
  have hmain := Hypergraph.prob_indep_le_exp hV hH hp₀ hp₁ hq₀ hqδ hδ hq
    fun G hGV hGne hGcov ↦ by
      rw [Hypergraph.weight_def]
      exact hcov G hGV hGne hGcov
  rwa [Hypergraph.indepProb_def, hset] at hmain

/-- **The cover hypergraph container lemma** (Theorem A of Campos and Samotij).

Let `H` be an `s`-uniform hypergraph with a finite vertex set `V` and let `0 < p ≤ 1 / (8 s²)`.
There are a family `𝒮 ⊆ 2^V` of fingerprints and maps `g : ℐ(H) → 𝒮` and `f : 𝒮 → 2^V` such
that:

* `g I ∈ 𝒮` and `g I ⊆ I ⊆ f (g I)` for every independent set `I` of `H`;
* every `S ∈ 𝒮` has at most `8 s² p |V|` elements;
* for every `S ∈ 𝒮`, the container `C = f S` is a subset of `V` and carries a hypergraph `G` on
  `C`, all of whose edges have at least two vertices, that covers `H[C]` and has `p`-weight at
  most `p |C|`.

It is derived from Theorem E as in Section 5 of the paper, and is stated with the notions of
`HypergraphContainers.Defs`. -/
theorem Combinatorics.Hypergraph.exists_containers_cover_two_le' {α : Type*} {H : Hypergraph α}
    (hV : V(H).Finite) {s : ℕ} (hH : H.IsUniform s) {p : ℝ} (hp₀ : 0 < p)
    (hp : p ≤ 1 / (8 * s ^ 2)) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I, H.IsIndep I → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S.ncard ≤ 8 * s ^ 2 * p * V(H).ncard ∧ f S ⊆ V(H) ∧
        ∃ G : Hypergraph α, V(G) = f S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧
          G.Covers (H.induce (f S)) ∧ G.weight p ≤ p * (f S).ncard := by
  obtain ⟨F, hF⟩ := Hypergraph.exists_containers_cover_two_le hV hH hp₀ hp
  refine ⟨F.fingerprints, F.fingerprint, F.container,
    fun I hI ↦ ⟨F.fingerprint_mem I hI, F.sandwich hI⟩, fun S hS ↦ ?_⟩
  obtain ⟨hcard, hG⟩ := hF S hS
  exact ⟨hcard, F.container_subset_vertexSet S hS, hG⟩
