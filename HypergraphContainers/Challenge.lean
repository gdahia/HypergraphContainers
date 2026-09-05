/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
import HypergraphContainers.Interpolating
import HypergraphContainers.Packaged

/-!
# Hypergraph container lemmas

This file states three hypergraph container lemmas of Marcelo Campos and Wojciech Samotij,
*Towards an optimal hypergraph container lemma*
([Combinatorica 46, article 24 (2026)](https://link.springer.com/article/10.1007/s00493-026-00214-1)):
their *cover* container lemma, the traditional, `packaged` container theorem that they derive from
it, and the lemma interpolating between the cover and hardcore container lemmas.

Each statement says that the independent sets of a hypergraph `H` on a finite vertex set `V` can be
described by a family `𝒮` of *fingerprints* together with maps `g : ℐ(H) → 𝒮` and `f : 𝒮 → 2^V`
such that `g I ⊆ I ⊆ f (g I)` for every independent set `I`, each fingerprint is small, and each
*container* `C = f S` is *almost independent*. They differ in the notion of almost independence
that they use; the first two additionally assume that `H` is `r`-uniform.

* `Combinatorics.Hypergraph.exists_containers_cover'` (Theorem A) asserts that `H[C]` is covered by
  a hypergraph of small `p`-weight all of whose edges have at least two vertices.
* `Combinatorics.Hypergraph.exists_containers_packaged'` (Theorem D) asserts instead that no
  subhypergraph of `H[C]` satisfies a balanced supersaturation condition; this is the form in
  which container theorems are usually applied, since it removes the need to recurse.
* `Combinatorics.Hypergraph.exists_containers_interpolating'` (Theorem E) asserts that `H[C]` is
  covered by a hypergraph `G` on `C \ S`, all of whose edges have at least two vertices, whose
  independent sets are all reasonably likely to be contained in the random subset of `C \ S`
  conditioned on being independent. It interpolates between Theorem A and the hardcore container
  lemma (Theorem B).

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

## References

* [M. Campos and W. Samotij, *Towards an optimal hypergraph container lemma*, Combinatorica 46,
  article 24 (2026)](https://link.springer.com/article/10.1007/s00493-026-00214-1)
-/

open scoped Hypergraph

/-- **The cover hypergraph container lemma** (Theorem A).

Let `H` be an `r`-uniform hypergraph with a finite vertex set `V`. For every `p ∈ (0, 1/(8r²)]`
there are a family `𝒮 ⊆ 2^V` of fingerprints and maps `g : ℐ(H) → 𝒮` and `f : 𝒮 → 2^V` such that:

* `g I ⊆ I ⊆ f (g I)` for every independent set `I` of `H`;
* every `S ∈ 𝒮` has at most `8r²p|V|` elements;
* for every `S ∈ 𝒮`, the container `C = f S` carries a hypergraph `G` with `w_p(G) ≤ p|C|` that
  covers `H[C]` and all of whose edges have at least two vertices.

The condition that the edges of `G` have at least two vertices is what makes the last item
non-trivial: every hypergraph on `C` is covered by the hypergraph of singletons, whose `p`-weight
is exactly `p|C|`. -/
theorem Combinatorics.Hypergraph.exists_containers_cover' {α : Type*} {H : Hypergraph α}
    (hV : V(H).Finite) {r : ℕ} (hH : ∀ e ∈ E(H), e.ncard = r) {p : ℝ}
    (hp₀ : 0 < p) (hp : p ≤ 1 / (8 * r ^ 2)) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I ⊆ V(H), (∀ e ∈ E(H), ¬ e ⊆ I) → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧
        (S.ncard : ℝ) ≤ 8 * r ^ 2 * p * V(H).ncard ∧
        ∃ G : Hypergraph α, V(G) = f S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧
          (∀ e ∈ E(H), e ⊆ f S → ∃ e' ∈ E(G), e' ⊆ e) ∧
          ∑ᶠ e ∈ E(G), p ^ e.ncard ≤ p * (f S).ncard := by
  obtain ⟨F, hrest⟩ := Hypergraph.exists_containers_cover hV hH hp₀ hp
  refine ⟨F.fingerprints, F.fingerprint, F.container, ?_, ?_⟩
  · intro I hIV hIind
    exact ⟨F.fingerprint_mem I ⟨hIV, hIind⟩, F.sandwich ⟨hIV, hIind⟩⟩
  · intro S hS
    obtain ⟨hcard, G, hGV, hG2, hGcov, hGwt⟩ := hrest S hS
    refine ⟨F.fingerprint_subset_vertexSet S hS, F.container_subset_vertexSet S hS,
      hcard, G, hGV, hG2, ?_, hGwt⟩
    intro e he hsub
    exact hGcov e ⟨he, hsub⟩

/-- **The traditional (packaged) hypergraph container theorem** (Theorem D).

Let `H` be an `r`-uniform hypergraph with `r ≥ 2` and a finite vertex set `V`. For every
`p ∈ (0, 1/(8r²)]`
there are a family `𝒮 ⊆ 2^V` of fingerprints and maps `g : ℐ(H) → 𝒮` and `f : 𝒮 → 2^V` such that:

* `g I ⊆ I ⊆ f (g I)` for every independent set `I` of `H`;
* every `S ∈ 𝒮` has at most `8r²p|V|` elements;
* for every `S ∈ 𝒮`, writing `C = f S`, there is no subhypergraph `Hₛ ⊆ H[C]` with
  `Δ_ℓ(Hₛ) < p^(ℓ-1) e(Hₛ)/|C|` for all `ℓ ∈ {2, …, r}`.

The last item is the negation of the balanced supersaturation condition that would let one build a
small family of containers for the independent sets of `H[C]` by applying a basic container lemma
again: the containers are already as good as recursion could make them. This is what makes the
statement `packaged`, i.e. directly applicable without an explicit recursive procedure, in the
manner of [BalMorSam15, Theorem 2.2], [BalSam20, Theorem 1.6] and [SaxTho15, Corollary 3.6].

Campos and Samotij derive this from `Combinatorics.Hypergraph.exists_containers_cover'`: a
hypergraph `G` of `p`-weight at most `p|C|` covering `H[C]` precludes the existence of such an
`Hₛ`, since covering gives `e(Hₛ) ≤ ∑_{E ∈ G} deg_{Hₛ} E < w_p(G) · e(Hₛ)/(p|C|) ≤ e(Hₛ)`.

The hypothesis `2 ≤ r`, left implicit in the paper, is necessary: when `r ≤ 1` the range
`ℓ ∈ {2, …, r}` is empty, so the balanced supersaturation condition holds vacuously and the
subhypergraph of `H[C]` with no edges witnesses the existential that the last item negates. -/
theorem Combinatorics.Hypergraph.exists_containers_packaged' {α : Type*} {H : Hypergraph α}
    (hV : V(H).Finite) {r : ℕ} (hr : 2 ≤ r) (hH : ∀ e ∈ E(H), e.ncard = r) {p : ℝ}
    (hp₀ : 0 < p) (hp : p ≤ 1 / (8 * r ^ 2)) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I ⊆ V(H), (∀ e ∈ E(H), ¬ e ⊆ I) → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧
        (S.ncard : ℝ) ≤ 8 * r ^ 2 * p * V(H).ncard ∧
        ¬ ∃ Hₛ : Hypergraph α, V(Hₛ) = f S ∧ E(Hₛ) ⊆ {e ∈ E(H) | e ⊆ f S} ∧
          ∀ ℓ, 2 ≤ ℓ → ℓ ≤ r →
            (sSup ((fun L ↦ {e ∈ E(Hₛ) | L ⊆ e}.ncard) '' {L | L ⊆ V(Hₛ) ∧ L.ncard = ℓ}) : ℕ)
              < p ^ (ℓ - 1) * E(Hₛ).ncard / (f S).ncard := by
  obtain ⟨F, hrest⟩ := Hypergraph.exists_containers_packaged hV hr hH hp₀ hp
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
