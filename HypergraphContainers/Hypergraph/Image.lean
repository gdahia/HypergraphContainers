/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ProofOfTheKahnKalaiConjecture.Hypergraph.Weight

/-!
# Images of hypergraphs under injective maps

An injective map `φ : β → α` sends a hypergraph `G` on `β` to the hypergraph `G.image φ` on `α`, and
preserves independent sets, covers, induced subhypergraphs, weights and sizes. Conversely, a
hypergraph `H` on `α` is the image of the hypergraph `H.comap (↑)` on the subtype `V(H)`, whose
edges are the sets `e` with `↑'' e ∈ E(H)`. Since `V(H)` is countable when it is finite, this
reduces statements about hypergraphs with finitely many vertices to countable types.

## Main definitions

* `Hypergraph.comap φ H`: the hypergraph on `β` whose edges are the sets `e` with `φ '' e ∈ E(H)`.

## Main statements

* `Hypergraph.image_comap_val`: `H` is the image of `H.comap (↑)` under the inclusion of `V(H)`.
* `Hypergraph.isIndep_image_iff`: an injective map preserves independent sets.
* `Hypergraph.weight_image`: an injective map preserves the weight.
* `Hypergraph.finsum_mem_isIndep_image`: sums over the independent sets of an image.
-/

@[expose] public section

open Set

namespace Hypergraph

variable {α β : Type*} {φ : β → α} {G H : Hypergraph β} {C J L : Set β}

variable (φ) in
/-- The hypergraph on `β` with vertex set `φ ⁻¹' V(H)` whose edges are the sets `e` with
`φ '' e ∈ E(H)`. -/
@[simps]
def comap (H : Hypergraph α) : Hypergraph β where
  vertexSet := φ ⁻¹' V(H)
  edgeSet := {e | φ '' e ∈ E(H)}
  subset_vertexSet_of_mem_edgeSet' _ he := image_subset_iff.1 (subset_vertexSet_of_mem_edgeSet he)

/-- A hypergraph `H` is the image of `H.comap (↑)` under the inclusion of `V(H)`. -/
lemma image_comap_val (H : Hypergraph α) : (H.comap ((↑) : V(H) → α)).image (↑) = H := by
  ext e
  · simp
  · constructor
    · rintro ⟨e', he', rfl⟩
      exact he'
    · intro he
      have hee : ((↑) : V(H) → α) '' ((↑) ⁻¹' e) = e := by
        rw [Subtype.image_preimage_coe, inter_eq_right.2 (subset_vertexSet_of_mem_edgeSet he)]
      exact ⟨(↑) ⁻¹' e, by rwa [comap_edgeSet, mem_ofPred_eq, hee], hee⟩

/-- The hypergraph `H.comap (↑)` on the subtype `V(H)` has as many vertices as `H`. -/
lemma ncard_vertexSet_comap_val (H : Hypergraph α) :
    V(H.comap ((↑) : V(H) → α)).ncard = V(H).ncard := by
  rw [← ncard_image_of_injective _ Subtype.val_injective, ← Hypergraph.image_vertexSet,
    image_comap_val]

/-- An injective map preserves independent sets. -/
lemma isIndep_image_iff (hφ : φ.Injective) : (G.image φ).IsIndep (φ '' J) ↔ G.IsIndep J := by
  simp only [IsIndep, Hypergraph.image_vertexSet, Hypergraph.image_edgeSet, forall_mem_image,
    image_subset_image_iff hφ]

/-- The independent sets of the image of `G` under an injective map are the images of the
independent sets of `G`. -/
lemma indepSets_image (hφ : φ.Injective) : (G.image φ).indepSets = image φ '' G.indepSets := by
  ext I
  refine ⟨fun hI ↦ ⟨φ ⁻¹' I, ?_, ?_⟩, ?_⟩
  · rw [mem_indepSets, ← isIndep_image_iff hφ,
      image_preimage_eq_of_subset (hI.1.trans (image_subset_range φ V(G)))]
    exact hI
  · exact image_preimage_eq_of_subset (hI.1.trans (image_subset_range φ V(G)))
  · rintro ⟨J, hJ, rfl⟩
    exact (isIndep_image_iff hφ).2 hJ

/-- A map preserves covers. -/
lemma Covers.image (h : G.Covers H) (φ : β → α) : (G.image φ).Covers (H.image φ) := by
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨f, hf, hfe⟩ := h e he
  exact ⟨φ '' f, ⟨f, hf, rfl⟩, image_mono hfe⟩

/-- An injective map sends induced subhypergraphs to induced subhypergraphs. -/
lemma image_induce (hφ : φ.Injective) (H : Hypergraph β) (C : Set β) :
    (H.induce C).image φ = (H.image φ).induce (φ '' C) := by
  ext e
  · simp
  · simp only [Hypergraph.image_edgeSet, induce_edgeSet, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨e', ⟨he', he'C⟩, rfl⟩
      exact ⟨⟨e', he', rfl⟩, image_mono he'C⟩
    · rintro ⟨⟨e', he', rfl⟩, he'C⟩
      exact ⟨e', ⟨he', (image_subset_image_iff hφ).1 he'C⟩, rfl⟩

/-- An injective map preserves the weight. -/
lemma weight_image (hφ : φ.Injective) (G : Hypergraph β) (q : ℝ) :
    (G.image φ).weight q = G.weight q := by
  rw [weight, weight, Hypergraph.image_edgeSet, finsum_mem_image hφ.image_injective.injOn]
  simp [ncard_image_of_injective _ hφ]

/-- A sum over the independent sets `J ⊇ φ '' L` of the image of `G` under an injective map, of a
function of `#J` and `#(V(G.image φ) \ J)`, is the corresponding sum over the independent sets
`J ⊇ L` of `G`. -/
lemma finsum_mem_isIndep_image {M : Type*} [AddCommMonoid M] (hφ : φ.Injective) (L : Set β)
    (F : ℕ → ℕ → M) :
    ∑ᶠ J ∈ {J | (G.image φ).IsIndep J ∧ φ '' L ⊆ J}, F J.ncard (V(G.image φ) \ J).ncard =
      ∑ᶠ J ∈ {J | G.IsIndep J ∧ L ⊆ J}, F J.ncard (V(G) \ J).ncard := by
  have h : {J | (G.image φ).IsIndep J ∧ φ '' L ⊆ J} = image φ '' {J | G.IsIndep J ∧ L ⊆ J} := by
    ext I
    refine ⟨fun ⟨hI, hLI⟩ ↦ ?_, ?_⟩
    · rw [← mem_indepSets, indepSets_image hφ] at hI
      obtain ⟨J, hJ, rfl⟩ := hI
      exact ⟨J, ⟨hJ, (image_subset_image_iff hφ).1 hLI⟩, rfl⟩
    · rintro ⟨J, ⟨hJ, hLJ⟩, rfl⟩
      exact ⟨(isIndep_image_iff hφ).2 hJ, image_mono hLJ⟩
  rw [h, finsum_mem_image hφ.image_injective.injOn]
  simp [← image_sdiff hφ, ncard_image_of_injective _ hφ]

end Hypergraph
