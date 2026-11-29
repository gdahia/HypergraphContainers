/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Container.Basic
public import Mathlib.Probability.Distributions.SetBernoulli
import HypergraphContainers.Hypergraph.Degree
import HypergraphContainers.Interpolating
import HypergraphContainers.Interpolating.Algorithm
import HypergraphContainers.Probability.Distributions.SetBernoulli
import HypergraphContainers.Probability.Distributions.SetBernoulli.Harris
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The cover container lemma from the interpolating one

This file derives Theorem A of Campos and Samotij, *Towards an optimal hypergraph container
lemma*, Combinatorica 46, article 24 (2026), from their Theorem E, following Section 5 of the
paper. Let `H` be an `r`-uniform hypergraph with a finite vertex set and let
`0 < p ≤ 1 / (8 * r ^ 2)`. The independent sets of `H` have fingerprints `S` with
`#S ≤ 8 * r ^ 2 * p * #V(H)` whose containers `C` carry a hypergraph `G` on `C`, all of whose edges
have at least two vertices, that covers `H[C]` and has `p`-weight at most `p * #C`.

Theorem E is applied with `δ = 1 / (4 * r)` and `q = 2 * r * p`. Its cover `G` of `H[C]` may be
replaced by `G.minimal`, and only the edges with at most `r` vertices are needed to cover `H[C]`.
If these had `p`-weight more than `p * #V(G)`, some nonempty independent set `L` and some `s ≤ r`
would satisfy `1 ≤ r * (G.slice s).degree L * p ^ (s - #L)`. For a largest such `L`, the number
`X` of edges `f ⊇ L` of `G.slice s` with `f \ L` inside the `q`-random subset `W_q` of `V(G)`,
conditioned on `W_q ∈ ℐ(G)`, would satisfy `ℙ(X = 0) ≥ 3 / 4`, `𝔼[X] ≥ 3 * μ / 4` and
`𝔼[X ^ 2] < μ + 7 * μ ^ 2 / 4` for `μ = (G.slice s).degree L * q ^ (s - #L) ≥ 2`. This contradicts
the Cauchy–Schwarz inequality `𝔼[X] ^ 2 ≤ ℙ(X > 0) * 𝔼[X ^ 2]`.

The argument is carried out for hypergraphs on a countable type, where the probabilities are those
of `setBer(V(G), q)`. For an arbitrary type, Theorem A follows from the countable case applied to
the hypergraph `H.comap (↑)` on the subtype `V(H)`.

## Main statements

* `Hypergraph.weight_restrict_le_of_hardcore`: the weight bound for a hypergraph that satisfies the
  conclusion of Theorem E.
* `Hypergraph.exists_containers_cover_two_le`: Theorem A.
* `Hypergraph.exists_fingerprints_containers_cover_two_le`: Theorem A, stated with Mathlib's
  `Hypergraph` API and independent sets alone.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace Hypergraph

variable {α : Type*} {G : Hypergraph α} {u e K L T : Set α} {𝓑 : Set (Set α)} {r s : ℕ} {p : ℝ}

/-! ### Random sets -/

/-- **Harris' inequality** for a lower set `𝓑` and the up-set of the sets that contain `K ⊆ u`:
`ℙ(K ⊆ V_q ∈ 𝓑) ≤ q ^ #K * ℙ(V_q ∈ 𝓑)`. -/
private lemma setBernoulli_real_sep_subset_le_pow_mul [Countable α] (hu : u.Finite) (hK : K ⊆ u)
    (h𝓑 : IsLowerSet 𝓑) (q : unitInterval) :
    setBer(u, q).real {J ∈ 𝓑 | K ⊆ J} ≤ q ^ K.ncard * setBer(u, q).real 𝓑 := by
  have hK' : setBer(u, q).real {J | K ⊆ J} = q ^ K.ncard := by
    simpa using setBernoulli_real_sep_subset_eq_pow_mul hu hK q univ
  have h := setBernoulli_real_inter_le_mul hu (𝓐 := {J | K ⊆ J}) (fun _ _ h hK ↦ hK.trans h) h𝓑 q
  rwa [inter_comm, hK'] at h

/-- **The Cauchy–Schwarz inequality** `𝔼[X] ^ 2 ≤ ℙ(X > 0) * 𝔼[X ^ 2]` for the number `X` of the
sets `k i`, `i ∈ 𝓚`, contained in the random set `V_q`, on the event `V_q ∈ 𝓘`. -/
private lemma sq_sum_setBernoulli_real_le [Countable α] {ι : Type*} (hu : u.Finite)
    (q : unitInterval) (𝓘 : Set (Set α)) (𝓚 : Finset ι) (k : ι → Set α) :
    (∑ i ∈ 𝓚, setBer(u, q).real {J ∈ 𝓘 | k i ⊆ J}) ^ 2 ≤
      setBer(u, q).real {J ∈ 𝓘 | ∃ i ∈ 𝓚, k i ⊆ J} *
        ∑ i ∈ 𝓚, ∑ j ∈ 𝓚, setBer(u, q).real {J ∈ 𝓘 | k i ∪ k j ⊆ J} := by
  classical
  obtain ⟨w, hw, hsum⟩ : ∃ w : Set α → ℝ, (∀ J, 0 ≤ w J) ∧ ∀ 𝓐 : Set (Set α),
      setBer(u, q).real 𝓐 = ∑ J ∈ hu.finite_subsets.toFinset, if J ∈ 𝓐 then w J else 0 := by
    refine ⟨fun J ↦ setBer(u, q).real {J}, fun _ ↦ measureReal_nonneg, fun 𝓐 ↦ ?_⟩
    rw [← Finset.sum_filter, sum_measureReal_singleton]
    exact setBernoulli_real_congr fun J hJ ↦ by simp [hJ]
  simp only [hsum, mem_ofPred_eq, union_subset_iff,
    Finset.sum_comm (s := 𝓚) (t := hu.finite_subsets.toFinset)]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun J _ ↦ by split_ifs <;> simp [hw])
    (fun J _ ↦ ?_) fun J _ ↦ ?_
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by split_ifs <;> simp [hw]
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have := hw J
  split_ifs <;> grind

/-! ### Numerical bounds -/

private lemma three_div_four_le_pow {k : ℕ} (hk : k < r) : 3 / 4 ≤ (1 - 1 / (4 * r : ℝ)) ^ k := by
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_of_lt hk
  have hkr : (k : ℝ) ≤ r := by exact_mod_cast hk.le
  have h : 1 / (4 * r : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  grw [sub_eq_add_neg, ← one_add_mul_le_pow (by linarith) k, mul_neg, mul_one_div,
    ← sub_eq_add_neg, le_sub_comm, div_le_iff₀ (by positivity)]
  linarith

private lemma one_add_pow_lt {k : ℕ} (hk : k < r) : (1 + 1 / (2 * r : ℝ)) ^ k < 7 / 4 := by
  have hr : (0 : ℝ) < r := by exact_mod_cast Nat.zero_lt_of_lt hk
  have hkr : (k : ℝ) ≤ r := by exact_mod_cast hk.le
  have hexp : Real.exp (1 / 2) < 7 / 4 := by
    have h : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
  refine lt_of_le_of_lt ?_ hexp
  grw [add_comm, Real.add_one_le_exp, ← Real.exp_nat_mul, Real.exp_le_exp, mul_one_div,
    div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-! ### Double counting -/

/-- A hypergraph with a finite vertex set and no empty edge has at most
`∑ᶠ v ∈ V(H), H.degree {v}` edges. -/
private lemma ncard_edgeSet_le_finsum_degree {H : Hypergraph α} (hV : V(H).Finite)
    (hH : ∅ ∉ E(H)) : E(H).ncard ≤ ∑ᶠ v ∈ V(H), H.degree {v} := by
  classical
  have hE := finite_edgeSet hV
  rw [ncard_eq_toFinset_card _ hE, finsum_mem_eq_finite_toFinset_sum _ hV]
  refine (Finset.card_le_card fun e he ↦ ?_).trans (Finset.card_biUnion_le.trans_eq
    (Finset.sum_congr rfl fun v _ ↦ (ncard_eq_toFinset_card _ (hE.sep fun e ↦ {v} ⊆ e)).symm))
  have he := hE.mem_toFinset.1 he
  obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.2 fun h ↦ hH (h ▸ he)
  exact Finset.mem_biUnion.2 ⟨v, hV.mem_toFinset.2 (subset_vertexSet_of_mem_edgeSet he hv),
    (Finite.mem_toFinset _).2 ⟨he, singleton_subset_iff.2 hv⟩⟩

/-- If every vertex `v` satisfies `r * (G.slice s).degree {v} * p ^ (s - 1) < 1`, then the
hypergraph `G.slice s` of the edges of `G` with `s ≥ 1` vertices has `p`-weight at most
`p / r * #V(G)`. -/
private lemma weight_slice_le_of_forall_lt (hV : V(G).Finite) (hs : 1 ≤ s) (hr : 0 < r)
    (hp : 0 ≤ p) (h : ∀ v ∈ V(G), r * (G.slice s).degree {v} * p ^ (s - 1) < 1) :
    (G.slice s).weight p ≤ p / r * V(G).ncard := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hE : E(G.slice s).Finite := finite_edgeSet hV
  have hcard := ncard_edgeSet_le_finsum_degree (H := G.slice s) hV fun h ↦ by
    grind [(mem_edgeSet_slice.1 h).2, ncard_empty]
  rw [finsum_mem_eq_finite_toFinset_sum (s := V(G.slice s)) _ hV] at hcard
  rw [weight, finsum_mem_congr rfl fun e he ↦ by rw [(mem_edgeSet_slice.1 he).2],
    finsum_mem_eq_finite_toFinset_sum _ hE, Finset.sum_const, ← ncard_eq_toFinset_card _ hE,
    nsmul_eq_mul, ncard_eq_toFinset_card _ hV, mul_comm (p / r)]
  grw [hcard]
  push_cast
  rw [Finset.sum_mul, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun v hv ↦ ?_
  have h₁ := h v (hV.mem_toFinset.1 hv)
  rw [← pow_sub_one_mul (by grind : s ≠ 0), le_div_iff₀ hr']
  nlinarith

/-- If every vertex `v` and every `s ∈ [2, r]` satisfy
`r * (G.slice s).degree {v} * p ^ (s - 1) < 1`, then the edges of `G` with at most `r` vertices
have `p`-weight at most `p * #V(G)`. -/
private lemma weight_restrict_le_of_forall_lt (hV : V(G).Finite) (hG : ∀ e ∈ E(G), 2 ≤ e.ncard)
    (hr : 0 < r) (hp : 0 ≤ p)
    (h : ∀ v ∈ V(G), ∀ s ∈ Finset.Icc 2 r, r * (G.slice s).degree {v} * p ^ (s - 1) < 1) :
    (G.restrict {e | e.ncard ≤ r}).weight p ≤ p * V(G).ncard := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [← sum_weight_slice (G := G.restrict {e | e.ncard ≤ r})
    ((finite_edgeSet hV).subset inter_subset_left)
    (t := Finset.Icc 2 r) (fun e he ↦ Finset.mem_Icc.2 ⟨hG e he.1, he.2⟩) p]
  have hslice : ∀ s ∈ Finset.Icc 2 r,
      ((G.restrict {e | e.ncard ≤ r}).slice s).weight p ≤ p / r * V(G).ncard := by
    intro s hs
    have hE : E((G.restrict {e | e.ncard ≤ r}).slice s) = E(G.slice s) := by
      ext e
      simp only [mem_edgeSet_slice, restrict_edgeSet, mem_inter_iff, mem_ofPred_eq]
      grind
    rw [weight, hE]
    exact weight_slice_le_of_forall_lt hV (by grind) hr hp
      fun v hv ↦ h v hv s hs
  grw [Finset.sum_le_sum hslice, Finset.sum_const, nsmul_eq_mul,
    (by norm_cast; grind [Nat.card_Icc] : ((Finset.Icc 2 r).card : ℝ) ≤ r)]
  field_simp
  rfl

/-! ### The second moment -/

/-- A proper subset of an edge of a hypergraph whose edges form an antichain is independent. -/
private lemma isIndep_of_ssubset (hanti : IsAntichain (· ⊆ ·) E(G)) (he : e ∈ E(G))
    (hKe : K ⊂ e) : G.IsIndep K :=
  ⟨hKe.subset.trans (subset_vertexSet_of_mem_edgeSet he),
    fun _ hf hfK ↦ hanti hf he (hfK.trans_ssubset hKe).ne (hfK.trans hKe.subset)⟩

/-- An edge of `G.slice s` with finitely many vertices lies in no other edge of `G.slice s`. -/
private lemma degree_slice_le_one (hV : V(G).Finite) (he : e ∈ E(G.slice s)) :
    (G.slice s).degree e ≤ 1 := by
  refine (ncard_le_ncard (t := {e}) ?_).trans (ncard_singleton e).le
  rintro f ⟨hf, hef⟩
  exact (eq_of_subset_of_ncard_le hef (by rw [(mem_edgeSet_slice.1 hf).2,
    (mem_edgeSet_slice.1 he).2]) (hV.subset (subset_vertexSet_of_mem_edgeSet hf.1))).symm

/-- Let `L` be a largest independent set of `G` with `1 ≤ r * (G.slice s).degree L * p ^ (s - #L)`,
let `e ∈ E(G.slice s)` contain `L` and let `T ⊂ e \ L`. Then
`(G.slice s).degree (L ∪ T) * p ^ (s - #L - #T) ≤ (G.slice s).degree L * p ^ (s - #L)`. -/
private lemma degree_union_mul_pow_le_of_ssubset (hV : V(G).Finite)
    (hanti : IsAntichain (· ⊆ ·) E(G)) (hp₀ : 0 < p)
    (hheavy : 1 ≤ r * (G.slice s).degree L * p ^ (s - L.ncard))
    (hmax : ∀ L', G.IsIndep L' → L.ncard < L'.ncard →
      r * (G.slice s).degree L' * p ^ (s - L'.ncard) < 1)
    (he : e ∈ E(G.slice s)) (hLe : L ⊆ e) (hT : T ⊂ e \ L) :
    (G.slice s).degree (L ∪ T) * p ^ (s - L.ncard - T.ncard) ≤
      (G.slice s).degree L * p ^ (s - L.ncard) := by
  obtain rfl | hT₀ := T.eq_empty_or_nonempty
  · simp
  obtain hc | ⟨f, hf, hLTf⟩ := ({f ∈ E(G.slice s) | L ∪ T ⊆ f}).eq_empty_or_nonempty
  · rw [degree, hc, ncard_empty, Nat.cast_zero, zero_mul]
    positivity
  have he' : e.Finite := hV.subset (subset_vertexSet_of_mem_edgeSet he.1)
  have hTfin : T.Finite := he'.subset (hT.subset.trans sdiff_subset)
  have hLT : (L ∪ T).ncard = L.ncard + T.ncard :=
    ncard_union_eq (disjoint_sdiff_right.mono_right hT.subset) (he'.subset hLe) hTfin
  have hTm : T.ncard < s - L.ncard := by
    rw [← (mem_edgeSet_slice.1 he).2, ← ncard_sdiff hLe (he'.subset hLe)]
    exact ncard_lt_ncard hT he'.sdiff
  have hlt := hmax (L ∪ T) (isIndep_of_ssubset hanti hf.1 (hLTf.ssubset_of_ne fun h ↦ by
    grind [congr_arg ncard h, (mem_edgeSet_slice.1 hf).2]))
    (by grind [(ncard_pos hTfin).2 hT₀])
  rw [hLT, (by grind : s - (L.ncard + T.ncard) = s - L.ncard - T.ncard)] at hlt
  nlinarith

/-- Let `L` be a largest independent set of `G` with `1 ≤ r * (G.slice s).degree L * p ^ (s - #L)`,
let `e ∈ E(G.slice s)` contain `L` and let `T ⊆ e \ L`. With `q = 2 * r * p`, the product
`(G.slice s).degree (L ∪ T) * q ^ (s - #L - #T)` is at most
`(G.slice s).degree L * q ^ (s - #L) * (1 / (2 * r)) ^ #T`, plus `1` when `T = e \ L`. -/
private lemma degree_union_mul_pow_le (hV : V(G).Finite) (hanti : IsAntichain (· ⊆ ·) E(G))
    (hr : 0 < r) (hp₀ : 0 < p) (hheavy : 1 ≤ r * (G.slice s).degree L * p ^ (s - L.ncard))
    (hmax : ∀ L', G.IsIndep L' → L.ncard < L'.ncard →
      r * (G.slice s).degree L' * p ^ (s - L'.ncard) < 1)
    (he : e ∈ E(G.slice s)) (hLe : L ⊆ e) (hT : T ⊆ e \ L) :
    (G.slice s).degree (L ∪ T) * (2 * r * p) ^ (s - L.ncard - T.ncard) ≤
      (G.slice s).degree L * (2 * r * p) ^ (s - L.ncard) * (1 / (2 * r)) ^ T.ncard +
        if T = e \ L then 1 else 0 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have he' : e.Finite := hV.subset (subset_vertexSet_of_mem_edgeSet he.1)
  have heL : (e \ L).ncard = s - L.ncard := by
    rw [ncard_sdiff hLe (he'.subset hLe), (mem_edgeSet_slice.1 he).2]
  by_cases hTe : T = e \ L
  · subst hTe
    rw [ite_eq_left rfl, heL, Nat.sub_self, pow_zero, mul_one, union_sdiff_cancel hLe]
    grw [(by exact_mod_cast degree_slice_le_one hV he : ((G.slice s).degree e : ℝ) ≤ 1)]
    exact le_add_of_nonneg_left (by positivity)
  rw [ite_eq_right hTe, add_zero]
  have hkey := degree_union_mul_pow_le_of_ssubset hV hanti hp₀ hheavy hmax he hLe
    (hT.ssubset_of_ne hTe)
  obtain ⟨a, ha⟩ : ∃ a, s - L.ncard = a + T.ncard :=
    ⟨s - L.ncard - T.ncard, by grind [ncard_le_ncard hT he'.sdiff]⟩
  rw [ha, Nat.add_sub_cancel] at hkey ⊢
  calc (G.slice s).degree (L ∪ T) * (2 * r * p) ^ a =
      (2 * r) ^ a * ((G.slice s).degree (L ∪ T) * p ^ a) := by
        rw [mul_pow]
        ring
    _ ≤ (2 * r) ^ a * ((G.slice s).degree L * p ^ (a + T.ncard)) := by gcongr
    _ = _ := by
        rw [one_div_pow, mul_pow (2 * r : ℝ) p, pow_add, pow_add]
        field_simp

open scoped Classical in
/-- If a finite set `K` and a finite set `B` both have `m` elements, then
`q ^ #(K ∪ B) ≤ q ^ m * ∑ T ⊆ K with T ⊆ B, q ^ (m - #T)` for `q ≥ 0`. -/
private lemma pow_ncard_union_le_mul_sum {K : Finset α} {B : Set α} {m : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (hK : K.card = m) (hB : B.ncard = m) (hBfin : B.Finite) :
    q ^ ((K : Set α) ∪ B).ncard ≤ q ^ m * ∑ T ∈ K.powerset with ↑T ⊆ B, q ^ (m - T.card) := by
  have hKB : ((K.filter (· ∈ B) : Finset α) : Set α) = (K : Set α) ∩ B := Finset.coe_filter _ _
  have hcard := ncard_union_add_ncard_inter (K : Set α) B (Finset.finite_toSet K) hBfin
  rw [← hKB, ncard_coe_finset, ncard_coe_finset, hK, hB] at hcard
  have hle : (K.filter (· ∈ B)).card ≤ m := hK ▸ Finset.card_filter_le _ _
  rw [(by grind : ((K : Set α) ∪ B).ncard = m + (m - (K.filter (· ∈ B)).card)), pow_add]
  have hmem : K.filter (· ∈ B) ∈ K.powerset.filter fun T ↦ ↑T ⊆ B :=
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _),
      fun x hx ↦ (Finset.mem_filter.1 hx).2⟩
  grw [← Finset.single_le_sum (f := fun T : Finset α ↦ q ^ (m - T.card))
    (fun _ _ ↦ by positivity) hmem]

/-- Let `L` be a largest independent set of `G` with `1 ≤ r * (G.slice s).degree L * p ^ (s - #L)`
and let `e ∈ E(G.slice s)` contain `L`. With `q = 2 * r * p`, `m = s - #L` and
`μ = (G.slice s).degree L * q ^ m`, every finite family `𝓚` of edges of `G.slice s` that contain
`L` satisfies `∑ f ∈ 𝓚, q ^ #((e \ L) ∪ (f \ L)) ≤ q ^ m * (1 + μ * (1 + 1 / (2 * r)) ^ m)`. -/
private lemma sum_pow_ncard_union_le (hV : V(G).Finite) (hanti : IsAntichain (· ⊆ ·) E(G))
    (hr : 0 < r) (hp₀ : 0 < p) (hheavy : 1 ≤ r * (G.slice s).degree L * p ^ (s - L.ncard))
    (hmax : ∀ L', G.IsIndep L' → L.ncard < L'.ncard →
      r * (G.slice s).degree L' * p ^ (s - L'.ncard) < 1)
    (he : e ∈ E(G.slice s)) (hLe : L ⊆ e) {𝓚 : Finset (Set α)}
    (h𝓚 : ∀ f ∈ 𝓚, f ∈ E(G.slice s) ∧ L ⊆ f) :
    ∑ f ∈ 𝓚, (2 * r * p) ^ (e \ L ∪ f \ L).ncard ≤
      (2 * r * p) ^ (s - L.ncard) * (1 + (G.slice s).degree L * (2 * r * p) ^ (s - L.ncard) *
        (1 + 1 / (2 * r)) ^ (s - L.ncard)) := by
  classical
  have hfin (f : Set α) (hf : f ∈ E(G.slice s)) : f.Finite :=
    hV.subset (subset_vertexSet_of_mem_edgeSet hf.1)
  have hm (f : Set α) (hf : f ∈ E(G.slice s)) (hLf : L ⊆ f) : (f \ L).ncard = s - L.ncard := by
    rw [ncard_sdiff hLf ((hfin f hf).subset hLf), (mem_edgeSet_slice.1 hf).2]
  set K := ((hfin e he).sdiff (t := L)).toFinset
  have hK : (K : Set α) = e \ L := Finite.coe_toFinset _
  have hKm : K.card = s - L.ncard := by rw [← ncard_coe_finset, hK, hm e he hLe]
  calc ∑ f ∈ 𝓚, (2 * r * p) ^ (e \ L ∪ f \ L).ncard
      ≤ ∑ f ∈ 𝓚, (2 * r * p) ^ (s - L.ncard) *
          ∑ T ∈ K.powerset with ↑T ⊆ f \ L, (2 * r * p) ^ (s - L.ncard - T.card) := by
        gcongr with f hf
        obtain ⟨hf, hLf⟩ := h𝓚 f hf
        rw [← hK]
        exact pow_ncard_union_le_mul_sum (by positivity) hKm (hm f hf hLf) (hfin f hf).sdiff
    _ = (2 * r * p) ^ (s - L.ncard) * ∑ T ∈ K.powerset,
          (𝓚.filter fun f ↦ ↑T ⊆ f \ L).card * (2 * r * p) ^ (s - L.ncard - T.card) := by
        rw [← Finset.mul_sum, Finset.sum_comm' (t' := K.powerset)
          (s' := fun T ↦ 𝓚.filter fun f ↦ ↑T ⊆ f \ L) fun f T ↦ by
            simp only [Finset.mem_filter]
            tauto]
        simp
    _ ≤ (2 * r * p) ^ (s - L.ncard) * ∑ T ∈ K.powerset,
          (G.slice s).degree (L ∪ T) * (2 * r * p) ^ (s - L.ncard - T.card) := by
        gcongr with T hT
        rw [← ncard_coe_finset]
        refine ncard_le_ncard (fun f hf ↦ ?_)
          ((finite_edgeSet (H := G.slice s) hV).subset (sep_subset _ _))
        obtain ⟨hf𝓚, hTf⟩ := Finset.mem_filter.1 hf
        obtain ⟨hf, hLf⟩ := h𝓚 f hf𝓚
        exact ⟨hf, union_subset hLf (hTf.trans sdiff_subset)⟩
    _ ≤ (2 * r * p) ^ (s - L.ncard) * ∑ T ∈ K.powerset,
          ((G.slice s).degree L * (2 * r * p) ^ (s - L.ncard) * (1 / (2 * r)) ^ T.card +
            if T = K then 1 else 0) := by
        gcongr with T hT
        have h := degree_union_mul_pow_le hV hanti hr hp₀ hheavy hmax he hLe (T := T)
          (hK ▸ Finset.coe_subset.2 (Finset.mem_powerset.1 hT))
        simpa only [ncard_coe_finset, ← hK, Finset.coe_inj] using h
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_powerset_self K)]
        have h := Finset.sum_pow_mul_eq_add_pow (1 / (2 * r : ℝ)) 1 K
        simp only [one_pow, mul_one] at h
        rw [h, hKm]
        ring

/-! ### The moments of the number of edges of the link -/

/-- Let `W_q` be the `q`-random subset of `V(G)` and let `L ⊆ V(G)` with `#L < r` satisfy
`(1 - 1 / (4 * r)) ^ #L * q ^ #L * ℙ(W_q ∈ ℐ(G)) ≤ ℙ(L ⊆ W_q ∈ ℐ(G))`. Then `W_q` is independent
and contains a set `f \ L` with `f ∈ 𝓚 ⊆ E(G)` with probability at most `ℙ(W_q ∈ ℐ(G)) / 4`. -/
private lemma setBernoulli_real_sep_exists_le [Countable α] (hV : V(G).Finite) {q : unitInterval}
    (hq : 0 < (q : ℝ)) (hLV : L ⊆ V(G)) (hLr : L.ncard < r)
    (hhard : (1 - 1 / (4 * r : ℝ)) ^ L.ncard * q ^ L.ncard * setBer(V(G), q).real G.indepSets ≤
      setBer(V(G), q).real {J ∈ G.indepSets | L ⊆ J})
    {𝓚 : Finset (Set α)} (h𝓚 : ∀ f ∈ 𝓚, f ∈ E(G)) :
    setBer(V(G), q).real {J ∈ G.indepSets | ∃ f ∈ 𝓚, f \ L ⊆ J} ≤
      setBer(V(G), q).real G.indepSets / 4 := by
  set 𝓐 := {J | ∃ f ∈ 𝓚, f \ L ⊆ J}
  have h𝓑 : IsLowerSet (G.indepSets \ 𝓐) :=
    fun J J' hJ'J hJ ↦ ⟨hJ.1.mono hJ'J, fun ⟨f, hf, hfJ'⟩ ↦ hJ.2 ⟨f, hf, hfJ'.trans hJ'J⟩⟩
  have h := hhard.trans ((setBernoulli_real_mono (𝓐 := {J ∈ G.indepSets | L ⊆ J})
      (𝓑 := {J ∈ G.indepSets \ 𝓐 | L ⊆ J})
    fun J _ hJ ↦ ⟨⟨hJ.1, fun ⟨f, hf, hfJ⟩ ↦ hJ.1.not_subset (h𝓚 f hf)
      ((sdiff_subset_iff.1 hfJ).trans (union_subset hJ.2 subset_rfl))⟩, hJ.2⟩).trans
    (setBernoulli_real_sep_subset_le_pow_mul hV hLV h𝓑 q))
  rw [mul_comm _ ((q : ℝ) ^ L.ncard), mul_assoc] at h
  have := setBernoulli_real_inter_add_sdiff hV q G.indepSets 𝓐
  change setBer(V(G), q).real (G.indepSets ∩ 𝓐) ≤ _
  nlinarith [le_of_mul_le_mul_left h (pow_pos hq _), three_div_four_le_pow hLr,
    measureReal_nonneg (μ := setBer(V(G), q)) (s := G.indepSets)]

/-- **The first moment bound.** Let `G` be a hypergraph whose edges form an antichain, such that
the `q`-random subset `W_q` of `V(G)` satisfies
`(1 - 1 / (4 * r)) ^ #K * q ^ #K * ℙ(W_q ∈ ℐ(G)) ≤ ℙ(K ⊆ W_q ∈ ℐ(G))` for every independent set
`K`. If every member `f` of `𝓚` is an edge of `G.slice s` that contains a nonempty set `L` with
`s - #L < r`, then
`3 / 4 * (#𝓚 * q ^ (s - #L)) * ℙ(W_q ∈ ℐ(G)) ≤ ∑ f ∈ 𝓚, ℙ(f \ L ⊆ W_q ∈ ℐ(G))`. -/
private lemma mul_setBernoulli_real_le_sum (hV : V(G).Finite)
    (hanti : IsAntichain (· ⊆ ·) E(G)) {q : unitInterval}
    (hhard : ∀ L, G.IsIndep L → (1 - 1 / (4 * r : ℝ)) ^ L.ncard * q ^ L.ncard *
      setBer(V(G), q).real G.indepSets ≤ setBer(V(G), q).real {J ∈ G.indepSets | L ⊆ J})
    (hLne : L.Nonempty) (hm : s - L.ncard < r) {𝓚 : Finset (Set α)}
    (h𝓚 : ∀ f ∈ 𝓚, f ∈ E(G.slice s) ∧ L ⊆ f) :
    3 / 4 * (𝓚.card * (q : ℝ) ^ (s - L.ncard)) * setBer(V(G), q).real G.indepSets ≤
      ∑ f ∈ 𝓚, setBer(V(G), q).real {J ∈ G.indepSets | f \ L ⊆ J} := by
  rw [mul_left_comm, mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun f hf ↦ ?_
  obtain ⟨⟨hfG, hfs⟩, hLf⟩ := h𝓚 f hf
  have h := hhard (f \ L) (isIndep_of_ssubset hanti hfG (sdiff_lt hLf hLne.ne_empty))
  rw [ncard_sdiff hLf (hV.subset (hLf.trans (subset_vertexSet_of_mem_edgeSet hfG))), hfs] at h
  grw [three_div_four_le_pow hm]
  · linarith
  · exact pow_nonneg q.2.1 _

/-- **The second moment bound.** Under the assumptions of `sum_pow_ncard_union_le`, the `q`-random
subset `W_q` of `V(G)` with `q = 2 * r * p` and every finite family `𝓚` of edges of `G.slice s`
that contain `L` satisfy
`∑ f ∈ 𝓚, ∑ f' ∈ 𝓚, ℙ((f \ L) ∪ (f' \ L) ⊆ W_q ∈ ℐ(G)) ≤ #𝓚 * q ^ m * (1 + μ * c) * ℙ(W_q ∈ ℐ(G))`,
where `m = s - #L`, `μ = (G.slice s).degree L * q ^ m` and `c = (1 + 1 / (2 * r)) ^ m`. -/
private lemma sum_sum_setBernoulli_real_le [Countable α] (hV : V(G).Finite)
    (hanti : IsAntichain (· ⊆ ·) E(G)) (hr : 0 < r) (hp₀ : 0 < p) {q : unitInterval}
    (hq : (q : ℝ) = 2 * r * p) (hheavy : 1 ≤ r * (G.slice s).degree L * p ^ (s - L.ncard))
    (hmax : ∀ L', G.IsIndep L' → L.ncard < L'.ncard →
      r * (G.slice s).degree L' * p ^ (s - L'.ncard) < 1)
    {𝓚 : Finset (Set α)} (h𝓚 : ∀ f ∈ 𝓚, f ∈ E(G.slice s) ∧ L ⊆ f) :
    ∑ f ∈ 𝓚, ∑ f' ∈ 𝓚, setBer(V(G), q).real {J ∈ G.indepSets | f \ L ∪ f' \ L ⊆ J} ≤
      𝓚.card * q ^ (s - L.ncard) * (1 + (G.slice s).degree L * q ^ (s - L.ncard) *
        (1 + 1 / (2 * r)) ^ (s - L.ncard)) * setBer(V(G), q).real G.indepSets := by
  have hsub (f : Set α) (hf : f ∈ 𝓚) : f \ L ⊆ V(G) :=
    sdiff_subset.trans (subset_vertexSet_of_mem_edgeSet (h𝓚 f hf).1.1)
  grw [Finset.sum_le_sum fun f hf ↦ Finset.sum_le_sum fun f' hf' ↦
    setBernoulli_real_sep_subset_le_pow_mul hV (union_subset (hsub f hf) (hsub f' hf'))
      G.isLowerSet_indepSets q]
  simp_rw [← Finset.sum_mul]
  rw [hq]
  grw [Finset.sum_le_sum fun f hf ↦ sum_pow_ncard_union_le hV hanti hr hp₀ hheavy hmax
    (h𝓚 f hf).1 (h𝓚 f hf).2 h𝓚]
  rw [Finset.sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-! ### The weight of the cover -/

/-- The heart of the derivation. Let `G` be a hypergraph whose edges form an antichain and have at
least two vertices, and suppose that `ℙ(L ⊆ W_q | W_q ∈ ℐ(G)) ≥ (1 - δ) ^ #L * q ^ #L` for every
independent set `L`, where `W_q` is the `q`-random subset of `V(G)`, `δ = 1 / (4 * r)` and
`q = 2 * r * p ≤ δ`. If a nonempty independent set `L` and `s ≤ r` are such that every larger
independent set `L'` has `r * (G.slice s).degree L' * p ^ (s - #L') < 1`, then so does `L`. -/
private lemma lt_one_of_forall_lt [Countable α] (hV : V(G).Finite)
    (hanti : IsAntichain (· ⊆ ·) E(G)) (hG : ∀ e ∈ E(G), 2 ≤ e.ncard) (hr : 0 < r)
    (hp₀ : 0 < p) (hp : 8 * r ^ 2 * p ≤ 1) {q : unitInterval} (hq : (q : ℝ) = 2 * r * p)
    (hhard : ∀ L, G.IsIndep L → (1 - 1 / (4 * r : ℝ)) ^ L.ncard * q ^ L.ncard *
      setBer(V(G), q).real G.indepSets ≤ setBer(V(G), q).real {J ∈ G.indepSets | L ⊆ J})
    (hL : G.IsIndep L) (hLne : L.Nonempty) (hsr : s ≤ r)
    (hmax : ∀ L', G.IsIndep L' → L.ncard < L'.ncard →
      r * (G.slice s).degree L' * p ^ (s - L'.ncard) < 1) :
    r * (G.slice s).degree L * p ^ (s - L.ncard) < 1 := by
  by_contra! hheavy
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq₀ : (0 : ℝ) < q := by rw [hq]; positivity
  have hfin : {e ∈ E(G.slice s) | L ⊆ e}.Finite :=
    (finite_edgeSet (H := G.slice s) hV).subset (sep_subset _ _)
  have h𝓚 (f : Set α) (hf : f ∈ hfin.toFinset) : f ∈ E(G.slice s) ∧ L ⊆ f := hfin.mem_toFinset.1 hf
  have hdeg : (G.slice s).degree L = hfin.toFinset.card := ncard_eq_toFinset_card _ hfin
  obtain ⟨e, he⟩ : hfin.toFinset.Nonempty := by
    rw [← Finset.card_pos, ← hdeg, Nat.pos_iff_ne_zero]
    intro h
    rw [h, Nat.cast_zero, mul_zero, zero_mul] at hheavy
    linarith
  obtain ⟨heG, hLe⟩ := h𝓚 e he
  have hLs : L.ncard < s := (mem_edgeSet_slice.1 heG).2 ▸ ncard_lt_ncard
    (hLe.ssubset_of_ne fun h ↦ hL.not_subset heG.1 h.ge)
    (hV.subset (subset_vertexSet_of_mem_edgeSet heG.1))
  have hL₁ : 1 ≤ L.ncard := (ncard_pos (hV.subset hL.1)).2 hLne
  set Z := setBer(V(G), q).real G.indepSets
  set μ := (G.slice s).degree L * (q : ℝ) ^ (s - L.ncard) with hμ
  set c := (1 + 1 / (2 * r : ℝ)) ^ (s - L.ncard)
  have hZ₀ : 0 < Z := (pow_pos (sub_pos.2 (by rw [hq]; nlinarith)) _).trans_le
    (one_sub_pow_le_setBernoulli_real_indepSets hV (fun h ↦ by simpa using hG ∅ h) q)
  have hμ₂ : 2 ≤ μ := by
    have h₁ : (2 * r : ℝ) ≤ (2 * r) ^ (s - L.ncard) := le_self_pow₀ (by linarith) (by grind)
    rw [hμ, hq, mul_pow]
    nlinarith [pow_pos hp₀ (s - L.ncard)]
  have h₁ := mul_setBernoulli_real_le_sum hV hanti hhard hLne (by grind) h𝓚
  have h₂ := sum_sum_setBernoulli_real_le hV hanti hr hp₀ hq hheavy hmax h𝓚
  have h₃ := setBernoulli_real_sep_exists_le hV hq₀ hL.1 (by grind) (hhard L hL)
    fun f hf ↦ (mem_edgeSet_slice.1 (h𝓚 f hf).1).1
  rw [← hdeg] at h₁ h₂
  have hCS := (pow_le_pow_left₀ (by positivity) h₁ 2).trans
    ((sq_sum_setBernoulli_real_le hV q G.indepSets hfin.toFinset (· \ L)).trans
      (mul_le_mul h₃ h₂ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        measureReal_nonneg) (by positivity)))
  have h₄ : 9 * μ ≤ 4 * (1 + μ * c) := by
    refine le_of_mul_le_mul_right (a := μ * Z ^ 2 / 16) ?_ (by positivity)
    linarith
  nlinarith [mul_lt_mul_of_pos_left (one_add_pow_lt (by grind : s - L.ncard < r))
    (by linarith : 0 < μ)]

/-- **The weight bound.** Let `G` be a hypergraph on a countable type with a finite vertex set,
whose edges form an antichain and have at least two vertices. Suppose that
`ℙ(L ⊆ W_q | W_q ∈ ℐ(G)) ≥ (1 - δ) ^ #L * q ^ #L` for every independent set `L`, where `W_q` is the
`q`-random subset of `V(G)`, `δ = 1 / (4 * r)` and `q = 2 * r * p ≤ δ`. Then the edges of `G` with
at most `r` vertices have `p`-weight at most `p * #V(G)`. -/
lemma weight_restrict_le_of_hardcore [Countable α] (hV : V(G).Finite)
    (hanti : IsAntichain (· ⊆ ·) E(G)) (hG : ∀ e ∈ E(G), 2 ≤ e.ncard) (hr : 0 < r)
    (hp₀ : 0 < p) (hp : 8 * r ^ 2 * p ≤ 1) {q : unitInterval} (hq : (q : ℝ) = 2 * r * p)
    (hhard : ∀ L, G.IsIndep L → (1 - 1 / (4 * r : ℝ)) ^ L.ncard * q ^ L.ncard *
      setBer(V(G), q).real G.indepSets ≤ setBer(V(G), q).real {J ∈ G.indepSets | L ⊆ J}) :
    (G.restrict {e | e.ncard ≤ r}).weight p ≤ p * V(G).ncard := by
  refine weight_restrict_le_of_forall_lt hV hG hr hp₀.le fun v hv s hs ↦ ?_
  by_contra! hheavy
  have hv : G.IsIndep {v} := ⟨singleton_subset_iff.2 hv, fun e he hev ↦ by
    grind [(hG e he).trans (ncard_le_ncard hev), ncard_singleton]⟩
  obtain ⟨L, ⟨hL, hLne, hLheavy⟩, hLmax⟩ := exists_max_image
    {L | G.IsIndep L ∧ L.Nonempty ∧ 1 ≤ r * (G.slice s).degree L * p ^ (s - L.ncard)} ncard
    (hV.finite_subsets.subset fun L hL ↦ hL.1.1)
    ⟨{v}, hv, singleton_nonempty v, by rwa [ncard_singleton]⟩
  refine (lt_one_of_forall_lt hV hanti hG hr hp₀ hp hq hhard hL hLne (Finset.mem_Icc.1 hs).2
    fun L' hL' hLL' ↦ ?_).not_ge hLheavy
  by_contra! h
  exact (hLmax L' ⟨hL', nonempty_of_ncard_ne_zero (by grind), h⟩).not_gt hLL'

/-! ### The cover container lemma -/

/-- **The cover container lemma** (Theorem A) for a hypergraph on a countable type. -/
private lemma exists_containers_cover_two_le_of_countable [Countable α] {H : Hypergraph α}
    (hV : V(H).Finite) (hH : H.IsUniform r) (hp₀ : 0 < p) (hp : p ≤ 1 / (8 * r ^ 2)) :
    ∃ F : ContainerFingerprintFamily H, ∀ S ∈ F.fingerprints,
      S.ncard ≤ 8 * r ^ 2 * p * V(H).ncard ∧
      ∃ G : Hypergraph α, V(G) = F.container S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧
        G.Covers (H.induce (F.container S)) ∧ G.weight p ≤ p * (F.container S).ncard := by
  obtain rfl | hr := Nat.eq_zero_or_pos r
  · norm_num at hp
    linarith
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hp' : 8 * r ^ 2 * p ≤ 1 := by rwa [le_div_iff₀ (by positivity), mul_comm] at hp
  obtain ⟨F, hF⟩ := exists_containers_interpolating hV
    (p := ⟨2 * r * p, by positivity, by nlinarith⟩) (δ := 1 / (4 * r))
    (by positivity : (0 : ℝ) < 2 * r * p) (by rw [le_div_iff₀ (by positivity)]; nlinarith)
    (by rw [div_lt_one (by positivity)]; linarith)
  refine ⟨F, fun S hS ↦ ?_⟩
  obtain ⟨hcard, G, hGV, hG2, hGcov, hGhard⟩ := hF S hS
  have hCV := F.container_subset_vertexSet S hS
  have hGfin : V(G).Finite := hGV ▸ (hV.subset hCV).sdiff
  have hind : G.minimal.indepSets = G.indepSets := by
    ext L
    exact isIndep_minimal_iff (finite_edgeSet hGfin)
  refine ⟨?_, (G.minimal.restrict {e | e.ncard ≤ r}).induce (F.container S), rfl,
    fun e he ↦ hG2 e he.1.1.prop, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at hcard
    push_cast at hcard
    linarith
  · intro e he
    obtain ⟨heH, heC⟩ := mem_edgeSet_induce.1 he
    obtain ⟨f, hf, hfe⟩ := ((covers_minimal (finite_edgeSet hGfin)).trans hGcov) e he
    refine ⟨f, ⟨⟨hf, ?_⟩, hfe.trans heC⟩, hfe⟩
    exact (ncard_le_ncard hfe (hV.subset (subset_vertexSet_of_mem_edgeSet heH))).trans
      (hH e heH).le
  have hE : E((G.minimal.restrict {e | e.ncard ≤ r}).induce (F.container S)) =
      E(G.minimal.restrict {e | e.ncard ≤ r}) :=
    sep_eq_self_iff_mem_true.2 fun e he ↦
      (subset_vertexSet_of_mem_edgeSet he.1.prop).trans (hGV ▸ sdiff_subset)
  rw [weight, hE, ← weight]
  grw [weight_restrict_le_of_hardcore (G := G.minimal) hGfin (setOfPred_minimal_antichain _)
    (fun e he ↦ hG2 e he.prop) hr hp₀ hp' rfl fun L hL ↦ by
      rw [hind]
      exact hGhard L ((isIndep_minimal_iff (finite_edgeSet hGfin)).1 hL)]
  grw [ncard_le_ncard (hGV ▸ sdiff_subset) (hV.subset hCV)]

/-- **The cover container lemma** (Theorem A of Campos and Samotij), derived from the
interpolating container lemma (Theorem E) as in Section 5 of the paper.

Let `H` be an `r`-uniform hypergraph with a finite vertex set and let `0 < p ≤ 1 / (8 * r ^ 2)`.
There is a container family with fingerprints such that every fingerprint `S` has at most
`8 * r ^ 2 * p * #V(H)` elements, and for every fingerprint `S` the hypergraph `H[C]`, where `C` is
the container of `S`, is covered by a hypergraph `G` on `C` with `G.weight p ≤ p * #C`, all of
whose edges have at least two vertices. -/
theorem exists_containers_cover_two_le {α : Type*} {H : Hypergraph α} (hV : V(H).Finite)
    {r : ℕ} (hH : H.IsUniform r) {p : ℝ} (hp₀ : 0 < p) (hp : p ≤ 1 / (8 * r ^ 2)) :
    ∃ F : ContainerFingerprintFamily H, ∀ S ∈ F.fingerprints,
      S.ncard ≤ 8 * r ^ 2 * p * V(H).ncard ∧
      ∃ G : Hypergraph α, V(G) = F.container S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧
        G.Covers (H.induce (F.container S)) ∧ G.weight p ≤ p * (F.container S).ncard := by
  have := hV.to_subtype
  have hH' : (H.comap ((↑) : V(H) → α)).IsUniform r := fun e he ↦ by
    rw [← hH _ he, ncard_image_of_injective _ Subtype.val_injective]
  obtain ⟨F, hF⟩ := exists_containers_cover_two_le_of_countable (toFinite _) hH' hp₀ hp
  rw [ncard_vertexSet_comap_val] at hF
  exact (exists_containerFingerprintFamily_iff fun S C ↦ S.ncard ≤ 8 * r ^ 2 * p * V(H).ncard ∧
    ∃ G : Hypergraph α, V(G) = C ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧ G.Covers (H.induce C) ∧
      G.weight p ≤ p * C.ncard).2
    (exists_fingerprints_containers_cover_of_comap (R := fun e ↦ 2 ≤ e.ncard)
      (fun e he ↦ by rwa [ncard_image_of_injective _ Subtype.val_injective])
      ((exists_containerFingerprintFamily_iff fun S C ↦
        S.ncard ≤ 8 * r ^ 2 * p * V(H).ncard ∧ ∃ G : Hypergraph V(H), V(G) = C ∧
          (∀ e ∈ E(G), 2 ≤ e.ncard) ∧ G.Covers ((H.comap (↑)).induce C) ∧
            G.weight p ≤ p * C.ncard).1 ⟨F, hF⟩))

/-- `Hypergraph.exists_containers_cover_two_le`, stated with Mathlib's `Hypergraph` API and
independent sets alone. -/
theorem exists_fingerprints_containers_cover_two_le {α : Type*} {H : Hypergraph α}
    (hV : V(H).Finite) {s : ℕ} (hH : ∀ e ∈ E(H), e.ncard = s) {p : ℝ} (hp₀ : 0 < p)
    (hp : p ≤ 1 / (8 * s ^ 2)) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I ∈ H.indepSets, g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧ S.ncard ≤ 8 * s ^ 2 * p * V(H).ncard ∧
        ∃ G : Hypergraph α, V(G) = f S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧
          (∀ e ∈ E(H), e ⊆ f S → ∃ e' ∈ E(G), e' ⊆ e) ∧
          ∑ᶠ e ∈ E(G), p ^ e.ncard ≤ p * (f S).ncard := by
  obtain ⟨F, hF⟩ := exists_containers_cover_two_le hV hH hp₀ hp
  refine ⟨F.fingerprints, F.fingerprint, F.container, fun I hI ↦
    ⟨F.fingerprint_mem I hI, F.sandwich hI⟩, fun S hS ↦ ?_⟩
  obtain ⟨hcard, G, hGV, hG2, hGcov, hGwt⟩ := hF S hS
  exact ⟨F.fingerprint_subset_vertexSet S hS, F.container_subset_vertexSet S hS, hcard, G, hGV,
    hG2, fun e he hsub ↦ hGcov e ⟨he, hsub⟩, hGwt⟩

end Hypergraph
