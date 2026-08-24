# Refactor 3 — share the degree/link layer between `Weight.lean` and `Asymmetric/Basic.lean`

**Value:** medium — small line saving, but it removes a genuine duplication of concept and
exposes a simplification of `deg` that is worth making on its own.
**Risk:** low if done additively; medium if `Weight.lean` is generalised.
**Effort:** ~30 lines new, ~25 deleted, for the additive version.

## The duplication

`Weight.lean` already has the combinatorial layer:

```lean
def link (L : Finset α) (𝓕 : Finset (Finset α)) : Finset (Finset α) :=
  {E ∈ 𝓕 | L ⊆ E}.image (· \ L)                                   -- Weight.lean:110

noncomputable def lwt (p : ℝ) (L : Finset α) (𝓕 : Finset (Finset α)) : ℝ :=
  ∑ E ∈ {E ∈ 𝓕 | L ⊆ E}, p ^ (E.card - L.card)                    -- Weight.lean:114
```

with `wt_link` (`:138`), `lwt_mono` (`:151`), `lwt_eq_zero` (`:155`), `exists_of_lwt_pos`
(`:163`), `lwt_union_le` (`:169`), `sum_lwt_unif` (`:178`), `lwt_singleton` (`:189`),
`lwt_link_of_disjoint` (`:196`).

`Asymmetric/Basic.lean` re-derives the unweighted case:

```lean
def deg (𝓕 : Finset (Finset α)) (P T : Finset α) : ℕ :=
  (𝓕.filter fun E => T ⊆ E \ P).card                              -- Basic.lean:234
```

with `deg_mono_family`, `deg_mono_set`, `deg_empty`, `deg_union_le`, `deg_mono_removed`
(`:239–258`), which are `lwt_mono`, `lwt_eq_zero`, `lwt_union_le` at `p = 1` plus one lemma about
the extra argument `P`.

Note that `lwt` is a sum **over `𝓕`**, not over the image, so it is already multiplicity-correct;
the earlier worry that `Weight.lean` cannot express repeated edges applies to `link`, not to
`lwt`. `wt_link` (`:138`) is exactly the statement that `E ↦ E \ L` is a bijection on
`{E ∈ 𝓕 | L ⊆ E}`, so even `link` loses nothing *when `L ⊆ E`*. Where remainders genuinely
collapse is `E \ P` for `P ⊄ E`, which is why `RState.A` and `RState.G` (`Round.lean:37`) hold
*original* edges and compute remainders on the fly — that design should stay.

## The simplification worth making anyway

`Finset.subset_sdiff : s ⊆ t \ u ↔ s ⊆ t ∧ Disjoint s u`
(`Mathlib/Data/Finset/SDiff.lean:159`) gives (checked against this project's toolchain)

```lean
lemma deg_eq (𝓕 : Finset (Finset α)) (P T : Finset α) :
    deg 𝓕 P T = if Disjoint T P then {E ∈ 𝓕 | T ⊆ E}.card else 0 := by
  rw [deg]
  split_ifs with h
  · congr 1; exact filter_congr fun E _ => by simp [Finset.subset_sdiff, h]
  · rw [card_eq_zero, filter_eq_empty_iff]
    exact fun _ _ hc => h (Finset.subset_sdiff.1 hc).2
```

All four lemmas in this document have been checked against this project's Lean/Mathlib
(`lake env lean` on a standalone file); `deg_mono_set` below is the verified proof.

That is, the `P` argument of `deg` influences the count **only through the guard
`Disjoint T P`**. Everything else is the plain codegree of `T` in `𝓕`. In the three uses —
`degA st v = deg st.A Ω.P {v}` (`Round.lean:125`), `dcur st T = deg st.G (Ω.P ∪ st.S) T`
(`:128`), `chk st T = deg st.G Ω.P T` (`:131`) — the guard is what encodes "this vertex/test set
has not been resolved yet".

## Target design

Add to `Weight.lean`, next to `link`:

```lean
/-- The codegree of `L` in `𝓕`: the number of members of `𝓕` containing `L`.  Unlike
`(link L 𝓕).card` this is defined without a `DecidableEq` on `α`. -/
def codeg (L : Finset α) (𝓕 : Finset (Finset α)) : ℕ := {E ∈ 𝓕 | L ⊆ E}.card

lemma codeg_mono_family (h : 𝓕 ⊆ 𝓖) : codeg L 𝓕 ≤ codeg L 𝓖
lemma codeg_mono_set (h : L ⊆ L') : codeg L' 𝓕 ≤ codeg L 𝓕
@[simp] lemma codeg_empty_family : codeg L (∅ : Finset (Finset α)) = 0
lemma codeg_union_le [DecidableEq α] : codeg L (𝓕 ∪ 𝓖) ≤ codeg L 𝓕 + codeg L 𝓖
lemma card_link [DecidableEq α] : (link L 𝓕).card = codeg L 𝓕
lemma lwt_one : lwt 1 L 𝓕 = codeg L 𝓕
lemma codeg_eq_zero (h : ∀ E ∈ 𝓕, ¬ L ⊆ E) : codeg L 𝓕 = 0
lemma exists_of_codeg_pos (h : 0 < codeg L 𝓕) : ∃ E ∈ 𝓕, L ⊆ E
```

`card_link` is `Finset.card_image_of_injOn` with the injectivity that `wt_link` already proves
inline (`Weight.lean:138–147`) — factor it out as `injOn_sdiff` and use it in both.

Then `Asymmetric/Basic.lean` keeps `deg` as the *guarded* codegree and derives its five lemmas:

```lean
def deg (𝓕 : Finset (Finset α)) (P T : Finset α) : ℕ := (𝓕.filter fun E => T ⊆ E \ P).card

lemma deg_eq : deg 𝓕 P T = if Disjoint T P then codeg T 𝓕 else 0    -- as above

lemma deg_mono_family (h : 𝓕 ⊆ 𝓖) : deg 𝓕 P T ≤ deg 𝓖 P T := by
  rw [deg_eq, deg_eq]; split_ifs; exacts [codeg_mono_family h, le_rfl]

lemma deg_mono_set (h : S ⊆ T) : deg 𝓕 P T ≤ deg 𝓕 P S := by
  rw [deg_eq, deg_eq]
  split_ifs with h₁ h₂ h₂
  · exact codeg_mono_set h
  · exact absurd (h₁.mono_left h) h₂      -- Disjoint T P and S ⊆ T give Disjoint S P
  · exact Nat.zero_le _
  · exact le_rfl
```

`deg_mono_removed` (`Basic.lean:255`) becomes `Disjoint.mono_right` on the guard; `deg_union_le`
becomes `codeg_union_le` under the guard.

## Two possible scopes

**Additive (recommended).** Add `codeg` and the seven lemmas to `Weight.lean`; add `deg_eq` to
`Basic.lean` and rewrite its five lemma proofs through it; import
`HypergraphContainers.Weight` from `Asymmetric/Basic.lean`. Nothing in `Algorithm.lean`,
`Cover.lean` or `Packaged.lean` changes; `Round.lean` and below are untouched because `deg`'s
statement is unchanged. Net: `Weight.lean` +35, `Basic.lean` −5, one new import.

**Generalising (not recommended now).** Push the `P`-shift into `Weight.lean` itself:

```lean
def relLink (P L : Finset α) (𝓕 : Finset (Finset α)) : Finset (Finset α) := {E ∈ 𝓕 | L ⊆ E \ P}
noncomputable def relWt (p : ℝ) (P L : Finset α) (𝓕 : Finset (Finset α)) : ℝ :=
  ∑ E ∈ relLink P L 𝓕, p ^ ((E \ P).card - L.card)
```

with `relLink ∅ = fun L 𝓕 => {E ∈ 𝓕 | L ⊆ E}` and `relWt p ∅ = lwt p`. This is the "right"
general definition and would let the asymmetric descent be run with a weight if that is ever
wanted, but it currently buys nothing: `deg_eq` shows the `P`-shift degenerates to a guard in the
unweighted case, and no proof in the repo needs `relWt` at `p ≠ 1`. Do this only if a weighted
asymmetric variant is actually formalised.

## Cost/benefit, honestly

The additive version saves about 25 lines and one duplicated concept. Its real payoff is
`deg_eq`: it makes the meaning of `deg`'s `P` argument explicit, and it is the kind of lemma that
shortens future proofs about `degA`/`dcur`/`chk`. If only one of the four refactors in this
directory is done, it should not be this one.

## Verification

`lake build`, `lake lint` (watch the `simpNF` linter: `codeg_empty_family` is a safe `@[simp]`,
but `deg_eq` must **not** be `@[simp]` — it introduces an `if` and would loop against
`deg_empty`). Then `#print axioms` on the three main results.
