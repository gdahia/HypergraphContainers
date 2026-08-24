# Refactor 4 — define `indepSets` through `indepFinsets`

**Value:** low on its own; do it together with Refactor 1, whose statement it feeds.
**Risk:** very low. **Effort:** ~25 lines.

## The duplication

`Weight.lean` already has the independence predicate for finite families:

```lean
def indepFinsets (V : Finset α) (𝓕 : Finset (Finset α)) : Set (Finset α) :=
  {I | I ⊆ V ∧ ∀ E ∈ 𝓕, ¬ E ⊆ I}                                   -- Weight.lean:271
```

with `mem_indepFinsets` (`:277`), `subset_of_mem_indepFinsets` (`:279`),
`indepFinsets_of_subset` (`:282`, downward closure) and `indepFinsets_mono` (`:286`,
antitone in the family). It is the index family of `exists_containers_finset`
(`Algorithm.lean:853`).

`Asymmetric/Main.lean` re-states it with an extra slack condition:

```lean
def indepSets (C : Classes α n) (𝓗 : Finset (Finset α)) (m : ℕ) : Finset (Finset α) :=
  C.all.powerset.filter fun I => (∀ E ∈ 𝓗, ¬ E ⊆ I) ∧ (C.Vl \ I).card ≤ m   -- Main.lean:32
```

The first two conjuncts of `mem_indepSets` (`Main.lean:35`) are `mem_indepFinsets` verbatim.

## Why the two cannot simply be identified

`indepFinsets` is a `Set (Finset α)`; `indepSets` must be a `Finset (Finset α)`, because the
proof takes `(indepSets C 𝓗 m).image g` to produce the fingerprint family `𝓢`
(`Main.lean:347`) and everything downstream counts it: `Sumset.node_step` (`Sumset.lean:601`)
asserts `𝒞.card ≤ ((b+1)(|V₁|+1)^b) * …`, and `SumsetTree.tree_bound` bounds the number of
leaves. `Container.lean`'s interface has no cardinality-of-family field, and `𝓘 : Set σ` there is
deliberately a `Set`. So the `Finset` version stays primary and the reuse is confined to the
*predicate*.

## Target design

In `Asymmetric/Main.lean` (or in `Family.lean` from Refactor 1), keep the definition and add the
bridge:

```lean
/-- The slack condition: `I` misses at most `m` vertices of the last class. -/
def MissesFew (C : Classes α n) (m : ℕ) (I : Finset α) : Prop := (C.Vl \ I).card ≤ m

lemma coe_indepSets (C : Classes α n) (𝓗 : Finset (Finset α)) (m : ℕ) :
    ↑(indepSets C 𝓗 m) = {I ∈ indepFinsets C.all 𝓗 | MissesFew C m I} := by
  ext I
  simp only [Finset.mem_coe, mem_indepSets, Set.mem_setOf_eq, mem_indepFinsets, MissesFew]
  tauto

lemma indepFinsets_of_mem_indepSets {I : Finset α} (h : I ∈ indepSets C 𝓗 m) :
    I ∈ indepFinsets C.all 𝓗 := ⟨(mem_indepSets.1 h).1, (mem_indepSets.1 h).2.1⟩
```

and then get, for free rather than by re-proof:

```lean
lemma indepSets_mono {𝓗 𝓖 : Finset (Finset α)} (h : 𝓗 ⊆ 𝓖) :
    indepSets C 𝓖 m ⊆ indepSets C 𝓗 m                    -- via indepFinsets_mono
lemma indepSets_mono_m {m m' : ℕ} (h : m ≤ m') : indepSets C 𝓗 m ⊆ indepSets C 𝓗 m'
```

Neither currently exists; `Sumset.pindep_mem_indepSets` (`Sumset.lean`) proves membership by
hand each time and would shorten by using `indepFinsets` for the first two conjuncts.

The downward-closure lemma `indepFinsets_of_subset` (`Weight.lean:282`) does **not** transfer:
`MissesFew` is *upward* closed in `I`, so `indepSets` is not downward closed. That asymmetry is
worth a docstring — it is the reason the container family's objects are the traces of the
independent sets rather than an order ideal, and it is easy to trip over.

## Optional extension: a `Challenge.lean`-style restatement

`Defs.lean` has the `Set`-level hypergraph API — `Hypergraph.IsIndep` (`:72`),
`Hypergraph.indepSets` (`:76`), `Hypergraph.ofFinset` (`:129`) — and `Challenge.lean` restates
Theorems A and D through Mathlib's `Combinatorics.Hypergraph` with every auxiliary notion
inlined. The asymmetric lemma has no such restatement. Adding

```lean
theorem Combinatorics.Hypergraph.exists_asymmetric_containers' … : …
```

against `Hypergraph.IsIndep` and `Hypergraph.ofFinset`, mirroring `Challenge.lean`'s style, would
make the asymmetric result readable to someone who has not read `Asymmetric/Basic.lean`'s
`Classes`/`Prof`/`Coord` encoding. That is a documentation deliverable rather than a refactor,
and it needs Refactor 1 first so that there is a `ContainerFamily` to restate.

## Migration steps

1. Import `HypergraphContainers.Weight` from `Asymmetric/Main.lean` (or from `Basic.lean`, which
   Refactor 3 would do anyway).
2. Add `MissesFew`, `coe_indepSets`, `indepFinsets_of_mem_indepSets`, `indepSets_mono`,
   `indepSets_mono_m`.
3. Rewrite the membership proofs in `Sumset.pindep_mem_indepSets` through
   `mem_indepFinsets`.
4. Leave `indepSets` itself unchanged — changing its definition would force
   `mem_indepSets` rewrites through `Descent.lean`, `Main.lean` and `Sumset.lean` for no gain.

## Verification

`lake build`, `lake lint`. The only risk is an import cycle: `Weight.lean` imports only Mathlib,
and nothing in `HypergraphContainers/` imports `Asymmetric/`, so adding
`import HypergraphContainers.Weight` to the `Asymmetric` subtree is safe.
