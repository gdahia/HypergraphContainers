# Refactor 1 — state the asymmetric container lemma through `Container.lean`

**Value:** high. **Risk:** low (no existing proof is touched). **Effort:** ~100 lines of new
code in a new file, plus optional rewrites in `Sumset.lean`.

## What exists

`HypergraphContainers/Container.lean` defines, once, for an arbitrary preordered type `σ`:

* `FingerprintFamily (𝓘 : Set σ)` (`Container.lean:67`) — `fingerprints : Set σ`,
  `fingerprint : σ → σ`, `fingerprint_mem`, `fingerprint_le`;
* `ContainerFamily (𝓘 : Set σ)` (`Container.lean:136`) — the above plus `container : σ → σ`
  and `le_container : ∀ ⦃I⦄, I ∈ 𝓘 → I ≤ container (fingerprint I)`;
* `FingerprintsSatisfy` / `ContainersSatisfy` (`Container.lean:103`, `:184`) with `.mono`,
  `.and`, `.forall_fingerprints`, `.exists_container`;
* `containers`, `fiber`, `fiber_subset_Icc`, `subset_iUnion_Icc` (`Container.lean:147`, `:179`);
* `comap` (`Container.lean:242`), which transports a container family along `φ : σ → τ`,
  `ψ : τ → σ` that are mutually inverse on the objects and fingerprints involved, together with
  `comap_fingerprintsSatisfy` and `comap_containersSatisfy`.

`Cover.lean` and `Packaged.lean` both consume this interface; `exists_containers_finset`
(`Algorithm.lean:853`) produces a `ContainerFamily (indepFinsets V 𝓗₀)` directly.

## What the asymmetric side does instead

`exists_asymmetric_containers` (`Asymmetric/Main.lean:118`) ends in a bare seven-fold
conjunction under `∃ 𝓢 g f`. Four of those seven conjuncts are exactly the `ContainerFamily`
fields, re-inlined:

| conjunct in `Main.lean` | interface counterpart |
|---|---|
| `∀ I ∈ indepSets C 𝓗 m, g I ∈ 𝓢` | `fingerprint_mem` |
| `(g I).1 i ⊆ I ∩ C.V i` and `(g I).2 ⊆ I ∩ C.Vl` | `fingerprint_le` |
| `I ∩ C.V i ⊆ (f (g I)).1 i` and `I ∩ C.Vl ⊆ (f (g I)).2` | `le_container` |
| `∀ S ∈ 𝓢, (∀ i, S.1 i ⊆ C.V i ∧ (S.1 i).card ≤ b) ∧ …` | `FingerprintsSatisfy` |
| the three shrink conjuncts | `ContainersSatisfy` |

The two containment conjuncts are literally the order relation of the product preorder on
`(Fin n → Finset α) × Finset α`: `Prod.instLE` is componentwise, `Pi.instLE` is pointwise, and
`Finset.instLE` is `⊆`. So `S ≤ X ≤ f S` unfolds to exactly the sandwich the theorem states.

The construction inside the proof already has the right shape — `g` at `Main.lean:296`, the
determinacy step `hdet` at `:300`, `f` by `dif_pos` on `∃ I ∈ indepSets C 𝓗 m, g I = S` at
`:309`, and `hfg` at `:313` — which mirrors, line for line, `exists_containers_finset`'s
`set g`/`set f`/`hfval` block (`Algorithm.lean:869–876`).

## Target design

New file `HypergraphContainers/Asymmetric/Family.lean`, importing
`HypergraphContainers.Asymmetric.Main` and `HypergraphContainers.Container`.

```lean
namespace AsymmetricContainers

/-- The traces of a vertex set on the classes. -/
def traces (C : Classes α n) (I : Finset α) : (Fin n → Finset α) × Finset α :=
  (fun i => I ∩ C.V i, I ∩ C.Vl)

/-- The vertex set recovered from its traces. -/
def join (X : (Fin n → Finset α) × Finset α) : Finset α :=
  (Finset.univ.biUnion X.1) ∪ X.2

lemma join_traces {C : Classes α n} {I : Finset α} (hI : I ⊆ C.all) : join (traces C I) = I
lemma traces_mono {C : Classes α n} {I J : Finset α} (h : I ⊆ J) : traces C I ≤ traces C J
lemma join_mono : Monotone (join (α := α) (n := n))

/-- The objects of the container family: the traces of the independent sets. -/
def objects (C : Classes α n) (𝓗 : Finset (Finset α)) (m : ℕ) :
    Set ((Fin n → Finset α) × Finset α) :=
  traces C '' ↑(indepSets C 𝓗 m)
```

`traces` is injective on `indepSets C 𝓗 m` — that is `eq_of_inter_eq` (`Main.lean:46`),
already proved and already used by `hdet`.

The packaged statement:

```lean
theorem exists_asymmetric_containerFamily {r₀ : ℕ} (C : Classes α n) (hr₀ : 1 ≤ r₀)
    … (same hypotheses as exists_asymmetric_containers) … :
    ∃ 𝒞 : ContainerFamily (objects C 𝓗 m),
      𝒞.FingerprintsSatisfy (fun S => (∀ i, S.1 i ⊆ C.V i ∧ (S.1 i).card ≤ b) ∧
        S.2 ⊆ C.Vl ∧ S.2.card ≤ r₀ * b) ∧
      𝒞.ContainersSatisfy (fun X => (∀ i, X.1 i ⊆ C.V i) ∧ X.2 ⊆ C.Vl ∧
        ((∃ i, ((X.1 i).card : ℝ) ≤ (1 - shrinkConst n r₀ R) * (C.V i).card) ∨
          ((X.2.card : ℝ) ≤ C.Vl.card - shrinkConst n r₀ R * q)))
```

Proof, entirely from the existing theorem:

```lean
  obtain ⟨𝓢, g, f, hsmall, hmem, hfsub, hsand, hshrink, _, _⟩ :=
    exists_asymmetric_containers C hr₀ h𝓗 hsub hthin hlast hR hb hbV hbm hq hqm hdeg
  refine ⟨{ fingerprints := ↑𝓢
            fingerprint := fun X => g (join X)
            container := fun S => f S
            fingerprint_mem := ?_        -- rintro _ ⟨I, hI, rfl⟩; rw [join_traces …]; exact hmem I hI
            fingerprint_le := ?_         -- from hsand, componentwise: constructor <;> intro …
            le_container := ?_ }, ?_, ?_⟩
```

`fingerprint_le` and `le_container` are `Prod.mk_le_mk.2 ⟨fun i => …, …⟩` applied to the two
halves of `hsand`; the `Pi` component is `fun i => (hsand I hI).1 i |>.1`.

Two of the seven conjuncts of `exists_asymmetric_containers` — the "ordered" shrink
(`∀ i, (S.1 i).Nonempty → ∃ j, i ≤ j ∧ …`) and the last-class shrink — have no counterpart in
the interface, because they are statements about the *fingerprint*, not about the container.
They stay as extra conjuncts; `FingerprintsSatisfy` cannot express them since it quantifies over
`S` alone and they mention `𝒞.container S`. If they are ever needed in packaged form, the honest
home is a predicate on pairs, `∀ S ∈ 𝒞.fingerprints, P S (𝒞.container S)`, which is what
`ContainersSatisfy.forall_fingerprints` (`Container.lean:187`) already normalises to.

## What this does *not* replace

`ContainerFamily.fingerprints` is a `Set σ`. `Sumset.node_step` (`Sumset.lean:601`) needs
`𝒞 : Finset (Finset G × Finset G × Finset G)` with an explicit `𝒞.card` bound, and
`SumsetTree.tree_bound` counts leaves. The interface carries no cardinality field, so the
`Finset`-valued `𝓢` must remain the primary output.

**Recommendation:** keep `exists_asymmetric_containers` exactly as it is and add
`exists_asymmetric_containerFamily` as a derived, better-documented statement — the same
relationship `Cover.lean` has to `Challenge.lean`'s spelled-out restatement. Do *not* rewrite
`Sumset.lean` against the interface.

## Migration steps

1. Add `Family.lean` with `traces`, `join`, `join_traces`, `traces_mono`, `join_mono`,
   `objects`. (~40 lines, all `Finset` bookkeeping; `join_traces` is `Finset.ext` plus
   `Classes.all` = `(univ.biUnion C.V) ∪ C.Vl`, `Basic.lean:102`.)
2. Add `exists_asymmetric_containerFamily` deriving it from the existing theorem. (~60 lines.)
3. Add the import to `HypergraphContainers.lean` (alphabetical: after `Asymmetric.Descent`).
4. Optionally add the `comap` transport to the `Finset α` preorder:
   `𝒞.comap join_mono (fun I hI => ⟨I, hI, rfl⟩) (fun I hI => join_traces …) (fun S hS => …)`,
   giving `ContainerFamily ↑(indepSets C 𝓗 m)` in the subset order. The `hright` obligation
   `traces C (join S) = S` needs `∀ i, S.1 i ⊆ C.V i` and `S.2 ⊆ C.Vl`, which is exactly what
   `FingerprintsSatisfy` supplies — the same pattern as `Cover.lean:114`.
5. Mention the new statement in `README.md` and add it to `formalization.yaml`'s
   `main_results` (`sorry_count: 0`, standard axioms).

## Verification

`lake build`, `lake lint`, and `#print axioms
AsymmetricContainers.exists_asymmetric_containerFamily`. No existing declaration changes, so
no risk of regression in `Round.lean`/`Descent.lean`/`Sumset*.lean`.
