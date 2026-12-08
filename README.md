# Hypergraph container lemmas

Lean 4 formalization of the container lemma of
[*Containers meets Park–Pham*](https://arxiv.org/abs/2612.07914) by Marcelo Campos and Xinbu Cheng,
arXiv:2612.07914 (2026), and of its second main theorem. Their proof builds on the interpolating
container lemma of
[*Towards an optimal hypergraph container lemma*](https://link.springer.com/article/10.1007/s00493-026-00214-1)
by Marcelo Campos and Wojciech Samotij, published in _Combinatorica_ 46, article 24 (2026).

Hypergraphs are Mathlib's `Hypergraph`. A hypergraph is $r$-bounded if each of its edges has at
most $r$ vertices. The independent sets of a hypergraph $\mathcal{H}$ are the subsets of
$V(\mathcal{H})$ containing no edge of $\mathcal{H}$, and $\mathcal{I}(\mathcal{H})$ is the family
of independent sets. The first theorem below provides a family
$\mathcal{S} \subseteq 2^{V(\mathcal{H})}$ of *fingerprints* and maps
$f \colon \mathcal{I}(\mathcal{H}) \to \mathcal{S}$ and
$g \colon \mathcal{S} \to 2^{V(\mathcal{H})}$ with $f(I) \subseteq I \subseteq g(f(I))$ for every
$I \in \mathcal{I}(\mathcal{H})$. The sets $g(S)$ are the *containers*.

## Results

**Theorem 1** (`Hypergraph.exists_fingerprints_containers_cover`). Let $\mathcal{H}$ be an
$r$-bounded hypergraph with a finite vertex set $V$, where $r \ge 2$ and
$\left\lvert V\right\rvert \ge 2$, and let $0 < q < \delta < 1/2$. Then there are fingerprints and
containers such that every $S \in \mathcal{S}$ has at most
$2^{14} q \log \left\lvert V\right\rvert \log r \left\lvert V\right\rvert / \delta$ elements, and,
writing $C = g(S)$, there is a hypergraph $\mathcal{G}$ on $C$, all of whose edges are nonempty,
that covers $\mathcal{H}[C]$ and satisfies

$$w_q(\mathcal{G}) \le \delta q \left\lvert C\right\rvert$$

where $\mathcal{H}[C]$ consists of the edges of $\mathcal{H}$ contained in $C$, $\mathcal{G}$ covers
$\mathcal{H}[C]$ if every edge of $\mathcal{H}[C]$ contains an edge of $\mathcal{G}$, and
$w_q(\mathcal{G}) = \sum_{e \in E(\mathcal{G})} q^{\left\lvert e\right\rvert}$ is the $q$-weight of
$\mathcal{G}$.

This is Theorem 1.1 of Campos and Cheng with a larger constant and the additional hypotheses
$r \ge 2$ and $\left\lvert V\right\rvert \ge 2$.

**Theorem 2** (`Hypergraph.finsum_prob_indep_le_exp`). Let $\mathcal{H}$ be an $r$-bounded
hypergraph with a finite vertex set $V$, where $r \ge 2$ and $\left\lvert V\right\rvert \ge 2$, and
let $0 < q < \delta < 1/2$ and $p \le 1$. If

$$p \ge \frac{2^{17} \log(1/\delta) \log \left\lvert V\right\rvert \log r \cdot q}{\delta}$$

and every hypergraph $\mathcal{G}$ on a subset of $V$ with nonempty edges that covers $\mathcal{H}$
satisfies $w_q(\mathcal{G}) \ge 4 \delta q \left\lvert V\right\rvert$, then

$$\mathbb{P}\bigl(V_p \in \mathcal{I}(\mathcal{H})\bigr) \le \exp(-\delta p \left\lvert V\right\rvert)$$

where $V_p$ is the $p$-random subset of $V$.

This is Theorem 1.2 of Campos and Cheng with a larger constant and the additional hypotheses
$r \ge 2$, $\left\lvert V\right\rvert \ge 2$ and $p \le 1$.

[Solution.lean](HypergraphContainersPalomar/Solution.lean) proves each statement of
[Challenge.lean](HypergraphContainersPalomar/Challenge.lean), which uses the library names with a
prime, by the corresponding library theorem. These statements use Mathlib's `Hypergraph` API and
six definitions of `Challenge.lean`: `Hypergraph.IsBounded` for $r$-bounded hypergraphs,
`Hypergraph.IsIndep` and `Hypergraph.indepSets` for independent sets and the family
$\mathcal{I}(\mathcal{H})$, `Hypergraph.induce` for $\mathcal{H}[C]$, `Hypergraph.Covers` for
covers, and `Hypergraph.weight` for the $q$-weight. The probability in Theorem 2 is written out. The
hypothesis `2 ≤ V(ℋ).ncard` states both that the vertex set is finite and that it has at least two
elements, since `Set.ncard` is $0$ on infinite sets. In Theorem 1, `f` and `g` are maps from the
subtype of independent sets to the subtype of $\mathcal{S}$ and from the subtype of $\mathcal{S}$ to
the subtype of `𝒫 V(ℋ)`.

## Files

| Files in `HypergraphContainers/` | Contents |
| --- | --- |
| `Analysis/Convex/SpecificFunctions/Basic.lean` | A comparison of logarithms of $1 - p$ and $1 - \delta$ from Bernoulli's inequality |
| `Probability/Distributions/` | The $p$-random subset of a set: explicit sums, restriction, conditioning, Harris' inequality and Proposition 2.2 of Campos and Samotij |
| `Hypergraph/Basic.lean`, `Hypergraph/Weight.lean`, `Hypergraph/Degree.lean`, `Hypergraph/Fragment.lean` | Independent sets, covers, induced subhypergraphs, weights, degrees and minimal fragments |
| `Hypergraph/RandomSet.lean` | The probability that the $p$-random subset of the vertices is independent |
| `Hypergraph/Image.lean` | Images of hypergraphs under injective maps, and the hypergraph on the subtype of vertices |
| `Container/Basic.lean` | Fingerprints and containers, and their transfer along injective maps |
| `Interpolating/Algorithm.lean`, `Interpolating.lean` | The interpolating container lemma of Campos and Samotij |
| `CoverFromInterpolating.lean` | Containers with covers by edges of at least two vertices, derived from the interpolating ones |
| `Sprinkle/`, `Cover.lean` | Theorems 1 and 2 |

The project depends on Mathlib alone. The internal results are stated for hypergraphs on a countable
type and transferred to arbitrary types through the hypergraph on the subtype of vertices.

[formalization.yaml](formalization.yaml) records the sources, the differences from them, the scope,
and the use of AI coding agents.

## Verification

`Challenge.lean` imports only the Mathlib modules `Mathlib.Analysis.SpecialFunctions.Log.Basic` and
`Mathlib.Combinatorics.Hypergraph.Basic`. It defines `Hypergraph.IsBounded`, `Hypergraph.IsIndep`,
`Hypergraph.indepSets`, `Hypergraph.induce`, `Hypergraph.Covers` and `Hypergraph.weight` as the
library definitions of the same names, which `Solution.lean` imports, and states Theorems 1 and 2 as
`exists_fingerprints_containers_cover'` and `finsum_prob_indep_le_exp'` with `sorry`.
`comparator.json` names these two theorems, `HypergraphContainersPalomar.Challenge` and
`HypergraphContainersPalomar.Solution` as the modules to compare, and `propext`, `Classical.choice`
and `Quot.sound` as the permitted axioms. The two modules sit in `HypergraphContainersPalomar/`
rather than at the root, so that they do not clash with the `Challenge` and `Solution` modules of
other Palomar submissions.

## Build

The Lean and Mathlib versions are pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The default build includes the library and the solution. `lake build Challenge` builds the
statements, with the expected `sorry` warnings.

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.
