# Hypergraph container lemmas

Lean 4 formalization of Theorems A and E of
[*Towards an optimal hypergraph container lemma*](https://link.springer.com/article/10.1007/s00493-026-00214-1)
by Marcelo Campos and Wojciech Samotij, published in _Combinatorica_ 46, article 24 (2026), and of
the two theorems of *A hypergraph container lemma with logarithmic dependence on the uniformity* by
Marcelo Campos and Xinbu Cheng, a note that is not publicly available. The note attributes its
argument to Marcelo Campos.

Hypergraphs are Mathlib's `Hypergraph`. The independent sets of a hypergraph $H$ are the subsets of
$V(H)$ containing no edge of $H$, and $\mathcal{I}(H)$ is the family of independent sets. Each
theorem below provides a family $\mathcal{S}$ of *fingerprints* and maps $g$ and $f$ with
$g(I) \in \mathcal{S}$ and $g(I) \subseteq I \subseteq f(g(I))$ for every $I \in \mathcal{I}(H)$.
The sets $f(S)$ are the *containers*.

## Results

**Theorem 1** (`Hypergraph.exists_fingerprints_containers_interpolating`). Let $H$ be a hypergraph
with a finite vertex set $V$ and let $0 < p \le \delta < 1$. Then there are fingerprints and
containers such that every $S \in \mathcal{S}$ satisfies
$\delta \left\lvert S\right\rvert \le p \left\lvert V\right\rvert$, and, writing $C = f(S)$ and
$W = C \setminus S$, there is a hypergraph $G$ on $W$, all of whose edges have at least two
vertices, that covers $H[C]$ and satisfies

$$\mathbb{P}\bigl(L \subseteq W_p \mid W_p \in \mathcal{I}(G)\bigr) \ge
(1 - \delta)^{\left\lvert L\right\rvert} p^{\left\lvert L\right\rvert}
\quad \text{for every } L \in \mathcal{I}(G)$$

where $H[C]$ consists of the edges of $H$ contained in $C$, $G$ covers $H[C]$ if every edge of $H[C]$
contains an edge of $G$, and $W_p$ is the $p$-random subset of $W$.

This is Theorem E of Campos and Samotij.

**Theorem 2** (`Hypergraph.exists_fingerprints_containers_cover_two_le`). Let $H$ be an $s$-uniform
hypergraph with a finite vertex set $V$ and let $0 < p \le 1 / (8 s^2)$. Then there are fingerprints
and containers such that every $S \in \mathcal{S}$ has at most $8 s^2 p \left\lvert V\right\rvert$
elements, and, writing $C = f(S)$, there is a hypergraph $G$ on $C$, all of whose edges have at
least two vertices, that covers $H[C]$ and satisfies

$$w_p(G) \le p \left\lvert C\right\rvert$$

where $w_p(G) = \sum_{e \in E(G)} p^{\left\lvert e\right\rvert}$ is the $p$-weight of $G$.

This is Theorem A of Campos and Samotij. It is derived from Theorem 1 as in Section 5.3 of their
paper.

**Theorem 3** (`Hypergraph.exists_fingerprints_containers_cover`). Let $H$ be an $r$-uniform
hypergraph with a finite vertex set $V$ and let $0 < q < \delta < 1/2$. Then there are fingerprints
and containers such that every $S \in \mathcal{S}$ has at most
$5000 q (1 + \log \left\lvert V\right\rvert)(1 + \log r) \left\lvert V\right\rvert / \delta$
elements, and, writing $C = f(S)$, there is a hypergraph $G$ on $C$, all of whose edges are
nonempty, that covers $H[C]$ and satisfies

$$w_q(G) \le \delta q \left\lvert C\right\rvert.$$

This is a version of Theorem 1.1 of the note of Campos and Cheng, derived from Theorem 1.

**Theorem 4** (`Hypergraph.finsum_prob_indep_le_exp`). Let $H$ be a hypergraph with a finite vertex
set $V$, all of whose edges have at most $r$ vertices, and let $0 < p < 1$ and
$0 < q < \delta < 1/2$. If
$10000 q (1 + \log \left\lvert V\right\rvert)^2 (1 + \log r) \le p \delta^2$ and every hypergraph
$G$ on a subset of $V$ with nonempty edges that covers $H$ satisfies
$w_q(G) \ge 2 \delta q \left\lvert V\right\rvert$, then

$$\mathbb{P}\bigl(V_p \in \mathcal{I}(H)\bigr) \le \exp(-\delta p \left\lvert V\right\rvert / 2)$$

where $V_p$ is the $p$-random subset of $V$.

This is a version of Theorem 1.2 of the note of Campos and Cheng.

[Solution.lean](HypergraphContainersPalomar/Solution.lean) proves each statement of
[Challenge.lean](HypergraphContainersPalomar/Challenge.lean), which uses the library names with a
prime, by the corresponding library theorem. These statements use Mathlib's `Hypergraph` API alone,
with independence, covers, weights and probabilities written out.

## Files

| Files in `HypergraphContainers/` | Contents |
| --- | --- |
| `Analysis/Convex/SpecificFunctions/Basic.lean` | A comparison of powers of $1 - p$ and $1 - \delta$ from Bernoulli's inequality |
| `MeasureTheory/`, `Probability/` | The $p$-random subset of a set: independence, explicit sums, conditioning and Harris' inequality |
| `Hypergraph/Basic.lean`, `Hypergraph/Weight.lean`, `Hypergraph/Degree.lean`, `Hypergraph/Fragment.lean` | Independent sets, covers, induced subhypergraphs, weights, degrees and minimal fragments |
| `Hypergraph/RandomSet.lean` | The probability that the $p$-random subset of the vertices is independent |
| `Hypergraph/Image.lean` | Images of hypergraphs under injective maps, and the hypergraph on the subtype of vertices |
| `Container/Basic.lean` | Fingerprints and containers, and their transfer along injective maps |
| `Interpolating/Algorithm.lean`, `Interpolating.lean` | Theorem 1 |
| `CoverFromInterpolating.lean` | Theorem 2 |
| `Sprinkle/`, `Cover.lean` | Theorems 3 and 4 |
| `Packaged.lean` | The packaged container theorem, derived from Theorem 3 |

The project depends on Mathlib alone. The internal results are stated for hypergraphs on a countable
type and transferred to arbitrary types through the hypergraph on the subtype of vertices.

[formalization.yaml](formalization.yaml) records the sources, the differences from them, the scope,
and the use of AI coding agents.

## Verification

`Challenge.lean` imports only the Mathlib modules `Mathlib.Analysis.SpecialFunctions.Log.Basic` and
`Mathlib.Combinatorics.Hypergraph.Basic`. It states Theorems 1 to 4 as `exists_fingerprints_containers_interpolating'`,
`exists_fingerprints_containers_cover_two_le'`, `exists_fingerprints_containers_cover'` and
`finsum_prob_indep_le_exp'` with `sorry`. `comparator.json` names these four theorems,
`HypergraphContainersPalomar.Challenge` and `HypergraphContainersPalomar.Solution` as the modules to
compare, and `propext`, `Classical.choice` and `Quot.sound` as the permitted axioms. The two modules
sit in `HypergraphContainersPalomar/` rather than at the root, so that they do not clash with the
`Challenge` and `Solution` modules of other Palomar submissions.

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
