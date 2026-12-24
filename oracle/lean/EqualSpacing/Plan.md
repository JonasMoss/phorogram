# Plan: equal spacing is best (geometric number of steps)

Target: Theorem 1 and Proposition 2 of `oracle/notes/equal-spacing.md`. The first
estimate was 700 to 900 lines. The numbers below are the actual ones.

| File | Content | Lines |
|---|---|---|
| `Basic` | the walk, `meanMax`, `meanSwept` | 48 |
| `Cyclic` | Lemma 1: squares, and concavity of 1/(1+e^{-x}) | 82 |
| `Plancherel` | ∫ f g = ∫ Re f̂ conj ĝ on L¹ ∩ L², transform after a normal step | 142 |
| `Hit` | u_m(x), the chance to visit B within m steps, and h = Σ (1-q) q^m u_m | 258 |
| `Swept` | Proposition 2 | 184 |
| `Range` | the swept set of (0,L) for one path, and its mean | 199 |
| `Main` | L → ∞, Theorem 1 | 96 |

Choices.

* The gaps are a sequence g : ℕ → ℝ with period n. Sums over the n starting points can be shifted.
* h is not built as a monotone limit. u_m is the measure of a set of paths, and splitting off the
  first step gives u_{m+1} = 1 on B and u_{m+1} = K u_m (gaps shifted by one) off B. So h = 1 on B
  and h = q K h off B.
* Mathlib has Plancherel for L² (`Lp.inner_fourier_eq`), with the transform defined by extension.
  It equals the integral a.e. for functions in L¹ ∩ L², by testing against Schwartz functions.
* ∫ u_m = `meanSwept B` by Fubini. For B = (0,L) the swept set has length at most L + R, and at
  least L + min(R,L), where R is the range of the walk. The mean of R is 2 `meanMax` by symmetry.
