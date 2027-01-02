# What carries over from histograms to splines

*Written by an AI agent. Quick audit, 2 January 2027. No human has read this.*

Marks: **Lean** = exists in `oracle/lean`. **Derived** = short argument given here, not refereed. **Heuristic** = scaling argument only. **Simulation** = own small run, code in `transfer/`.

## Setting and constants

Order s (degree s-1), squared L2 loss, fits are L2 projections of the empirical measure. (a) = discontinuous pieces, (b) = splines in C^{s-2} with simple knots. Write D = f^(s).

| | general s | s=1 |
|:--|:--|:--|
| Natural length | (f/(n D²))^{1/(2s+1)} | (f/(n f'²))^{1/3} |
| θ_s | (D²/f)^{1/(2s+1)} | (f'²/f)^{1/3} |
| J_s = ∫θ_s f | ∫(f^s\|D\|)^{2/(2s+1)} | ∫(f\|f'\|)^{2/3} |
| Rate | n^{-2s/(2s+1)} | n^{-2/3} |
| Bias of a cell of h natural lengths, (a) | c_s h^{2s+1}, c_s=(s!)²/((2s)!(2s+1)!) | h³/12 |
| The same, (b), equal knots | C_s h^{2s+1}, C_s=\|B_2s\|/(2s)! | h³/12 |
| Noise per cell | s in (a), 1 in (b) | 1 |
| Fixed-knot constant | (2s+1)/(2s) · d^{2s/(2s+1)}(2s c)^{1/(2s+1)}, (d,c)=(s,c_s) or (1,C_s) | 0.8255 |

Numbers (`transfer/const.py`):

| s | 1/c_s | 1/C_s | constant (a) | constant (b) | best cell (a) | best cell (b) | hindsight, (a) |
|--:|--:|--:|--:|--:|--:|--:|--:|
| 1 | 12 | 12 | 0.826 | 0.826 | 1.82 | 1.82 | 0.22 (project) |
| 2 | 720 | 720 | 0.770 | 0.442 | 3.25 | 2.83 | about 0.36 (Simulation) |
| 3 | 100800 | 30240 | 0.745 | 0.345 | 4.70 | 3.38 | about 0.42 (Simulation) |

**At s=2 continuity is free.** c_2=C_2: the best linear fits on equal cells to a parabola already meet at the knots. So matching halves the parameters at no bias.

**Smoothness against hindsight.** At s=3 the smooth spline with knots fixed before the data (0.345) beats the best discontinuous one chosen *after* the data (0.42). Hindsight in (a) gains a factor 3.75, 2.1, 1.8 for s=1,2,3.

**Too few or too many knots** (Derived). With x times the best number of fixed knots the leading loss is multiplied by (2s x + x^{-2s})/(2s+1). Half as many: 1.67 at s=1, 3.6 at s=2. Twice as many: 1.42 and 1.61. Too few knots hurts much more at higher order.

## The table

| Result for s=1 | (a) | (b) | What changes | Key step | Effort |
|:--|:--|:--|:--|:--|:--|
| Natural length, Theorem A | Yes | Yes | 1/3 → 1/(2s+1), f' → D | A change of units, no proof about bins | Remark |
| Theorem B, price to budget | Yes | Yes | Nothing | Duality for any loss and count | None, Lean as it stands |
| Lemma under Theorem C, best places | Yes | Yes | ρ_p ∝ θ_s f^{1/(1+p)} | Pointwise tangent line, θ is any function | Remark |
| Theorem C itself, as applied to free bins (p=5) | Doubtful for s≥2 | Open | Few knots: p=2s. Many free pieces: the power tail seems to go, see below | The hypothesis r^p(ψ-C)→c must be proved again, and it may be false | New idea |
| 2.1 Fixed knots, H^s | Yes | Yes (written in splines/notes, for continuous intensities) | Constants above | (a) cells add. (b) local splines need endpoint jets repaired at block ends | (a) short, (b) upper bound done, lower bound over *all* knot sets needs an argument |
| 2.1 Equal against free, J ≤ R^{1/(2s+1)} | Yes | Yes | Equality iff D² = a f | Hölder | Remark, already in splines/README |
| 2.2 Few knots | Yes | Yes | K^{2s}E L → c·(∫\|D\|^{2/(2s+1)})^{2s+1} | Loss ≥ bias, so the lower bound is pure approximation (Barrow-Smith 1978). Above, fixed knots with noise K/n = o(K^{-2s}) | Short proof, H^s in place of C^s needs a density argument |
| 3.1 Limit C_s J_s with hindsight | Yes | Likely | 0.22 → new constants | (a) subadditive by concatenation. (b) Joining blocks still works, since s knots that merge make a break. The lower bound breaks: loss is not the criterion minimised by the heights, and adding a break changes the fit nonlocally. Needs sup over knot sets of the added noise to be o(T) per block | (a) medium, (b) new idea |
| 3.1 Shares: noise 2/3, bias 1/3 | Yes | Yes, given 3.1 | Noise 2s/(2s+1), bias 1/(2s+1) | Loss = \|\|(I-P)f\|\|²+\|\|P noise\|\|² exactly, then envelope in the slope. Simulated bias shares 0.20 and 0.14 agree | Remark |
| 3.2 Worth in observations | Yes | Yes | Power (2s+1)/(2s). About 2.5 times n at s=2, against 7.3 | Arithmetic | Remark |
| 3.3 Number needed iff K/n^{1/3}→∞ | **In doubt for s≥2** | Open | See "How many pieces" | A cut is free only if s noise terms vanish at once | New idea |
| 3.4 List of allowed edges, excess r^{-1/2} | Same order | **Changes**: r^{-3/2} at s=2, r^{-2} at s≥3 | Lists cost much less in (b) | How the noise moves with a knot: as √δ when a jump moves. In (b) the noise term is an (s-1)-fold integral of Brownian motion, so it is C^{1,1/2-} at s=2 | Heuristic, short proof likely |
| 3.5 Information threshold | Yes | Yes | n^{1/3} → n^{1/(2s+1)} | Lower tail of \|\|P noise\|\|². In (a) one observation changes one cell (Lean lemma). In (b) this bounded difference fails, use chi-square tails and a union bound | Short proof |
| Few nats, √(8/9 C_fix J₁ν) | Yes | Yes | 8/9 → 8s(1-τ_s)/(2s+1) in (b) | Variance that a shift of the grid frees, τ_s below | Medium |
| Runs: threshold | Yes | Yes | n^{1/(2s+1)} | Follows from information plus cost of describing a run | Short proof |
| Trees, split menus | Yes, with polynomials in the leaves | **Dead** | s coefficients per split | Loss adds over leaves. A spline space on a tree has no such sum | (a) short to medium |
| 4.1 Use the sample twice | Yes | Yes | Nothing | Triangle inequality for projections onto any list of spaces | Remark |
| 4.2 Spline pilot by cross-validation | Yes, but circular | Yes, but circular | Pilot order s+1, loss o(n^{-2s/(2s+1)}) on H^s | Bias o(q^{-2s}), noise q/n, `cv_risk` | Short proof, little value |
| Shifted pilot f+100 | Yes | Yes | f + any polynomial of degree ≤ s-1 | p lies in every space, so ⟨fit,p⟩ is the same for all | Remark |
| 4.3 No uniform rule | Yes | Likely | Waves of height \|D\|ℓ^s | Two-point test, needs the oracles at the two densities to differ | Short once 3.1 is there |
| 4.4 Factor five | **No**, tends to 1 | New number | | 5 comes from cyclic symmetry of zeros of the bridge. In (a), s≥2, no free cut exists, with probability→1 | Dead end |
| 5.1 Least width | Yes | Likely | Rate n^{-2s/(2s+1)} | Score is additive in (a). In (b) dropping the matching only helps the score, gluing costs O(1) a block. The step from score to loss is by tilting | (a) medium, (b) hard |
| 5.2 Critical price | Yes | **Changes** | See below | Count the knots that a noise bump needs | (a) medium, (b) new |
| 5.3 CART | Yes | No | Same double logarithm | Scales near an end still give about log M draws | (a) medium |
| 5.5 Taut string | No | Changes to trend filtering | See below | Local monotone fit → local convex fit, s=2 | New idea |
| 6.1 AIC in likelihood | No | No | | The likelihood fit is no longer the count ratio, nor a projection | Dead end |
| 6.2 Cross-validation in squared error | Yes | Yes | Share changes little | See below | (b) medium |
| 6.3 Factor four | Only s odd | No | See "parity" | Does the best approximation jump at its cut? | Short proof |
| 7 Number of bins n^{2/3}, Borel law, normal limit √n, birthdays | No | No | | All rest on zeros of a bridge, one condition per cut | Dead end |
| 8.1 Rough densities | Yes in spirit | Same | Threshold 2/3 → 2/(2s+1). f\|f'\| = ½\|(f²)'\| has no analogue, f² must be replaced | Local functional Σ_I ((mass_I/\|I\|)^{2s} E_I²)^{1/(2s+1)}, E_I² = squared error of the best polynomial on I | Medium, new definitions |
| 8.2 Pruned tree | Yes | No | (log n/n)^{2s/(2s+1)}, price s times larger, Alpert wavelets for Haar | Chi-square with s terms per split, loss adds | Medium. Rates known for penalised piecewise polynomials (Sart 2021, Willett-Nowak 2007) |
| 8.3 Poles x^{-β} | Yes | Yes (rates) | J_s<∞ iff β<1/(2s+2). Above it the rate (1-2β)/(1-β) does not depend on s | Cells near the pole | Remark for the exponents, short proof |

## The pilot: circular, and provably so

**1. The loss condition is already circular.** Use-twice needs a pilot g with E||g-f||² = o(n^{-2s/(2s+1)}). Such a g beats the spline that is built from it, by a factor that tends to infinity. This is also so for s=1. There one wants a histogram for its own sake. A spline of order s has a weaker excuse, when the pilot is a spline of order s+1 on equal knots.

**2. Needing only the derivative does not help** (Derived). Let g be any pilot in H^s, from the same sample, and δ = ||g^(s)-f^(s)||. Let P_K project onto order-s splines on K equal cells and put h = g + P_K(μ_n - g). Then

h - f = (I-P_K)(g-f) + P_K(μ_n-f), and the two parts are orthogonal, so

||h-f||² ≤ A K^{-2s} δ² + ||P_K(μ_n-f)||², the last with mean ≤ B K/n.

Take K = ε n^{1/(2s+1)}. If δ→0 in probability, n^{2s/(2s+1)}||h-f||² is at most about Bε. So **any pilot that finds D in L2, which is what knot placement needs, can be improved by one linear step to an estimator that beats every spline of order s**, hindsight included, as long as f is in H^s and C_s J_s>0. No sample splitting is used.

**3. What is still worth doing.**

* *Few knots.* If K/n^{1/(2s+1)}→0 is wanted, for a short description of f, the loss is about K^{-2s}, and a pilot with loss o(K^{-2s}) is enough. An ordinary equal-knot spline of the *same* order s does this. Not circular.
* *Fixed order as a constraint.* Then results are as for histograms.
* *Corrected later:* at a jump for s=1 and a kink for s=2 the best number of equal knots keeps the rate, see [Theorem 3](../knots.md#the-exception-a-knot-on-the-singular-point). The next item holds for a typical number.
* *f outside H^s*: jumps, kinks, poles. Equal knots then lose the rate, and so do equal-knot pilots. Loss with equal knots is n^{-1/2} at a jump and n^{-3/4} at a kink, against n^{-4/5} with free knots at s=2. At s=1 a kink costs no rate. So **free knots are worth more, in rate, as s grows**, and only for such f. The pilot must itself adapt in space (tree or wavelets).

The constant of knots fixed before the data needs only a consistent D. The plug-in in splines/notes/phorogram-plugin.md assumes one more derivative (only as sufficient). The penalised selection there attains it on H^s.

## Critical price per knot

Λ = 2 log(n^{-1/(2s+1)}/w), w the least knot distance. Scale: loss times (n/Λ)^{2s/(2s+1)}, E_s(c) = (2s+1)/(2s)·(2s c)^{1/(2s+1)} J_s.

**(a), price λ=qΛ per piece** (Derived, leading order). The largest of k chi-square variables with s degrees of freedom is still about 2 log k. Inside a piece a noise piece needs two cuts, next to a cut it needs one. So the thresholds stay at Λ/2 and Λ **per piece**, which is Λ/s per parameter. With u=(2q-1)^{1/(2s+1)} the limit is E_s(c_s)/(2s+1) times

* q^{2s/(2s+1)} for q>1,
* u^{2s} + 2s/u for ½<q<1.

**The jump is a factor 2s+1**: 3, 5, 7. (Bias:noise is 1:2s just below.)

**(b), price λ per simple knot** (Heuristic, upper bounds on the score). A bump with local support at scale w is a B-spline and needs s+1 knots. Fewer knots in a cluster only give a break in a derivative. Its noise is a smooth function of the place and gains no Λ.

* Inside a cell a bump pays below Λ/(s+1). Next to a knot, which can move, it needs s more, so it pays below Λ/s. At s=1 these are Λ/2 and Λ.
* But s+1 knots at one place also give a full break, which lowers the bias from C_s to c_s when s≥3. Comparing the two pure patterns (all knots single, all in clusters), clusters win below q* = 1/(s+1-(C_s/c_s)^{1/(2s)}). This is 1, **1/2**, 0.36, 0.28 for s=1,2,3,4. Mixed patterns might start to pay at a higher price for s≥3: open.
* For **s=2** the biases agree, so q*=1/2 per knot. The loss just below is that just above times 1+2s/((s+1)q*-1) = **9**. Full curve, in units of E_2/5: q^{4/5} above, e^{4/5}+4e^{-1/5} with e=3q-1 for 1/3<q<1/2. Escape to infinity at q≤1/3.
* Just above its critical price the continuous linear spline has 2^{-4/5}=0.57 of the loss of the discontinuous one.

Practical point: a trace penalty (2 per dimension, as S_V in splines/notes) is safe on a short list of grids, not for a free search over knots. With w=n^{-1/2} and s=2, Λ/2 = 0.3 log n, below BIC's log n. It exceeds 2 only from n of about 800 on.

## How many pieces does the best fit have?

In (a) a cut at y adds s noise terms: the residual bridge at y and its first s-1 iterated integrals. For s=1 the bridge alone must vanish, and its zeros cluster. This gives n^{2/3} bins, the Borel law and the tail r^{-5}. For s≥2 the vector (bridge, integrals) does not return to 0. Scaling: the chance of a useful short piece of length x next to a cut is about x^{(s-1)/2}, summable over dyadic x (Heuristic).

So the power law goes for s≥2. The scaling argument even suggests a **finite number of pieces per natural length**, O(n^{1/(2s+1)}) in all, and a finite budget that already reaches C_s J_s. The simulation supports the first statement, not clearly the second.

Simulation (`transfer/hind.c`, exact dynamic program for the local model on a grid). Pieces per natural length of the best fit:

| Mesh | 0.08 | 0.04 | 0.02 | 0.01 | 0.005 | 0.0025 |
|:--|--:|--:|--:|--:|--:|--:|
| s=1 (length 60, 40 paths) | 1.57 | 1.80 | 2.08 | 2.35 | 2.78 | |
| s=2 (length 40, 400 to 60 paths) | | 0.534 | 0.555 | 0.573 | 0.597 | 0.618 |
| s=3 (length 60, 40 paths) | 0.296 | 0.303 | 0.302 | 0.309 | 0.318 | |

At s=1 the steps grow, as a power law must. At s=2 each halving of the mesh adds about 0.02 and the steps do **not** shrink. My scaling argument says they should shrink by √2 each time. So at s=2 a logarithm, n^{1/5} log n pieces, is possible. The loss hardly depends on the mesh: 0.367, 0.366, 0.365, 0.365 (standard errors 0.006 to 0.008), then 0.386 (0.017).

In (b) one added knot has one noise term and one free parameter, so it can be free of noise. Whether knots then pile up near each other is a question about a branching process that I did not settle. Exact dynamic programming is not available for (b).

## Parity: fitted knots with their number fixed

(Derived.) At the best cut c of an approximation by K free pieces, (f-p₋)² = (f-p₊)². If D>0, f-p has exactly s sign changes in each cell, so its signs at the two sides of c are + and (-1)^s. Hence

* **s even**: p₋(c)=p₊(c). The best discontinuous approximation is continuous. The score is smooth in the cut up to order 1/n, cuts have error n^{-1/2}, and the extra loss is of order 1/n.
* **s odd**: it jumps, by twice the residual. Noise √(u/n) against u² gives errors n^{-1/3}, extra loss n^{-2/3} and the factor four of Theorem 6.3.

For (b) with s≥2 the knots are regular parameters whenever they are distinct: errors n^{-1/2}, and a fitted knot costs about one more parameter. So counting parameters, wrong for histograms, is right to order 1/n for smooth splines with a *fixed* number of knots. It is wrong again when the number grows, by the previous section.

## Equal knots: hindsight, cross-validation

Squared error. Let τ_s be the limit of tr(P_m P_m')/rank for two grids with unrelated phases. Loss noise left after removing what grids share has variance 2m(1-τ_s)∫f²/n², and the linear term of the score has variance 4·bias·(∫f D²/∫D²)/n with bias = m/(2sn) at the best m. So the share of cross-validation is

**-(1 + u_s/(s(1-τ_s)))^{-1/2}**, u_s = ∫f D²/(∫D²∫f²).

At s=1, τ=2/3 and this is the project's -(1+3u)^{-1/2}. For (b), τ_s = ∫₀¹ Σ_k(x+k)^{-4s} / (Σ_k(x+k)^{-2s})² dx. The same τ gives 8/9 = 4·(1-τ)·(2/3) in the law for few nats, a second check.

| s | τ (a) | τ (b) | share at u=1, (a) | share at u=1, (b) |
|--:|--:|--:|--:|--:|
| 1 | 0.667 | 0.667 | -0.500 | -0.500 |
| 2 | 0.705 | 0.874 | -0.609 | -0.448 |
| 3 | 0.715 | 0.918 | -0.679 | -0.444 |
| ∞ | | s(1-τ)→1/4 | | -1/√5 = -0.447 |

So for smooth splines cross-validation loses about 45 percent of what hindsight gains, at every order s≥2. The gain is a share of order √(log n)·n^{-1/(2(2s+1))} of the loss: n^{-1/10} at s=2, so second order matters even more. Derived from variances only. The Lean proof goes through bin overlaps and would have to be redone with B-spline kernels, which decay exponentially.

The rule "take the m closest to a smoother pilot" also carries over, and is circular as above.

## Taut string

* *Object.* For s=2 it is the penalty TV(s'): locally adaptive regression splines (Mammen and van de Geer 1997), on a grid trend filtering (Kim et al. 2009, Tibshirani 2014). Its solution is a continuous linear spline.
* *Survives.* The penalty does not see convex stretches, so inside one the fit is locally a convex density estimate (limit at a point: Groeneboom, Jongbloed and Wellner 2001). Condition on the tube: n^{2s/(2s+1)}ε→∞ (Heuristic), which is n^{2/3} at s=1.
* *Breaks.* At s=1 the string between two contacts is exactly the convex minorant up to a shift, and its global loss is known through Chernoff's law. At s=2 there is no such exact reduction, and the limit of the *global* L2 loss of the convex estimator is not known to me. Refitting heights on the chosen knots is no longer local.
* *So* the constant G_2 J_2 is a good conjecture, with G_2 the second moment of the limit of Groeneboom et al. It can be simulated. A proof is a project of its own.

## Lean

Checked by reading statements, no builds.

**Reusable as stated**

| Library | Why |
|:--|:--|
| `Budget/Duality.lean`: `three_prices`, `smaller_budget`, `budget_of_prices`, `bestPrice_of_smooth` | Any index set, any real loss and count, any filter |
| `GeneralPilot/CV.lean`: `cv_risk`, `exists_cv_index`, with `Selection.lean` | Any finite list of kernels with `GoodKernel A D`. Needs `H1Density f` only, and H^s is inside. Error C·card/n, fine for every s |
| `GeneralPilot/Series.lean`, `Legendre.lean` | Any continuous orthonormal system, Legendre polynomials on [0,1]. Gives the noise of (a) |
| `GeneralPilot/Basic.lean`, `Compact.lean`: `sqDist`, `sqrt_sqDist_tri`, `gap_le` | L2 geometry |
| `splines/lean/Oracle.lean`: `fit_iff`, `risk_oracle`, `noise_bound`. `Phorograms.lean`: `selected_risk` | Hilbert space, any convex set or finite orthonormal system |
| `Information/KL.lean`: `entropy_test` | Any two measures |

**Small edits (exponent or definition fixed)**

| Library | What is hard-coded |
|:--|:--|
| `OneFormula/Basic.lean` | Not general: `theta`, `unitOf` have f'² and 1/3, and the hypothesis is `H1Density`. The proof is a split into D=0 and D≠0, so it goes through with θ_s |
| `EdgePlaces/Power.lean`, `Ends*.lean` | `theta` with f' and 1/3, `EndLaw.below` has r^{-2} (should be r^{-2s}). `tangent` and `real_split` are general |
| `Survey/Attainment.lean`: `use_twice`, `attain`, and `ClassRule/Basic.lean` | `loss f (hist X B)` and n^{2/3}. The proof is the triangle inequality. Best restated once in a Hilbert space for an indexed family of points |
| `PseudoRegular/BudgetCases.lean`: `count_budget` | `Bins` and n^{1/3}, a thin layer over `budget_of_prices` |

**Depends on a bin's fit being one number**: `BrownianC`, `SharpRisk` (increment squared over length), `Information` apart from `KL` (clipped cell sums), `Penalised`, `WidthPower`, `PriceSides`, `HaarRisk`, `FlatPrice`, `PrunedTree` (Haar coefficients), `RegularSecond` (bin overlaps), `FactorFour`. For (a) the designs can be copied with a vector of s numbers per cell. For (b) they cannot.
**Depends on zeros of a bridge**: `GridCounts`, `SharpCount`, `BorelCounts`, `CountClt`, `WeakTrend`. **Depends on monotone fits**: `TautString`, `String*`. Nothing to reuse for s≥2.

## Five transfers most worth doing

1. **Circularity lemma and the few-knot theorem together.** They settle what oracle placement is for. Short proofs. One Hilbert-space `use_twice` in Lean serves both chapters.
2. **Critical price per knot for continuous linear splines**: Λ/2 and the factor 9, with (a) and its factor 2s+1 as the warm-up. Test first by simulation.
3. **How many pieces at the optimum for s≥2**: about n^{1/(2s+1)}, perhaps with a logarithm at s=2, against n^{2/3}. Start with (a), s=2.
4. **Cross-validation share** with τ_s. Explicit, checkable by simulation in an hour, and recovers two known constants at s=1.
5. **Parity of fitted knots.** Short, surprising, and it says when counting parameters is right.

Next in line: rates at jumps, kinks and poles as the honest case for free knots, and hindsight constant for (a).

## What I did not do

No literature search for these statements beyond what the repository cites. Several are probably known in part, above all parity (splines with free knots, regression with break points) and the rates for (a). Nothing marked Derived or Heuristic has been checked by a second reader. The critical prices were not simulated.
