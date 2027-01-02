# The splines project: sceptical review

By an AI agent, 2 January 2027. Nothing in the repository was changed, and Lean was not built. Scripts are in
`review/` (`ratio.py`, `summary.py`, `byn.py`, `count.py`, `hind.py`, `check.py`, `restart.py`, `rounding.py`).

## Verdict

The formulas are right. The chapter's present selling point, a rule that learns the knots, is its weakest part.
Write **one entry on the oracle for splines**, before and after the data, and a short section in the survey.
Six sections are the upper limit, and only the hindsight part is new work.

## 1. What holds up

| Claim | Check | Result |
|:--|:--|:--|
| C_s = 1/12, 1/720, 1/30240 | integrated the Bernoulli polynomials | right |
| a_f = (2s C_s f^(s)^2 / f)^(1/(2s+1)) | pointwise minimum by hand | right |
| ratio free/equal = int w^a f^(1-a), a = 1/(2s+1) | by hand (Hoelder), and against the survey: 0.724 for 6x(1-x), s=1, where the survey has 1.37/1.89 | right, in the limit |
| 3x^2, linear: a_f = 15^(-1/5) x^(-2/5), quantiles (j/m)^(5/3), ratio 5*3^(4/5)/13 = 0.926 | by hand, and exact finite-n risks: 0.940 at n=1000, 0.927 at 10^5 | right |
| 3x^2, histogram: equal bins; quadratic: one interval | by hand | right |
| Paired study | recomputed from `sliding_runs.csv`, 19,200 rows | every number checked agrees (0.768, 0.804, 0.956, 1.044, wins 75, 74, 22, mean losses 0.0470 and 0.0422) |
| Block study | recomputed from `block-draws.csv` | agrees |

I read the proofs of the risk limit and the plug-in theorem, and did not referee them line by line. I saw no error. They are
written by agents and are not in Lean. Lean has histograms, and general facts about projections. It has nothing about
C_s, the intensity or the ratio for s >= 2.

### Stated more strongly than the evidence, or misleading

1. **The plug-in theorem says nothing about real sample sizes** (`paper/article.tex:292`, rule at `:276`). The rule rounds *up* in each of
   B = n^(1/(2s+3)) blocks. The excess count, about B/2, vanishes relative to the total only like n^(-2/35) for s=2. `paper/study.tex:30-37` leaves the
   cause of the ratio 1.53 at n=10^5 open. Rounding explains most of it. With the *true* curvature and block heights in the rule, the paper's own formula gives 1.46, and 1.003
   without rounding (`5/rounding.py`). The cost of rounding was 1.06 to 1.46 from n=10^5 to 10^10, and below 1.05 only from about 10^11.
   Rounding the total once, as the sliding rule does, removes this.
2. **"22 of 96" is too kind** (`README.md:89`). By the paired Monte Carlo errors 64 settings are clear losses and 15 clear wins.
   Laws 12 and 13 give 14 of the 22 wins. On the other ten laws it is 8 of 80, and the irregular grid
   is 6.5 percent worse. `README.md:90` gives 0.768 and 0.804 without saying that law 13 makes the difference. The paper does say so (`study.tex:80`).
3. **The count rule is not a clear success either** (`notes/spline-study.md:106`, `paper/study.tex:116-121`). With equal spacing it beats CV in 74 settings,
   but its arithmetic mean loss is 0.0507 against 0.0422, and on law 13 it is 5 to 7 times worse for n >= 1000. The rule was also tuned on these draws, as the note says.
4. **"The achievable gain is small"** when w is close to f (`paper/study.tex:111-113`) is a statement about the limit. For Beta(4,8) the limit is 0.85, but the
   exact ratio of the best free to the best equal grid is 0.42 at n=100, 0.59 at 1000 and 0.69 at 10^4.
5. **The restriction to "fixed continuous intensities" is probably unnecessary** (`README.md:42`, `article.tex:63-65`, `notes/spline-knots.md:94`, `notes/ordinary-sobolev.md:42-46`).
   `spline-knots.md` itself proves the bound over all grids for s=1,2, which the other pages do not mention. For f in C^s and every s here is a sketch. Cut [0,1] into
   fixed blocks. Barrow and Smith's Theorem 2 (1978) bounds the bias in a block with M knots below by C_s (int |f^(s)|^(2a))^(2s+1) M^(-2s). Splines
   supported in the block bound the variance below by (min f)(M - const)/n. Minimize over M and refine the blocks. This gives the paper's
   constant. It needs a careful proof, and the source should be read again.
6. **Credit.** The knot density is from the 1990 Purdue thesis. The thesis has not been read, only the abstract and a report (`paper/prior-art.md:15`).
7. **Not reproducible here.** The generator of the 12 laws is outside the repository, so I cannot give their theoretical ratios.

## 2. Does uneven placement pay?

Limit of (best free)/(best equal), count optimized in both. In brackets the number of intervals at n=1000, free and equal.

| Density on [0,1] | s=1 | s=2 | s=3 |
|:--|:--|:--|:--|
| 3x^2 | 1.00 (13, 13) | 0.93 (3.9, 2.9) | exact fit |
| Beta(2,2) | 0.72 (14, 13) | 0.98 (4.0, 3.8) | exact fit |
| Beta(3,3) | 0.83 (16, 14) | 0.82 (6.2, 5.3) | 0.77 (3.9, 3.6) |
| Beta(4,8) | 0.85 (18, 22) | 0.85 (7.9, 8.0) | 0.77 (6.0, 6.2) |
| Beta(4,20) | 0.83 (19, 42) | 0.80 (8.5, 16) | 0.69 (6.7, 13) |
| N(.5,.15) | 0.89 (18, 19) | 0.92 (6.8, 6.9) | 0.93 (4.7, 4.8) |
| two equal peaks, sd .08 | 0.89 (26, 28) | 0.91 (11, 11) | 0.93 (7.6, 8.2) |
| .7 N(.3,.1) + .3 N(.75,.03) | 0.74 (28, 45) | 0.64 (13, 21) | 0.59 (9.9, 17) |
| .9 N(.5,.15) + .1 N(.5,.01) | 0.57 (22, 63) | 0.41 (9.3, 41) | 0.40 (7.4, 38) |
| .9 flat + .1 N(.5,.02) | 0.32 (5.6, 31) | 0.28 (3.5, 21) | 0.28 (3.3, 19) |
| .9 flat + .1 N(.5,.005) | 0.23 (7, 123) | 0.18 (4.1, 82) | 0.17 (3.8, 75) |

So 5 to 20 percent for densities with one scale, and a factor of 2 to 5 if a narrow peak sits on something wide. Higher s does not
help much in general. With a ratio of 0.9 equal spacing needs about 14 percent more data for s=2.

**How many knots?** n^(1/(2s+1)) int a_f intervals. For N(.5,.15) at n = 1000 and 10^5 that is 18 and 83 bins, 7 and 17 linear pieces, 5 and 9 quadratic pieces.

### Finite samples, linear splines

*Simulation.* Exact expected risks for the grids fixed before the data, and 40 samples for hindsight. Knots lie on a grid of 200 cells. The search is local, so
the free columns are upper bounds. For Beta(2,2), 12 further random starts changed the mean by about 1 percent or less.

| Density, n | free/equal, before the data (limit) | pieces, free | after/before, equal | after/before, free | pieces after |
|:--|--:|--:|--:|--:|--:|
| 3x^2, 1000 | 0.94 (0.93) | 4 | 0.80 | 0.67 | 7.6 |
| 3x^2, 10^4 | 0.92 (0.93) | 6 | 0.78 | 0.62 | 11 |
| Beta(2,2), 1000 | 0.99 (0.98) | 4 | 0.80 | 0.56 | 8.9 |
| Beta(2,2), 10^4 | 0.99 (0.98) | 6 | 0.82 | 0.56 | 13 |
| Beta(4,8), 1000 | 0.59 (0.85) | 6 | 0.79 | 0.73 | 12 |
| Beta(4,8), 10^4 | 0.69 (0.85) | 10 | 0.78 | 0.70 | 18 |
| .7/.3 peaks, 1000 | 0.68 (0.64) | 9 | 1.00 | 0.74 | 19 |
| .7/.3 peaks, 10^4 | 0.70 (0.64) | 16 | 0.83 | 0.53 | 30 |
| flat + N(.5,.02), 1000 | 0.28 (0.28) | 4 | 0.93 | 0.94 | 7.9 |
| flat + N(.5,.02), 10^4 | 0.40 (0.28) | 4 | 0.98 | 0.77 | 11 |

For the two densities with narrow peaks the grid of 200 cells is coarse at 10^4, so read those rows as rough.

The simulation error of the column after/before, free, is 0.03 to 0.12. A second run for Beta(2,2) gave 0.55 at 1000 and 0.71 at 10^4, so read it as 0.55 to 0.75.

### Why only 22 of 96?

Not because there is nothing to gain. The rule cannot see where the gain is.

* The pilot has round(n^(1/7)) base cells for linear splines: **2** up to n=500, 3 up to 5000, 4 at 10^4. Refinement is rare (on average 0.02 to 0.33 of the base cells). For
  quadratics it is 2 cells up to n=2000. Two or three noisy second derivatives cannot place knots.
* There are few knots: on average 2.9 to 9.6 linear pieces.
* So on ten of the laws the noise in the placement exceeds the gain, by 6.5 percent on average. On laws 12 and 13 it is the other way: law 13 reaches 0.09.
* Histograms have more bins and an easier derivative. There the irregular grid wins 65 of 96, and 12 of 12 at n=10^4.

**Would a hindsight oracle change the picture?** Yes, for placement. Beta(2,2) shows it best: placement before the data gains 1 percent,
and placement after the data about 30 percent over equal spacing with hindsight. So the value of free knots is then mostly hindsight, not the shape of a_f. But the
gain looks smaller than for histograms, where the limit is 0.22/0.83 = 0.27. The oracle uses about twice as many pieces as before the data (1.8 to 2.8 times). None of these are limits.
It says nothing in favour of the count pilot. That aims at a_f, the optimum *before* the data.

## 3. Core, stale, side topics

**Core:** the risk limit, the intensity, the ratio, one worked example. Sources: `ordinary-sobolev` section 2 and 3, `spline-knots` sections 1 and 2, `paper/theory.tex`, `prior-art`.

| Group | Notes | Advice |
|:--|:--|:--|
| Histograms, superseded by the oracle entries | `optimal-placement`, `histogram-pilot`, `irregular-knots`, `regular-oracle`, `literature-histograms`, `uniform-sampling`, the Lean pilot (split sample, H^2) | Link to `oracle-loss`, `attainment`, `regular`. Those have H^1, one sample and Lean |
| Tuning a histogram rule | `fancy-*`, `quarter-*`, `full-sample`, `histogram-audit`, `knot-regularization`, `second-order`, `stationary-points`, `local-knots`, `local-count-rule`, `discrete-shrinkage`, `unified-irregular` | Archive. Their target is 0.83, and a pilot with hindsight has 0.22 |
| The same theorem three times | `phorogram-plugin`, `sobolev-oracle`, `spline-knots` section 3, and `paper/learning.tex` | Keep one |
| Side topics | phorograms, their null spaces and recognition, `local-spline-families`, `fractional`, `smooth-`, `weighted-`, endpoint powers, unbounded support, `sobolev-adaptation` | Out of the chapter. One sentence: replace f^(s) by P(D)f |

`uniform-sampling` stays useful: it bounds the noise over all grids in a family. But it treats histograms only.

## 4. Proposed chapter

**Question: how many knots does an oracle for splines need, and what does it gain by seeing the data first?**

1. **The natural length for order s.** l = (f/(n f^(s)^2))^(1/(2s+1)). *Borrow* survey section 1. Only the exponent changes.
2. **Knots before the data.** The number, the places, the constant (2s+1)/(2s) (2s C_s)^(1/(2s+1)) = 0.826, 0.442, 0.345, in units of int |f^(s)|^(2/(2s+1)) f^(2s/(2s+1)).
   Pieces of 1.8, 2.8 and 3.4 natural lengths. *Borrow* the argument of Theorem 2.1. *New:* all grids for s >= 3 (above), and Lean.
3. **When is equal spacing enough?** The ratio, the table, exact finite-n values. *Borrow* `equal_free`.
4. **Knots after the data.** Equal spacing should gain nothing in the limit. Free knots: a constant for s=2, and the number of pieces. *New, and the heart of it.*
   The histogram proof adds up bins. Continuous splines do not split: each coefficient depends on all knots. Start with discontinuous lines, where
   the loss is a sum over pieces and a shortest path is exact. Then see what continuity changes.
5. **Matching it from the sample.** *Borrow* `attainment`: pick the spline closest to a pilot g. By the triangle inequality its root loss is at most that of the oracle plus 2||g-f||,
   for any class of spaces. The pilot needs a loss of o(n^(-2s/(2s+1))), for example a spline of one order higher with a CV count (to be proved). Say openly that such a pilot is then *better* than the spline.
   This replaces the count plug-in, its extra derivative and its rounding.
6. **Evidence and limits.** One fresh paired study with laws that are in the repository. The 96 settings in one paragraph, as a negative result.

**Leave out:** the side topics, the count rules, priced selection and trees.

**The simplest version.** Yes, one survey section is enough for sections 1 to 3: one formula, one table, one page, with one entry behind it. I would write that first. It needs no new theorem for s <= 2.
Open the longer chapter only if section 4 yields a constant below 0.442 for s=2 with a proof, or at least a stable simulation in the local model. Without it the chapter is a
1990 knot density with a good proof.
