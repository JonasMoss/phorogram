# Choosing the number of fitted bins with a corrected AIC

*Written by an AI agent. No human has read this. The [literature check](../../literature/bins-and-penalties.md#optimism-of-selected-cuts) could not open several of the closest papers, so nothing here is claimed to be new.*

## The answer

For each number of bins $k$, let the data place the cuts: take the histogram with $k$ bins that fits best, among all
with bins of width at least $w$. Then choose $k$. The fit improves with $k$ even when the density estimate gets worse, so
the training score needs a correction. AIC adds one that is right when the cuts are fixed in advance. Here they are
chosen from the same data, and the correction has to be larger.

Call the exact expected gap between test and training score the **perfect correction**. It is what AIC would add
if it knew how much each fit flatters itself. Adding it gives a generalized AIC. The benchmark is **hindsight**: look at the true loss
of every fit and take the best $k$.

* **The gap is larger than AIC assumes.** For a fixed $k$, and a smooth density whose best cuts are [unique and well determined](#a-fixed-number-of-bins), it is of order $n^{-2/3}$, not $\frac1n$. It is four times
  the extra loss caused by fitting, to first order. With fixed cuts it would be two times.
* **The perfect correction usually suffices.** With least squares its expected loss equals that of hindsight to first order, as long as
  $w$ is much larger than $n^{-2}$. At $n^{-2}$ and below it fails.
* **One sample is enough.** The simplest rule that works at every width is to take the fitted histogram closest to a
  smooth density estimate.
* **Likelihood is more forgiving** at very small widths, in the one density that has been worked out.
* **But hindsight over $k$ can itself be poor.** If $w$ is much smaller than $n^{-1/3}$, the best $k$ still loses to
  equal bins by a factor that tends to infinity. The correction repairs the choice of $k$. It cannot repair fits that chased noise.

So use a least width of order $n^{-1/3}$, and let equal bins compete with the fitted ones.

## Setting

Draw $X_1,\dots,X_n$ independently from a density $f$ on $[0,1]$. A histogram with bins $I$ has heights $N_I/(n|I|)$,
where $N_I$ is the number of observations in $I$. Cuts can be anywhere. For every $k$ with $kw\le1$ let
$\hat g_k$ be a histogram with $k$ bins of width at least $w$ whose training score is the least possible, up to a small tolerance.

Sections 1, 2, 3 and 5 use least squares. Lower scores are better.

| | Definition |
|:--|:--|
| Training score | $T_k=\int\hat g_k^2-\frac2n\sum_i\hat g_k(X_i)$ |
| Loss | $L_k=\int(\hat g_k-f)^2$ |
| Test score | $L_k-\int f^2$, the mean of the training score on fresh data |
| Perfect correction | $\Delta_k=\mathbb E\bigl[L_k-\int f^2-T_k\bigr]$ |
| AIC's correction | $\frac2n\sum_I\frac{N_I}{n\lvert I\rvert}\bigl(1-\frac{N_I}n\bigr)$, about $2k/n$ for equal bins. For cuts fixed in advance its mean is $1-\frac1n$ times $\Delta_k$ (Lean, [`aic_mean`](../lean/SmallClaims/FixedCuts.lean)) |

By definition $T_k+\Delta_k$ has the same mean as $L_k$, up to the constant $\int f^2$. The notes and the Lean files call the rule that minimizes it
*perfect CIC*, for cube root information criterion. A rule **matches hindsight** if
$$\frac{\mathbb E\,L_{\hat k}}{\mathbb E\min_kL_k}\longrightarrow1 .$$

Two classes of densities appear. **Smooth** means positive, not constant and $C^1$ on $[0,1]$. **Piecewise smooth** means positive, continuous, not constant
and $C^1$ up to the ends of finitely many pieces. The density $f(x)=\frac12+x$ is in both.

Two ranges of widths appear in many Lean theorems.

* **Many observations per bin:** $w\to0$ and $nw/\log n\to\infty$. An example is $w=n^{-\beta}$ with $0<\beta<1$.
* **Close pairs:** $n^\varepsilon\le n^2w\le n^{3/5-\varepsilon}$ for some $\varepsilon>0$ and all large $n$. An example is $w=n^{-\beta}$ with $\frac75<\beta<2$.

What lies between them, from about $n^{-7/5}$ up to a constant times $\log n/n$, and $n^2w\to\infty$ slower than every power of $n$, is not in Lean for these theorems.

The other symbols are in the [common table](../README.md#symbols).

## The rules compared

Least squares, except where noted.

| Rule for $k$ | Needs | Matches hindsight | Status |
|:--|:--|:--|:--|
| Perfect correction | $f$ | If $w\to0$ and $n^2w\to\infty$ | Lean in the two ranges above. Otherwise Paper, AI-refereed |
| [Closest to a spline](#one-score-for-every-width) | The sample | At every width | Lean |
| [Two halves](#two-halves) | The sample | If $n^{1/3}w$ tends to a positive constant | Lean |
| [Charge the shortest bins](#without-a-smooth-estimate) | The sample | If $n^2w\le n^{1/8}$ | Lean |
| [Hold-out](#without-a-smooth-estimate) | The sample | In the two ranges above | Lean |
| [Small validation set, full-sample fit](#without-a-smooth-estimate) | The sample | At every width | Paper, AI-refereed. The smallest widths need no validation set (Lean) |
| Likelihood, [corrected by a fitted line](#4-likelihood) | The sample, and that $f$ is linear | At $w=\frac1n$, cuts at observations, $f=\frac12+x$ | Lean |

AIC itself has the rate $n^{-2/3}$ if $w$ is of order $n^{-1/3}$ (Lean, [Theorem 1 on prices](width-and-price.md#results) at price 2). If $w$ is much smaller than that, but
much larger than $\log n/n$, its loss is of larger order than with a good price per bin (Lean, under the hypotheses of [Theorem 2 there](width-and-price.md#2-the-jump-at-the-critical-price)).

## 1. How large is the gap?

### A fixed number of bins

**Example.** Take $f(x)=\frac12+x$, two bins, and $w=\frac1{10}$. The best cut is $\frac12$, with loss $\frac1{48}\approx0.021$. The fitted cut misses it by order $n^{-1/3}$.

| Quantity | Leading term | Its value at $n=1000$ | Simulated at $n=1000$ |
|:--|--:|--:|--:|
| Extra loss from fitting | $0.42\,n^{-2/3}$ | $0.0042$ | $0.0055$ |
| Perfect correction | $1.67\,n^{-2/3}$ | $0.0167$ | $0.0187$ |
| Correction if the cut were fixed at $\frac12$ | $\frac{15}8n^{-1}$, exact (Lean, [`gap_value`](../lean/SmallClaims/FixedCuts.lean)) | $0.0019$ | |

(Simulation, [referee's run](../reviews/fixed-count-cic-referee.md).) AIC's correction is too small by a factor of about 10 here, and the factor grows like $n^{1/3}$. The ratio of the first two rows tends to four (Lean,
[`linear_cic`](../lean/HistogramAIC/Linear.lean), [`factor_four`](../lean/HistogramAIC/Linear.lean)). The number $0.42$ is from a
[simulation](../sim/cic/selection.txt). For $f(x)=0.2+1.6x$ the simulated ratio is $3.2$, $3.7$ and $3.9$ at $n=250$, $2000$ and $16000$
([table](../notes/count-optimism.md#4-computing-the-brownian-constant)).

**Theorem 1** (Lean, [`factor_four`](../lean/FactorFour/Main.lean), [proof](../notes/count-optimism.md#2-fixed-count-and-a-width-floor-with-slack)). *Fix $k\ge2$ and $w>0$. Let $f$ be positive and $C^1$ on $[0,1]$.
Suppose that the population loss over $k$-bin histograms has a unique minimum, with value $L_k^*$, all bins wider than $w$, and a
positive definite second derivative in the cuts. Let the score of the fit be within a deterministic $o(n^{-2/3})$ of the best, for every sample. Then for some $m>0$, the same for all such fits,*
$$n^{2/3}(\mathbb E L_k-L_k^*)\to m,\qquad n^{2/3}\Delta_k\to4m .$$

The constant $m$ is the mean of the limit law of $n^{2/3}(L_k-L_k^*)$ (Lean, [`square_law`](../lean/CutLaw/Main.lean), [statement](fixed-bins.md#1-the-regular-case)).

Measurable fits with any positive tolerance exist (Lean, [`exists_fits`](../lean/FactorFour/Exists.lean)). The conditions hold for $f(x)=1+a(2x-1)$ with $0<a<1$, every $k\ge2$ and every $w<\frac1k$. The best cuts are then equally spaced
and $L_k^*=\frac{a^2}{3k^2}$ (Lean, [`tilt_factor_four`](../lean/FactorFour/Example.lean)).

The same holds for likelihood (Lean, [`factor_four_log`](../lean/FactorFour/LikeMain.lean)), with these changes. The loss is $\mathrm{KL}(f\Vert\hat g_k)$, and the conditions are on its minimum. The fits are nearly best for the plain likelihood. Then they are mixed with a uniform density
of weight $\frac1n$, for both the training and the test score. Measurable fits exist again (Lean, [`exists_log_fits`](../lean/FactorFour/LikeExists.lean)).
The best cuts and $m$ differ from least squares. For $f=\frac12+x$ and two bins the conditions hold for every $w\le\frac9{20}$, and the best cut lies between $0.456$ and $0.458$ (Lean, [`line_factor_four_log`](../lean/FactorFour/LikeExample.lean)).
There $m=0.214$ in place of $0.418$ (Simulation, [referee's run](../reviews/fixed-count-cic-referee.md#findings)).

**Why four.** Near the best cut the score is Brownian motion minus a parabola. The noise has size $\sqrt u$ at distance $u$, so making
the parabola $a$ times steeper multiplies the expected maximum by $a^{-1/3}$. Differentiate at $a=1$: if the maximum is $M$ on average, the parabola has
cost $\frac13M$ there. So the training score improves by $M$ and the loss grows by $\frac13M$. The gap is $\frac43M$, which is four times the growth of the loss.
With fixed cuts only the heights are fitted, the two parts are equal, and the factor is exactly two for every $n$ (Lean, [`gap_fixed`](../lean/SmallClaims/FixedCuts.lean), least squares).

**The factor depends on the shape of the loss** (Lean for the Brownian limit, [`meanMax_scale`](../lean/HistogramAIC/PowerFactor.lean), [`power_factor`](../lean/HistogramAIC/PowerFactor.lean)). Let $M(a)$ be the expected maximum of two-sided Brownian motion minus $a|u|^p$, with $p>\frac12$. Scaling gives $M(a)=a^{-1/(2p-1)}M(1)$, so the same
argument gives the factor $2p$. In Lean it holds for every sequence of cuts whose score comes within a tolerance tending to zero of the maximum. For a fixed density this applies when $p>1$ (Paper, [AI-refereed](../reviews/fixed-count-cic-referee.md)), since the window around the best cut then holds more and more observations. A smooth density has $p=2$ and factor four. For samples Lean covers only the example above.

The case $p=1$ describes a jump that shrinks slowly as $n$ grows. Its factor is two, as in Ninomiya's AIC, which charges 6 per change point. At a jump of *fixed* size only finitely many observations lie in the window. The factor then depends
on the jump, and was 1.6 to 2.0 (Simulation, [table](../reviews/fixed-count-cic-referee.md#findings)).

### When the number of bins grows

* **Widths of order $n^{-1/3}$** (Lean, [`number_is_price`](../lean/NumberPrice/Main.lean), [`number_top`](../lean/NumberPrice/Main.lean)). Let $f$ be smooth, $n^{1/3}w\to c>0$ and $kw\to z\in(0,1]$, with scores within $o(\frac1{nw})$ of the best. Then $n^{2/3}\Delta_k$ has a finite limit
  ([proof](../notes/count-optimism.md#the-count-curve)). At $z=1$ the cuts can hardly move, and the limit is
  that of AIC's $2k/n$: $nw\,\Delta_k\to2$. With fewer bins the gap can be larger. For $f=\frac12+x$, $n=262144$, $w=\frac1{64}$ and 32 bins, it is 2.8 to 3.4 times $2k/n$, depending on
  how finely the cuts can move (Simulation, [text below the table](../notes/one-sample-cic.md#one-sample-simulation)).
* **Smaller widths** (Paper, [AI-refereed](../reviews/perfect-cic-referee.md)). Take $w=\frac1n$ and a piecewise smooth $f$. There is a critical number $k_*$, of order $n^{1/3}$ up to
  logarithms. For $k$ of this order but below $k_*$ the gap is negligible compared with the loss. From $k_*$ to $2k_*$ every further bin fits noise. Subtracting the two curves shows that it adds about $2t^2/n$ to the gap, where
  $(1+t)\log(1+t)-t=\frac23\log n$ ([count curve](../notes/fit-then-count.md#statement-and-consequences), (5) and (6)). AIC adds about $2/n$. At $n=10^6$ this formula has $t^2\approx46$.

## 2. When does the perfect correction match hindsight?

**Theorem 2.** *Choose $\hat k$ by the perfect correction among all $k$ with $kw\le1$.*

1. (Lean, [`perfect_dense`](../lean/ScanCount/Main.lean)) *Let $f$ be smooth, with many observations per bin. Let all scores be within a common $\tau\ge0$ of the best, with $n^{2/3}\tau\to0$ and $nw\tau\to0$. Then the rule matches hindsight.*
2. (Paper, AI-refereed) *Let $f$ be piecewise smooth, $n^{1/3}w\to0$, and let all scores be within $\frac1n$ of the best. Then the rule matches hindsight if and only if $n^2w\to\infty$.*
3. (Lean, [`perfect_short`](../lean/ShortBins/Main.lean)) *Let $f\in H^1[0,1]$ be positive and not uniform, and let $w$ be in the range of close pairs.
   Let all scores be within a common $o((n^2w)^{-2/3})$ of the best. Then the rule matches hindsight, and*
$$(n^2w)^{2/3}\,\mathbb E L_{\hat k}\to3^{-1/3}\int_0^1|f'|^{2/3},\qquad (n^2w)^{2/3}\,\mathbb E\min_kL_k\to3^{-1/3}\int_0^1|f'|^{2/3}.$$

Part 1 covers every $w\to0$ with $\liminf n^{1/3}w>0$. There $nw$ is at least a multiple of $n^{2/3}$, so $\tau=o(\frac1{nw})$ is enough (Lean, also as [`perfect_matches`](../lean/CountCurve/Main.lean)).

Parts 1 and 3 prove the "if" of part 2 in the two ranges, and a tolerance of $\frac1n$ is small enough in both. Part 1 needs $f$ to be $C^1$ on all of $[0,1]$. The "only if" is in Lean only for one density and $w\le\frac1{1000n^2}$, see below.

In parts 1 and 3 the fits and $\hat k$ must be measurable functions of the sample. For every $0<w\le1$ and every positive tolerance they exist
(Lean, [`exists_perfect`](../lean/CountCurve/Exists.lean)). The hypotheses of part 1 hold for $f=\frac12+x$ with $w=(n+1)^{-1/3}$ (Lean, [example](../lean/CountCurve/Check.lean)) and with $w=(n+1)^{-1/2}$ (Lean, [`linear_dense`](../lean/ScanCount/Example.lean)), and those of part 3 for the same $f$ and $w=(n+1)^{-3/2}$ (Lean, [`linear_short`](../lean/ShortBins/Example.lean)).

By part 2, $w=n^{-1.9}$ is enough, far below the typical distance $\frac1n$ between observations.

**Why it works.** The corrected score is the mean loss at $k$ plus the random error of the training score around its mean. That error is an average over many nearly independent stretches of
$[0,1]$, so it is small compared with the loss, for all $k$ at once.

**Why it fails at $n^{-2}$.** Now two observations can fall within $w$ of each other. This is rare, but a bin around them has an
enormous score. If it happens, the rule takes that fit, and the loss is so large that the rare event decides the mean. For $f=\frac12+x$, every $n\ge200$, every $w\le\frac1{1000n^2}$ and scores within $\frac1n$ of the best, the expected loss is
at least $\frac53$. Hindsight has at most $\frac1{12}$, so the factor is at least 20 (Lean, [`perfect_fails`](../lean/ClosePair/Main.lean), [`factor_twenty`](../lean/ClosePair/Main.lean)).
At $w=\frac1{100n^2}$ the factor is at least 19 (Paper, AI-refereed, [proof](../notes/count-optimism.md#a-width-where-perfect-cic-fails)).

*Proofs on paper:* part 1 for $\liminf n^{1/3}w>0$ [here](../notes/count-optimism.md#6-perfect-cic-over-all-feasible-counts), with the limit of the loss (for $n^{1/3}w\to c>0$ this limit is in Lean: it is the least limiting loss over all prices per bin, [`perfect_limit`](../lean/NumberPrice/Main.lean), [section 5](#5-when-is-hindsight-itself-poor)), and part 2 [down to about $\frac1n$](../notes/count-optimism.md#7-perfect-cic-below-the-cube-root-width), for [sparse counts](../notes/fit-then-count.md#6-sparse-counts-and-exceptional-clusters) and at the [threshold](../notes/count-optimism.md#8-the-threshold-for-perfect-cic). There are [referee reports](../reviews/perfect-cic-referee.md) for the first two. The reports on the last two were not kept.
*Ideas of the Lean proofs:* part 1 if [$\liminf n^{1/3}w>0$](../notes/count-optimism.md#how-the-lean-proof-of-the-ratio-differs) and [in general](../notes/count-optimism.md#how-the-lean-proof-differs-above-logarithmic-counts), and [part 3](../notes/count-optimism.md#how-the-lean-proof-differs-at-short-widths). At the other widths only the last step of part 2 is formalized (Lean, conditional on uniform bounds on the scores:
[`Row.oracle_limit`](../lean/HistogramAIC/FullRange.lean), [`Clusters.selected_mean`](../lean/HistogramAIC/Clusters.lean)).

**Slow in practice** (Simulation, [table](../notes/count-optimism.md#a-finite-sample-check)). For $f=\frac12+x$, $w=n^{-1/3}$ and cuts on a mesh of $w/4$, the rule with a
simulated perfect correction loses 51 percent to hindsight at $n=512$, 13 percent at $n=32768$ and 2 percent at $n=884736$.

**Near ties cost something.** If two candidates have the same bias, the random error decides.
In the example of section 1, compare the fitted cut with one fixed at $\frac12$, which is the best cut. Let $M$ be the maximum of $W(u)-\frac{u^2}4$, where $W$ is two-sided Brownian motion, and let $A$ be the event $M>\frac43\mathbb EM$.
The rule still takes the fitted cut with probability tending to $\Pr(A)$, which lies strictly between 0 and 1. Its extra loss times $n^{2/3}$ tends to $\frac13\mathbb E[M;A]>0$. For hindsight that limit is zero
(Lean, [`near_ties`](../lean/HistogramAIC/NearTies.lean); [proof on paper](../notes/count-optimism.md#what-perfect-cic-selects)).
Always fitting the cut gives $\frac13\mathbb EM$. The probability is about $0.25$, and the cost is about $0.45$ of the cost of always fitting (Simulation, [output](../sim/cic/selection.txt)). At $n=1000$ the share is $0.35$ (Simulation, [table](../reviews/fixed-count-cic-referee.md#findings)).
With one bin against two fitted bins, whose biases differ, the rule and hindsight have the same limit (Lean, [`perfect_cic`](../lean/HistogramAIC/Selection.lean)).

## 3. Can one sample estimate the correction?

Yes, in several ways.

### One score for every width

**Corollary 3** (of the [pilot bound](attainment.md#1-how-accurate-must-the-pilot-be) and the [rate of hindsight](oracle-loss.md#1-the-least-loss). Lean, [`spline_count`](../lean/BinNumber/Main.lean); [proof on paper](../notes/count-optimism.md#10-one-feasible-score-for-every-width)).
*Let $f\in H^1[0,1]$ be any density except the uniform one. Let $0<w\le1$ depend on $n$ in any way. Compute a linear spline $q$ from the whole sample, with the
number of pieces chosen by [cross-validation](attainment.md#2-one-pilot-for-many-partition-classes). Choose the $k$ that minimizes $\int(\hat g_k-q)^2$. This rule matches hindsight.*

The tolerance of the fits plays no role. The fitted cuts and the choice of $k$ must be measurable functions of the sample. Such fits exist for every positive tolerance (Lean, [`exists_fits`](../lean/BinNumber/Main.lean)).

This is a corrected training score. Up to a constant the distance equals $T_k+2\int\hat g_k\,(dP_n-q\,dx)$, with $P_n$ the empirical distribution (Lean, [`distance_eq`](../lean/BinNumber/Main.lean)). The last term is the actual gap for this sample, with $q$ in place of $f$.
Because it targets the actual gap and not its mean, the rule also works below $n^{-2}$, where the perfect correction fails.

*Proof.* Replacing $f$ by $q$ changes every distance $\sqrt{L_k}$ by at most $e=\sqrt{\int(q-f)^2}$. So the chosen fit has $\sqrt{L_{\hat k}}\le\min_k\sqrt{L_k}+2e$, on every sample and
for any list of candidates. The spline has $\mathbb E\,e^2=o(n^{-2/3})$ (Lean, [`risk`](../lean/LinearTime/Choice.lean)), and no histogram with these heights has loss of
smaller order than $n^{-2/3}$ (Lean, [`oracle_floor`](../lean/Threshold/Enough.lean)). $\square$ The list may therefore include equal bins and several widths. Any countable list with measurable cuts will do, if the mean of its least loss is finite (Lean, [`list_attains`](../lean/BinNumber/Lists.lean)). One can also [choose the cuts by the spline](attainment.md), which avoids the problem of section 5.

### Two halves

**Theorem 4** (Lean, [`halves_match`](../lean/CountCurve/Halves.lean); [proof on paper](../notes/one-sample-cic.md)). *Let $f$, the fits and their tolerance be as in part 1 of Theorem 2, with $n^{1/3}w\to c\in(0,\infty)$. Split the sample into two halves.
On each half fit the histograms with least width $2^{1/3}w$, within the same tolerance for that sample size. For $k$ bins on the full sample use the fits with about $2^{-1/3}k$ bins. Average their gaps between the score on the other half and the score on
their own half, and multiply by $2^{-2/3}$. With this as the correction, the rule matches hindsight.*

The Lean theorem allows two disjoint parts of any size $b\to\infty$, with least width $v$ and $b^{1/3}v\to c$. Its factor is $bv/(nw)$, which is $2^{-2/3}$ for two halves of an even sample. The number of bins $j$ on the parts
must satisfy $|jv-kw|\le v$. All hypotheses hold for $f=\frac12+x$, $b=\lfloor n/2\rfloor$ and $w=(n+1)^{-1/3}$ (Lean, [`halves_example`](../lean/CountCurve/HalvesExists.lean)).

* **Why.** The factors make the half sample look like the full one in units of $n^{-1/3}$. The average gap is exactly unbiased for a half sample
  (Lean, [`paired_mean`](../lean/HistogramAIC/Pairs.lean)).
* **Round the least width** of the halves so that a whole number of bins fits. The limit does not need it, but at $n=262144$, with $f=\frac12+x$ and $w=n^{-1/3}$, the loss times $n^{2/3}$ is $1.21$ with
  rounding and $1.38$ without (Simulation, [table](../notes/one-sample-cic.md#rounding-the-block-width)).
* **Average several splits.** At $n=884736$, one split loses 12 percent to hindsight, and seven splits 6 percent (Simulation, [table](../notes/one-sample-cic.md#one-sample-simulation)).
* **Add equal bins** to the list, with correction $2k/n$. The rule then matches hindsight over the joint list (Lean, [`joint_match`](../lean/CountCurve/Joint.lean)). Both mean losses, times $nw$, tend to the smaller of the two limiting losses:
  that of the best price per bin, and the least $z+\frac{c^3}{12z^2}\int f'^2$ over $0<z\le1$, which is that of equal bins (Lean, [`joint_limit`](../lean/NumberPrice/Joint.lean), [`hindsight_price`](../lean/NumberPrice/Main.lean), [proof on paper](../notes/one-sample-cic.md#comparing-with-equal-bins)).

### Without a smooth estimate

* **Hold-out.** Split the sample into $b$ training and $v$ validation observations, by position. Fit every $k$ with $kw\le1$ to the training part. Take the $k$ with the least
  $\int\hat g_k^2-\frac2v\sum\hat g_k(X_i)$, summed over the validation part, and return that training fit. It is not refitted to the full sample. No correction is needed.

  **Theorem 5** (Lean, [`hold_out`](../lean/HoldOut/Main.lean) and [`hold_out_short`](../lean/HoldOut/Short.lean), [idea of the proof](../notes/count-optimism.md#a-simpler-rule-plain-hold-out)). *Let $b/n\to1$. Let the fits to both the training part and the full sample be measurable, with scores within a common $\tau\ge0$ of the best, and let the choice be measurable. The mean loss of the returned fit, divided by the mean of the least loss over $k$ of the fits to the* full *sample, tends to one in each of these cases:*
  1. *$f$ is smooth, with many observations per bin, $v/(n^{2/3}\log n)\to\infty$, $n^{2/3}\tau\to0$ and $nw\tau\to0$.*
  2. *$f\in H^1[0,1]$ is positive and not uniform, $w$ is in the range of close pairs, $v(n^2w)^{1/3}/(n\log^2n)\to\infty$ and $(n^2w)^{2/3}\tau\to0$.*

  The size $v=\lfloor n/\log n\rfloor$ satisfies the conditions on $b$ and $v$ in both cases (Lean, [`hold_out_log`](../lean/HoldOut/LogSize.lean) and [`hold_out_short_log`](../lean/HoldOut/LogSize.lean)). For $f=\frac12+x$, $\tau=\frac1{n+1}$ and $v=\lfloor n^{9/10}\rfloor$ such fits and choices exist, and the conclusion holds, at $w=(n+1)^{-1/2}$ and at $w=(n+1)^{-3/2}$
  (Lean, [`linear_hold_out`](../lean/HoldOut/Example.lean), [`linear_hold_out_short`](../lean/HoldOut/Example.lean)). For $0<w\le1$ and $f\in H^1[0,1]$ the choice exists for every list of measurable fits (Lean, [`exists_rule`](../lean/HoldOut/Example.lean)).

  Two steps give the theorem. The rule is nearly as good as hindsight over the training fits, at every least width and for every $n$ (Lean, [`selection`](../lean/HoldOut/Choose.lean)). And hindsight loses nothing to first order when $n$ is replaced by $b$ at the same $w$
  (Lean, [`same_hindsight`](../lean/HoldOut/Main.lean), [`short_sizes`](../lean/HoldOut/Short.lean)). Widths that do not tend to zero are not covered.
* **Charge the shortest bins** (Lean, [`charge_matches`](../lean/ShortBins/ChargeMain.lean), [proof on paper](../notes/count-optimism.md#a-correction-from-short-fitted-bins)). Let $f\in H^1[0,1]$ be any density except the uniform one.
  Let $n^2w\le n^{1/8}$ for all large $n$, with $w>0$ as small as one likes, and let the scores be within a common tolerance of at most 1 of the best. Then
  the correction $2\sum N_I^2/(n^2|I|)$, summed over the fitted bins of width at most $\frac1n$, matches hindsight. The fits and the choice of $k$ must be measurable, and such a choice exists (Lean, [`exists_charged`](../lean/ShortBins/ChargeExample.lean)).
  It works for $f=\frac12+x$ at $w=1/(1000(n+1)^2)$ (Lean, [`linear_charge`](../lean/ShortBins/ChargeExample.lean)), where the perfect correction fails. The reason is that the charge is random: a close pair raises it.
* **Small validation set, full-sample fit** (Paper, [AI-refereed](../notes/count-optimism.md#check-of-this-section), [rule and proof](../notes/count-optimism.md#12-subsampling-with-a-correction-for-short-fitted-bins)). Fit with the same $k$ and $w$ on all but $n/\log n$ observations, and estimate the gap on the rest. If $n^2w\le n^{1/8}$ also charge the
  shortest bins. This matches hindsight at every width $0<w\le1$ for smooth $f$ and scores within $\frac1n$ of the best.

## 4. Likelihood

Now fit by maximum likelihood, with loss $\mathrm{KL}(f\Vert\hat g_k)$. All results here are for $f(x)=\frac12+x$ only.

**Cuts anywhere, very small widths** (Paper, [AI-refereed](../reviews/growing-count-cic-referee.md), [proof](../notes/likelihood-count.md#polynomial-widths-and-smaller)). Mix each fit with a uniform density of weight $\frac1n$ when scoring it. Without this,
an empty bin makes the expected loss infinite for every $k\ge2$ and every $w>0$ (Lean, [`mean_kl_top`](../lean/SmallClaims/EmptyBin.lean), for every positive $f\in H^1[0,1]$ and every rule). Take fits within one unit of the best total log likelihood. There is a constant $K$ such that the perfect correction matches hindsight whenever $0<w\le n^{-K}$.
So the condition $n^2w\to\infty$ is not needed. The proof has $K>88$. For wider bins the comparison with hindsight is open.

*Why it differs.* Isolating one observation in a bin of width $w$ gains $\log\frac1{nw}$ in log likelihood. This is huge, but the same for every observation. So the total depends on $k$ and
hardly on the sample, and the correction removes it. In least squares the damage comes from close pairs, which most samples do not have.

**Cuts at observations, $w=\frac1n$.** Every bin then contains an observation, and no mixing is needed. Estimate $f$ by the linear density with the same mean as the sample, with its slope clipped to $[-\frac32,\frac32]$. This uses that the true density is linear.
Correct the likelihood by the actual gap with this line in place of $f$.

* This rule matches hindsight over all $k$ (Lean, [`pilot_attains`](../lean/HistogramAIC/LikelihoodAttainment.lean)).
* It still does if we add a small price per bin, namely the penalty of Rozenholc, Mildenberger and Gather (RMG) divided by $\log n$ (Lean, [`reduced_pilot_attains`](../lean/HistogramAIC/LikelihoodExchange.lean)).
* With that price the correction also estimates the perfect one. Their ratio tends to one in mean, uniformly over $k$ between any two fixed multiples of $(n/\log n)^{1/3}$, which is the order of the
  best $k$ (Lean, [`cic_consistency`](../lean/HistogramAIC/LikelihoodCICConsistency.lean)).
* The full RMG penalty, which uses no estimate of $f$, matches hindsight as well (Computer-assisted, [AI-refereed](../reviews/growing-count-cic-referee.md#rmg-at-width-one-over-n), [proof](../notes/likelihood-count.md#removing-the-count-cap)). It is much larger than the
  perfect correction near the best $k$. Let $d=(n/(\frac23\log n))^{1/3}$ and let $B/k^2$ be the leading term of the least bias of $k$ bins. The perfect correction divided by the RMG penalty tends to zero, uniformly over $cd\le k\le(2B)^{1/3}d$ for
  every fixed $c>0$ (Lean, [`rmg_exceeds`](../lean/RmgGap/Main.lean); [proof on paper](../notes/likelihood-count.md#rmg-and-perfect-optimism)). That the $k$ chosen with the RMG penalty is $(2B)^{1/3}d$ to first order is not in Lean (Computer-assisted, as above). So a rule can match hindsight with a wrong correction.

The notes do not show that the perfect correction itself matches hindsight in this setting.

## 5. When is hindsight itself poor?

**Theorem 6** (Lean on part of the range, see below. Otherwise Paper, [AI-refereed](../reviews/growing-count-cic-referee.md#attainment-and-inefficiency-at-0165689d), [proof](../notes/count-optimism.md#11-perfect-correction-attainment-and-the-cost-of-fitting-first)). *Let $f$ be piecewise smooth, $n^{1/3}w\to0$ and $\tau=\frac1n$. Then the expected loss of hindsight over $k$, divided by that of $\lfloor n^{1/3}\rfloor$ equal bins, tends to infinity. The hindsight loss itself tends to zero if and only if $n^2w\to\infty$.*

Lean has two ranges. In both the factor tends to infinity and the hindsight loss tends to zero. It does not have that this loss stays away from zero when $n^2w$ does not tend to infinity.

* **Close pairs**, for $f$, $w$ and $\tau$ as in part 3 of Theorem 2 (Lean, [`equal_beat`](../lean/ShortBins/Equal.lean) for the factor, [`perfect_short`](../lean/ShortBins/Main.lean) for the loss).
* **Many observations per bin** (Lean, [`equal_dense`](../lean/ScanCount/Main.lean)). *Let $f$ be smooth, $n^{1/3}w\to0$, $nw/\log n\to\infty$ and $n^{2/3}\tau\to0$. Then for large $n$ the hindsight loss lies between two positive multiples of*
  $(\Lambda/n)^{2/3}$, *where* $\Lambda=2\log(n^{-1/3}/w)$ *is the [critical price](width-and-price.md#2-the-jump-at-the-critical-price).* So the factor is at least of order $\Lambda^{2/3}$. The leading constant is not in Lean.

For $f=\frac12+x$ these equal bins have loss $\frac{13}{12}n^{-2/3}$ to first order (Lean, from [`equal_count`](../lean/FixedPlaces/Main.lean)). The best $k$ has these leading terms (Paper, AI-refereed, [first two rows](../notes/count-optimism.md#7-perfect-cic-below-the-cube-root-width), [third](../notes/count-optimism.md#8-the-threshold-for-perfect-cic). The loss in the third row is also Lean, as $3^{-1/3}n^{-1/3}$, in [`linear_short`](../lean/ShortBins/Example.lean) with $n+1$ for $n$ in $w$):

| Least width | Loss of the best $k$ | Loss relative to equal bins |
|:--|:--|:--|
| $n^{-1/2}$ | $\frac1{12}(3\log n/n)^{2/3}$ | Grows like $(\log n)^{2/3}$ |
| $n^{-1}$ | $0.275\,(t^2/n)^{2/3}$, $t$ as in section 1 | Grows like $t^{4/3}$, about 3 at $n=10^6$ |
| $n^{-3/2}$ | $0.69\,n^{-1/3}$ | $0.64\,n^{1/3}$ |

**Why.** Each fit was selected for its training score. When $w$ is small there are so many places for a short bin that some of them fit noise very well. A fit with many bins spends them on
noise, and a fit with few bins is too coarse. Only a different list of fits helps. [Least width and price per bin](width-and-price.md#why) explains the size of the effect.

### Widths of order $n^{-1/3}$

Let $f$ be smooth, $n^{1/3}w\to c>0$ and $nw\tau\to0$. Now fitted and equal bins both have the rate $n^{-2/3}$.

* **Not worse than the narrowest equal bins.** $\lfloor1/w\rfloor$ equal bins have the mean loss of fitted bins with $kw\to1$, to first order (part 4 of [Theorem 7](#6-a-number-of-bins-is-a-price-per-bin); Lean, [`even_mean`](../lean/CountCurve/Leave.lean)).
  So a choice of $k$ that matches hindsight is never worse than they are, to first order
  (Lean, [`match_le_even`](../lean/CountCurve/Leave.lean)).
* **But worse than well-chosen equal bins if $c$ is small.** Given any $M$, for all small $c$ and then all large $n$, adding equal bins to the list divides the mean loss of hindsight by at least $M$ (Lean, [`even_gain_sample`](../lean/NumberPrice/Gain.lean), and [`even_gain`](../lean/NumberPrice/Gain.lean) for the limits).
* **At $n=262144$**, $f=\frac12+x$ and cuts on a mesh of $w/4$, equal bins with $k$ chosen by the correction $2k/n$ have loss $0.93$ to $0.95$, times $n^{-2/3}$. Hindsight over the fitted
  histograms has $1.60$, $1.06$ and $0.81$ for $c=0.4$, $1$ and $2$ (Simulation, [table](../notes/one-sample-cic.md#one-sample-simulation)).
* **Is the largest $k$ ever best?** For $f=\frac12+x$ and $c\le\frac1{25}$, no. With probability tending to one, every fit with nearly $1/w$
  bins loses at least $1/(20nw)$ more than hindsight, so any rule that matches hindsight takes fewer (Lean, [`hindsight_leaves`](../lean/CountCurve/Avoid.lean),
  [`match_leaves`](../lean/CountCurve/Avoid.lean)). The same is shown for [$c\le\frac1{12}$](../notes/count-optimism.md#an-exclusion-through-one-twelfth) (Computer-assisted, [AI-refereed](../reviews/fixed-count-cic-referee.md)).
  Still, the largest $k$ is a strict local minimum of the limiting loss at every $c$ (Paper, [AI-refereed](../reviews/growing-count-cic-referee.md),
  [proof](../notes/count-optimism.md#why-removing-a-small-fraction-of-the-bins-hurts)), as at the right end of the picture.

## 6. A number of bins is a price per bin

There are two ways to keep a fit from using too many bins: choose their number, or charge a price for each. At widths of order $n^{-1/3}$ they are the same in the limit.

Two functions describe everything. Let $\mathcal C(v,\lambda)$ be the loss per unit of length of the best fit to Brownian motion with slope $v$, at least width 1 and price $\lambda$, as in [Theorem 1 on prices](width-and-price.md#1-width-of-order-n-13), but with $\lambda$ of either sign. For real $p$ put
$$D(p)=\int_0^1f\;\mathcal C\Bigl(c^{3/2}\frac{f'}{\sqrt f},\frac pf\Bigr)\,dx .$$
Let $g(p)$ be the same integral with the best mean score plus price in place of the loss ([formula](../notes/count-optimism.md#the-count-curve), called $h$ there). It is concave. We say that $p$ is a **price for** $z$ if $p$ maximizes $g(p)-pz$ over all real $p$, that is, if $z$ is a slope of $g$ at $p$. In the picture a dot has $z$ on the axis and $D(p)$ as its height.

**Theorem 7** ([proof](../notes/count-optimism.md#the-count-curve)). *Let $f$ be smooth, that is, positive, not constant and $C^1$ on $[0,1]$. Let $n^{1/3}w\to c$ with $0<c<\infty$, and $nw\tau\to0$. All limits are for $n\to\infty$.*

1. *(Prices and numbers. Lean, [`prices`](../lean/NumberPrice/Main.lean), [`same_loss`](../lean/NumberPrice/Main.lean), [`rate_facts`](../lean/NumberPrice/Main.lean)) Every $z\in(0,1)$ has a price, and every real $p$ is a price for some $z\in(0,1]$. All prices for the same $z$ have the same $D(p)$. For $p\ne0$ there is only one such $z$, the derivative $g'(p)$.*
2. *(From a number to a price. Lean, [`number_is_price`](../lean/NumberPrice/Main.lean)) If $kw\to z\in(0,1]$ and $p$ is a price for $z$, then $nw\,\mathbb EL_k\to D(p)$ and $nw\,\Delta_k\to D(p)-g(p)+pz$.*
3. *(From a price to a number. Lean, [`price_is_number`](../lean/NumberPrice/Main.lean)) For $p\ne0$ let $\hat k_p$ minimize $T_k+\frac pnk$. Then $\hat k_pw\to g'(p)$ in probability and $nw\,\mathbb EL_{\hat k_p}\to D(p)$.*
4. *(The largest number. Lean, [`number_top`](../lean/NumberPrice/Main.lean)) If $kw\to1$, then $nw\,\mathbb EL_k\to1+\frac{c^3}{12}\int f'^2$ and $nw\,\Delta_k\to2$, whether or not $z=1$ has a price.*
5. *(Hindsight. Lean, [`hindsight_price`](../lean/NumberPrice/Main.lean)) $nw\,\mathbb E\min_kL_k\to\inf_pD(p)$, over all real $p$.*

So hindsight over the number of bins is hindsight over the price, and the perfect correction reaches the same limit (Lean, [`perfect_limit`](../lean/NumberPrice/Main.lean)). For $f=\frac12+x$, $w=(n+1)^{-1/3}$ and $\tau=\frac1{n+1}$ all hypotheses hold, with fits and choices that exist (Lean, [`linear_example`](../lean/NumberPrice/Check.lean)).

* **Negative prices** are rewards for bins. They belong to numbers above the one that the best fit without a price has.
* **At price zero** Lean does not have the limit of $\hat k_0w$. If the slope of $g$ jumped there, all numbers in the jump would have the same limiting loss, by part 2.
* **With equal bins.** Add $k$ equal bins to the list for every $k$. The loss of hindsight, times $nw$, then tends to the smaller of $\inf_pD(p)$ and the least $z+\frac{c^3}{12z^2}\int f'^2$ over $0<z\le1$ (Lean, [`hindsight_price`](../lean/NumberPrice/Main.lean)). The rule with two parts of the sample has the same limit (Lean, [`joint_limit`](../lean/NumberPrice/Joint.lean), [proof on paper](../notes/one-sample-cic.md#comparing-with-equal-bins)).

**Idea of the proof.** The best fit at a price is also the best fit for its own number of bins, for every sample. So the least score with $k$ bins is at least the priced score less $pk$, and $g(p)-pz$ is a lower bound for every $p$. The best $p$ makes it sharp, because one can lower the price block by block until the number of bins is right. To get the loss, add a small multiple of the loss to the score and take the derivative.

**This price is not the one of the critical price.** Here every bin costs the same. The entry on [prices](width-and-price.md#setting) mostly charges in proportion to the height, which gives $\mathcal C(\cdot,\lambda)$ in place of $\mathcal C(\cdot,p/f)$. The difference matters at smaller widths, where the same picture is on paper ([AI-refereed](../reviews/perfect-cic-referee.md)). A price that is the same for each bin must stop noise bins where $f$ is largest, and is then too high elsewhere.
For $f=\frac12+x$ and $w=n^{-1/2}$ the limiting constant is $0.361$ for the best $k$ (Paper, AI-refereed), against $0.273$ for the best price [proportional to the height](width-and-price.md#2-the-jump-at-the-critical-price) (Lean), both times $(\Lambda/n)^{2/3}$.

## Open

* Does the factor four hold when $k\to\infty$ slowly?
* Does the perfect correction match hindsight for likelihood with $w>n^{-K}$, in particular at $n^{-2}$ and $\frac1n$? And for other densities?
* For $f=\frac12+x$ and $w=cn^{-1/3}$, for which $c$ is the largest $k$ the best one? At $c=1$ it beats every price tried (Simulation, cuts on a mesh, [table](../notes/count-optimism.md#slope-and-mesh-check)).

## Earlier work

* **The name CIC** and a likelihood version with prescribed bin masses are from
  Hjort (2007), *Model selection for cube root asymptotics*, according to [an MSc thesis](https://github.com/JonasMoss/cuberoot) that treats four versions for a fixed number of bins. That the correction is of order $n^{-2/3}$ for fixed $k$ is its Proposition 4.9.2.
* **The factor four.** The identity behind it is in print for one cut: [Janson](https://arxiv.org/abs/1209.3867), (1.7) and (1.8), who credits Groeneboom (2011). Its use as a correction of AIC was not found. For jumps see [Nakajima and Ninomiya](https://arxiv.org/abs/2506.08760), Theorem 4 for fixed size and Theorem 5 for jumps that tend to zero.
* **Hindsight.** The gap for the actual sample is the *ideal penalty* of [Arlot](https://arxiv.org/pdf/0906.3124), who compares resampling penalties with hindsight for histograms in regression. Here each $k$ also involves a search over cuts. Theorem 2 above was not found.
* **Optimism from tuning.** [Tibshirani and Rosset](https://arxiv.org/pdf/1612.09415) study it against the best *fixed* tuning parameter. For variable selection see [a best subset example](../notes/count-optimism.md#13-what-carries-over-to-variable-selection) (Paper, not refereed).
