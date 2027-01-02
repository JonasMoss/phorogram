# Choosing the number of fitted bins with a corrected AIC

*Written by an AI agent. No human has read this. The [literature check](../../literature/bins-and-penalties.md#optimism-of-selected-cuts) was a limited search, so nothing here is claimed to be new.*

## The answer

Let the data place the cuts of a histogram. For each number of bins $k$, take the histogram that fits the sample best, among all
with $k$ bins of width at least $w$. Which $k$ should we use? The training score gets better with $k$ even when the estimate gets worse, so it needs a correction.
AIC adds one that is right when the cuts are fixed in advance. Here they are chosen from the same data, and the correction has to be larger.

Call the exact expected gap between test and training score the **perfect correction**. It is what AIC would add
if it knew how much each fit flatters itself. The benchmark is **hindsight**: look at the true loss
of every fit and take the best $k$.

![Loss of fitted bins and of equal bins against the number of bins.](bin-number.svg)

*Limit of the mean loss, times $nw$, for $f(x)=\frac12+x$ and $w=0.4\,n^{-1/3}$. Each dot is the best fit at one price per bin, written beside it. Fitted bins: Simulation, except the last dot ([data](../sim/cic/packed.txt), [code](../sim/cic/number_figure.py)). Equal bins and the last dot: Lean ([`equal_count`](../lean/FixedPlaces/Main.lean), [`number_top`](../lean/NumberPrice/Main.lean)).*

* **A number of bins is a price per bin.** Charge a price for each bin and take the best fit. In the limit this is the best fit with some number of bins, and every number below the largest has its price ([section 6](#6-a-number-of-bins-is-a-price-per-bin)).
* **The perfect correction finds the lowest point of the blue curve.** With least squares its loss equals that of hindsight to first order, as long as
  $w$ tends to zero and is much larger than $n^{-2}$ ([section 2](#2-when-does-the-perfect-correction-match-hindsight)).
* **It is larger than AIC's.** For fixed $k$ and a smooth density with [well determined best cuts](#a-fixed-number-of-bins) it is of order $n^{-2/3}$, not $\frac1n$, and four times
  the extra loss caused by fitting. With fixed cuts it would be two times.
* **One sample is enough.** Take the fitted histogram closest to a smooth density estimate. This works at every width ([section 3](#3-can-one-sample-estimate-the-correction)).
* **But the lowest point can itself be poor.** If $w$ is much smaller than $n^{-1/3}$, the best $k$ loses to
  equal bins by a factor that tends to infinity. No correction repairs fits that chased noise ([section 5](#5-when-is-hindsight-itself-poor)).
* **Likelihood is more forgiving** at very small widths, in the one density that has been worked out ([section 4](#4-likelihood)).

So use a least width of order $n^{-1/3}$, and let equal bins compete with the fitted ones.

## Setting

Names after *short:* are readable restatements of the theorems in Lean, collected in [one folder](../lean/Survey/README.md).

Draw $X_1,\dots,X_n$ independently from a density $f$ on $[0,1]$. A histogram with bins $I$ has heights $N_I/(n|I|)$,
where $N_I$ is the number of observations in $I$. Cuts can be anywhere. The least width $w$ may depend on $n$. For every $k\ge1$ with $kw\le1$ let
$\hat g_k$ be a histogram with $k$ bins of width at least $w$ whose training score is within a tolerance $\tau\ge0$ of the least possible. The tolerance may depend on $n$, but not on $k$ or the sample.

Lower scores are better. All sections except 4 use least squares.

| | Definition |
|:--|:--|
| Training score | $T_k=\int\hat g_k^2-\frac2n\sum_i\hat g_k(X_i)$ |
| Loss | $L_k=\int(\hat g_k-f)^2$ |
| Test score | $L_k-\int f^2$, the mean of the training score on fresh data |
| Perfect correction | $\Delta_k=\mathbb E\bigl[L_k-\int f^2-T_k\bigr]$ |
| AIC's correction | $\frac2n\sum_I\frac{N_I}{n\lvert I\rvert}\bigl(1-\frac{N_I}n\bigr)$, about $2k/n$ for equal bins. For cuts fixed in advance its mean is $1-\frac1n$ times $\Delta_k$ (Lean, [`aic_mean`](../lean/SmallClaims/FixedCuts.lean)) |

By definition $T_k+\Delta_k$ has the same mean as $L_k$, up to the constant $\int f^2$. The notes and the Lean files call the rule that minimizes it
*perfect CIC*, for cube root information criterion. It is not the covariance inflation criterion of Tibshirani and Knight (1999), also called CIC. A rule $\hat k$ **matches hindsight** if
$$\frac{\mathbb E\,L_{\hat k}}{\mathbb E\min_kL_k}\longrightarrow1 .$$

The fitted cuts and the choice of $k$ are always measurable functions of the sample. Such fits and choices exist for every $0<w\le1$ and $\tau>0$ (Lean, [`exists_perfect`](../lean/CountCurve/Exists.lean), for the rules of section 3 [`exists_fits`](../lean/BinNumber/Main.lean), [`exists_rule`](../lean/HoldOut/Example.lean), [`exists_charged`](../lean/ShortBins/ChargeExample.lean)).

**Densities.** *Smooth* means positive, not constant and $C^1$ on $[0,1]$. *Piecewise smooth* means positive, continuous, not constant
and $C^1$ up to the ends of finitely many pieces. $H^1[0,1]$ is the class of absolutely continuous $f$ with $\int f'^2<\infty$. The density $\frac12+x$ is in all three, and is the example throughout.

**Two ranges of widths** appear in many Lean theorems.

* *Many observations per bin:* $w\to0$ and $nw/\log n\to\infty$. An example is $w=n^{-\beta}$ with $0<\beta<1$.
* *Close pairs:* $n^\varepsilon\le n^2w\le n^{3/5-\varepsilon}$ for some $\varepsilon>0$ and all large $n$. An example is $w=n^{-\beta}$ with $\frac75<\beta<2$.

For these theorems Lean does not cover the widths between the two ranges, or $n^2w\to\infty$ slower than every power of $n$.

The other symbols are in the [common table](../README.md#symbols).

## The rules compared

Least squares, except in the last row. The sections say which densities and tolerances are allowed.

| Rule for $k$ | Needs | Matches hindsight | Status |
|:--|:--|:--|:--|
| Perfect correction | $f$ | If $w\to0$ and $n^2w\to\infty$ | Lean in the two ranges above. Otherwise Paper, AI-refereed |
| [Closest to a spline](#one-score-for-every-width) | The sample | At every width | Lean |
| [Two halves](#two-halves) | The sample | If $n^{1/3}w$ tends to a positive constant | Lean |
| [Charge the shortest bins](#without-a-smooth-estimate) | The sample | If $n^2w\le n^{1/8}$ | Lean |
| [Hold-out](#without-a-smooth-estimate) | The sample | In the two ranges above | Lean |
| [Small validation set, then the full-sample fit](../notes/count-optimism.md#12-subsampling-with-a-correction-for-short-fitted-bins) | The sample | At every width $0<w\le1$, for smooth $f$ and $\tau=\frac1n$ | Paper, [AI-refereed](../notes/count-optimism.md#check-of-this-section) |
| Likelihood, [corrected by a fitted line](#4-likelihood) | The sample, and that $f$ is linear | At $w=\frac1n$, cuts at observations, $f=\frac12+x$ | Lean |

AIC itself has the rate $n^{-2/3}$ if $w$ is of order $n^{-1/3}$ (Lean, [Theorem 1 on prices](width-and-price.md#1-width-of-order-n-13) at price 2). If $w$ is much smaller than that, but
much larger than $\log n/n$, its loss is of larger order than with a good price per bin (Lean, under the hypotheses of [Theorem 2 there](width-and-price.md#2-the-jump-at-the-critical-price)).

## 1. How large is the gap?

### A fixed number of bins

**Example.** Take $f(x)=\frac12+x$, two bins, and $w=\frac1{10}$. The best cut is $\frac12$, with loss $\frac1{48}\approx0.021$. The fitted cut misses it by order $n^{-1/3}$.

| Quantity | Leading term | Its value at $n=1000$ | Simulated at $n=1000$ |
|:--|--:|--:|--:|
| Extra loss from fitting | $0.42\,n^{-2/3}$ | $0.0042$ | $0.0055$ |
| Perfect correction | $1.67\,n^{-2/3}$ | $0.0167$ | $0.0187$ |
| Correction if the cut were fixed at $\frac12$ | $\frac{15}8n^{-1}$, exact (Lean, [`gap_value`](../lean/SmallClaims/FixedCuts.lean)) | $0.0019$ | |

AIC's correction is too small by a factor of about 10 here, and the factor grows like $n^{1/3}$. The ratio of the first two rows tends to four (Lean,
[`factor_four`](../lean/HistogramAIC/Linear.lean), with the two limits in [`linear_cic`](../lean/HistogramAIC/Linear.lean)). The numbers are Simulation: [$0.42$](../sim/cic/selection.txt) and the [last column](../reviews/fixed-count-cic-referee.md).
The ratio is approached slowly: for $f(x)=0.2+1.6x$ it is $3.2$ at $n=250$ and $3.9$ at $n=16000$
(Simulation, [table](../notes/count-optimism.md#4-computing-the-brownian-constant)).

**Theorem 1** (Lean, [`factor_four`](../lean/FactorFour/Main.lean), [proof](../notes/count-optimism.md#2-fixed-count-and-a-width-floor-with-slack); short: [`gap_four`](../lean/Survey/BinNumber.lean)). *Fix $k\ge2$ and $w>0$. Let $f$ be positive and $C^1$ on $[0,1]$.
Suppose that the population loss over $k$-bin histograms has a unique minimum, with value $L_k^*$, all bins wider than $w$, and a
positive definite second derivative in the cuts. Let $n^{2/3}\tau\to0$. Then for some $m>0$, the same for all such fits,*
$$n^{2/3}(\mathbb E L_k-L_k^*)\to m,\qquad n^{2/3}\Delta_k\to4m .$$

* **Meaning of $m$.** It is the mean of the [limit law](fixed-bins.md#1-the-regular-case) of $n^{2/3}(L_k-L_k^*)$ (Lean, [`square_law`](../lean/CutLaw/Main.lean)).
* **Example.** All conditions hold for $f(x)=1+a(2x-1)$, $0<a<1$, $k\ge2$ and $w<\frac1k$. The best cuts are equally spaced
  and $L_k^*=\frac{a^2}{3k^2}$ (Lean, [`tilt_factor_four`](../lean/FactorFour/Example.lean)).
* **Likelihood.** The theorem holds with loss $\mathrm{KL}(f\Vert\hat g_k)$ and the conditions on its minimum, for fits within $\tau$ of the best plain likelihood. For the scores, mix each fit with a uniform density
  of weight $\frac1n$ (Lean, [`factor_four_log`](../lean/FactorFour/LikeMain.lean); [an example with two bins](../notes/count-optimism.md#2-fixed-count-and-a-width-floor-with-slack)). The best cuts and $m$ differ from least squares.

**Why four.** Near the best cut the score is Brownian motion minus a parabola. The noise has size $\sqrt u$ at distance $u$, so making
the parabola $a$ times steeper multiplies the expected maximum by $a^{-1/3}$. Differentiate at $a=1$: if the maximum is $M$ on average, the parabola has
cost $\frac13M$ there. So the training score improves by $M$ and the loss grows by $\frac13M$. The gap is $\frac43M$, which is four times the growth of the loss.
With fixed cuts only the heights are fitted, the two parts are equal, and the factor is exactly two for every $n$ (Lean, [`gap_fixed`](../lean/SmallClaims/FixedCuts.lean)).

If the loss grows like $|u|^p$ around the best cut, the same argument gives the factor $2p$. For a jump the factor is different. [The notes](../notes/count-optimism.md#other-shapes-of-the-loss) say what is proved.

### When the number of bins grows

* **Widths of order $n^{-1/3}$.** For smooth $f$ and $kw\to z\in(0,1]$ the gap is of order $n^{-2/3}$, with the limit in [Theorem 7](#6-a-number-of-bins-is-a-price-per-bin). At $z=1$ the cuts can hardly move, and $\Delta_k$ is AIC's $2k/n$ to first order. For $f=\frac12+x$, $n=262144$, $w=\frac1{64}$ and 32 bins, it is 2.8 to 3.4 times $2k/n$, depending on
  how finely the cuts can move (Simulation, [text below the table](../notes/one-sample-cic.md#one-sample-simulation)).
* **Smaller widths** (Paper, [AI-refereed](../reviews/perfect-cic-referee.md), [count curve](../notes/fit-then-count.md#statement-and-consequences)). At $w=\frac1n$ and for piecewise smooth $f$ there is a critical number $k_*$, of order $n^{1/3}$ up to logarithms. For $k$ of this order but below $k_*$ the gap is negligible compared with the loss. From $k_*$ to $2k_*$ every further bin fits noise and adds about $2t^2/n$, where
  $(1+t)\log(1+t)-t=\frac23\log n$. AIC adds about $2/n$. At $n=10^6$ this formula has $t^2\approx46$.

## 2. When does the perfect correction match hindsight?

**Theorem 2.** *Choose $\hat k$ by the perfect correction among all $k$ with $kw\le1$.*

1. (Lean, [`perfect_dense`](../lean/ScanCount/Main.lean); short: [`perfect_matches`](../lean/Survey/BinNumber.lean)) *Let $f$ be smooth, with many observations per bin, $n^{2/3}\tau\to0$ and $nw\tau\to0$. Then the rule matches hindsight.*
2. (Paper, AI-refereed) *Let $f$ be piecewise smooth, $n^{1/3}w\to0$ and $\tau=\frac1n$. Then the rule matches hindsight if and only if $n^2w\to\infty$.*
3. (Lean, [`perfect_short`](../lean/ShortBins/Main.lean); short: [`close_pairs`](../lean/Survey/ClosePairs.lean) for the loss) *Let $f\in H^1[0,1]$ be positive and not uniform, let $w$ be in the range of close pairs, and let $(n^2w)^{2/3}\tau\to0$. Then the rule matches hindsight, and*
$$(n^2w)^{2/3}\,\mathbb E L_{\hat k}\to3^{-1/3}\int_0^1|f'|^{2/3},\qquad (n^2w)^{2/3}\,\mathbb E\min_kL_k\to3^{-1/3}\int_0^1|f'|^{2/3}.$$

By part 2, $w=n^{-1.9}$ is enough, far below the typical distance $\frac1n$ between observations.

* **What Lean covers.** Parts 1 and 3 prove the "if" of part 2 in the two ranges, where $\tau=\frac1n$ is small enough. Part 1 needs $f$ to be $C^1$ on all of $[0,1]$. Lean has the "only if" for one density and $w\le\frac1{1000n^2}$, see below.
* **Wide bins.** If $w\to0$ with $\liminf n^{1/3}w>0$, then $nw\tau\to0$ is enough (Lean, [`perfect_matches`](../lean/CountCurve/Main.lean)).
* **Example.** For $f=\frac12+x$ all hypotheses of part 1 hold at $w=(n+1)^{-1/2}$ (Lean, [`linear_dense`](../lean/ScanCount/Example.lean)), and those of part 3 at $w=(n+1)^{-3/2}$ (Lean, [`linear_short`](../lean/ShortBins/Example.lean)).

**Why it works.** The corrected score is the mean loss at $k$ plus the random error of the training score around its mean. That error is an average over many nearly independent stretches of
$[0,1]$, so it is small compared with the loss, for all $k$ at once.

**Why it fails at $n^{-2}$.** Now two observations can fall within $w$ of each other. This is rare, but a bin around them has an
enormous score. If it happens, the rule takes that fit, and the loss is so large that the rare event decides the mean. For $f=\frac12+x$, every $n\ge200$, every $w\le\frac1{1000n^2}$ and $\tau=\frac1n$, the expected loss is
at least $\frac53$. Hindsight has at most $\frac1{12}$, so the factor is at least 20 (Lean, [`perfect_fails`](../lean/ClosePair/Main.lean), [`factor_twenty`](../lean/ClosePair/Main.lean); short: [`perfect_fails`](../lean/Survey/BinNumber.lean)).
At $w=\frac1{100n^2}$ the factor is at least 19 (Paper, AI-refereed, [proof](../notes/count-optimism.md#a-width-where-perfect-cic-fails)).

**Slow in practice** (Simulation, [table](../notes/count-optimism.md#a-finite-sample-check)). For $f=\frac12+x$, $w=n^{-1/3}$ and cuts on a mesh of $w/4$, the rule with a
simulated perfect correction loses 51 percent to hindsight at $n=512$, 13 percent at $n=32768$ and 2 percent at $n=884736$.

**Near ties cost something.** If two candidates have the same bias, the random error decides. In the example of section 1, let the fitted cut compete with one fixed at $\frac12$, the best cut. The rule takes the fitted cut with a probability that tends to a number strictly between 0 and 1.
Its extra loss is then of order $n^{-2/3}$, and that of hindsight is of smaller order
(Lean, [`near_ties`](../lean/HistogramAIC/NearTies.lean); [limits and numbers](../notes/count-optimism.md#what-perfect-cic-selects)).

**Proofs.** The [notes](../notes/count-optimism.md#where-the-proofs-are) list the proofs, on paper and in Lean, by width.

## 3. Can one sample estimate the correction?

Yes, in several ways.

### One score for every width

**Corollary 3** (of the [pilot bound](attainment.md#1-how-accurate-must-the-pilot-be) and the [rate of hindsight](oracle-loss.md#1-the-least-loss). Lean, [`spline_count`](../lean/BinNumber/Main.lean); short: [`spline_matches`](../lean/Survey/BinNumber.lean); [proof on paper](../notes/count-optimism.md#10-one-feasible-score-for-every-width)).
*Let $f\in H^1[0,1]$ be any density except the uniform one. Let $0<w\le1$ depend on $n$ in any way, and let $\tau$ be anything. Compute a linear spline $q$ from the whole sample, with the
number of pieces chosen by [cross-validation](attainment.md#2-one-pilot-for-many-partition-classes). Choose the $k$ that minimizes $\int(\hat g_k-q)^2$. This rule matches hindsight.*

*Proof.* Replacing $f$ by $q$ changes every distance $\sqrt{L_k}$ by at most $e=\sqrt{\int(q-f)^2}$. So the chosen fit has $\sqrt{L_{\hat k}}\le\min_k\sqrt{L_k}+2e$, on every sample and
for any list of candidates. The spline has $\mathbb E\,e^2=o(n^{-2/3})$ (Lean, [`risk`](../lean/LinearTime/Choice.lean)), and no histogram with these heights has loss of
smaller order than $n^{-2/3}$ (Lean, [`oracle_floor`](../lean/Threshold/Enough.lean)). $\square$

* **Any list will do.** Add equal bins or several widths. A countable list with measurable cuts is enough, if the mean of its least loss is finite (Lean, [`list_attains`](../lean/BinNumber/Lists.lean)). One can also [choose the cuts by the spline](attainment.md), which avoids the problem of section 5.
* **It is a corrected training score.** Up to a constant the distance equals $T_k+2\int\hat g_k\,(dP_n-q\,dx)$, with $P_n$ the empirical distribution (Lean, [`distance_eq`](../lean/BinNumber/Main.lean)). The last term is the actual gap for this sample, with $q$ in place of $f$.
  Because it targets the actual gap and not its mean, the rule also works below $n^{-2}$, where the perfect correction fails.

### Two halves

**Theorem 4** (Lean, [`halves_match`](../lean/CountCurve/Halves.lean); [proof on paper](../notes/one-sample-cic.md)). *Let $f$ be smooth, $n^{1/3}w\to c\in(0,\infty)$ and $nw\tau\to0$. Take two disjoint parts of the sample, each of size $b\to\infty$.
On each part fit the histograms with least width $v$, where $b^{1/3}v\to c$, with scores within $\tau'$ of the best and $bv\tau'\to0$. For each $k$ on the full sample take the fits with $j$ bins on the parts, where $|jv-kw|\le v$. Average their two gaps between the score on the other part and the score on
their own part, and multiply by $bv/(nw)$. With this as the correction, the rule matches hindsight.*

For two halves this means $v=2^{1/3}w$, $j$ about $2^{-1/3}k$ and the factor $2^{-2/3}$. The half sample then looks like the full one in units of $n^{-1/3}$. All hypotheses hold for $f=\frac12+x$, $b=\lfloor n/2\rfloor$ and $w=(n+1)^{-1/3}$ (Lean, [`halves_example`](../lean/CountCurve/HalvesExists.lean)).
The average gap is unbiased for a sample of size $b$ (Lean, [`paired_mean`](../lean/HistogramAIC/Pairs.lean)).

* **Add equal bins** to the list, with correction $2k/n$. The rule then matches hindsight over the joint list (Lean, [`joint_match`](../lean/CountCurve/Joint.lean)). The limit of the loss is in [section 6](#6-a-number-of-bins-is-a-price-per-bin).
* **In practice**, averaging seven splits halves the loss above hindsight, from 12 to 6 percent at $n=884736$. Rounding $v$ so that a whole number of bins fits helps too (Simulation, $f=\frac12+x$, [splits](../notes/one-sample-cic.md#one-sample-simulation), [rounding](../notes/one-sample-cic.md#rounding-the-block-width)).

### Without a smooth estimate

**Hold-out.** Split the sample into $b$ training and $v$ validation observations, by position. Fit every $k$ with $kw\le1$ to the training part. Take the $k$ with the least
$\int\hat g_k^2-\frac2v\sum\hat g_k(X_i)$, summed over the validation part, and return that training fit. It is not refitted to the full sample. No correction is needed.

**Theorem 5** (Lean, [`hold_out`](../lean/HoldOut/Main.lean) and [`hold_out_short`](../lean/HoldOut/Short.lean), [idea of the proof](../notes/count-optimism.md#a-simpler-rule-plain-hold-out); short: [`held_out_matches`](../lean/Survey/BinNumber.lean)). *Let $b/n\to1$. Fit both the training part and the full sample with the same tolerance $\tau$. The mean loss of the returned fit, divided by the mean of the least loss over $k$ of the fits to the* full *sample, tends to one in each of these cases:*

1. *$f$ is smooth, with many observations per bin, $v/(n^{2/3}\log n)\to\infty$, $n^{2/3}\tau\to0$ and $nw\tau\to0$.*
2. *$f\in H^1[0,1]$ is positive and not uniform, $w$ is in the range of close pairs, $v(n^2w)^{1/3}/(n\log^2n)\to\infty$ and $(n^2w)^{2/3}\tau\to0$.*

The size $v=\lfloor n/\log n\rfloor$ will do in both cases (Lean, [`hold_out_log`](../lean/HoldOut/LogSize.lean), [`hold_out_short_log`](../lean/HoldOut/LogSize.lean)). [Examples](../lean/HoldOut/Example.lean) with $f=\frac12+x$ are in Lean.
*Idea.* The rule is nearly as good as hindsight over the training fits, and hindsight loses nothing to first order when $n$ is replaced by $b$ at the same $w$. Widths that do not tend to zero are not covered.

**Charge the shortest bins** (Lean, [`charge_matches`](../lean/ShortBins/ChargeMain.lean), [proof on paper](../notes/count-optimism.md#a-correction-from-short-fitted-bins); short: [`charged_matches`](../lean/Survey/BinNumber.lean)). *Let $f\in H^1[0,1]$ be any density except the uniform one.
Let $n^2w\le n^{1/8}$ for all large $n$, with $w>0$ as small as one likes, and $\tau\le1$. Then
the correction $2\sum N_I^2/(n^2|I|)$, summed over the fitted bins of width at most $\frac1n$, matches hindsight.*
It works for $f=\frac12+x$ at $w=1/(1000(n+1)^2)$ (Lean, [`linear_charge`](../lean/ShortBins/ChargeExample.lean)), where the perfect correction fails. The reason is that the charge is random: a close pair raises it.

## 4. Likelihood

Now fit by maximum likelihood, with loss $\mathrm{KL}(f\Vert\hat g_k)$. Except where stated, all results here are for $f(x)=\frac12+x$ only.

**Cuts anywhere, very small widths** (Paper, [AI-refereed](../reviews/growing-count-cic-referee.md), [proof](../notes/likelihood-count.md#polynomial-widths-and-smaller)). Mix each fit with a uniform density of weight $\frac1n$ when scoring it. Without this,
an empty bin makes the expected loss infinite for every $k\ge2$ and every $w>0$ (Lean, [`mean_kl_top`](../lean/SmallClaims/EmptyBin.lean), for every positive $f\in H^1[0,1]$ and every rule). Take fits within one unit of the best total log likelihood. There is a constant $K$ such that the perfect correction matches hindsight whenever $0<w\le n^{-K}$.
So the condition $n^2w\to\infty$ is not needed. The proof has $K>88$. For wider bins the comparison with hindsight is open.

*Why it differs.* Isolating one observation in a bin of width $w$ gains $\log\frac1{nw}$ in log likelihood. This is huge, but the same for every observation. So the total depends on $k$ and
hardly on the sample, and the correction removes it. In least squares the damage comes from close pairs, which most samples do not have.

**Cuts at observations, $w=\frac1n$.** Every bin then contains an observation, and no mixing is needed. Estimate $f$ by the linear density with the same mean as the sample, with its slope clipped to $[-\frac32,\frac32]$. This uses that the true density is linear.
Correct the likelihood by the actual gap with this line in place of $f$. The penalty of Rozenholc, Mildenberger and Gather (RMG) is a rival that uses no estimate of $f$.

| Correction | Matches hindsight over all $k$ |
|:--|:--|
| The fitted line | Lean, [`pilot_attains`](../lean/HistogramAIC/LikelihoodAttainment.lean) |
| The fitted line, plus the RMG penalty divided by $\log n$ | Lean, [`reduced_pilot_attains`](../lean/HistogramAIC/LikelihoodExchange.lean) |
| The RMG penalty | Computer-assisted, [AI-refereed](../reviews/growing-count-cic-referee.md#rmg-at-width-one-over-n), [proof](../notes/likelihood-count.md#removing-the-count-cap) |
| The perfect correction | Not shown |

**A rule can match hindsight with a wrong correction.** The second correction in the table estimates the perfect one: near the best $k$ their ratio tends to one in mean (Lean, [`cic_consistency`](../lean/HistogramAIC/LikelihoodCICConsistency.lean)). The RMG penalty is much larger. There the perfect correction divided by it tends to zero
(Lean, [`rmg_exceeds`](../lean/RmgGap/Main.lean)). The ranges of $k$ and what is not in Lean are in [the notes](../notes/likelihood-count.md#rmg-and-perfect-optimism).

## 5. When is hindsight itself poor?

**Theorem 6** (Lean on part of the range, see below. Otherwise Paper, [AI-refereed](../reviews/growing-count-cic-referee.md#attainment-and-inefficiency-at-0165689d), [proof](../notes/count-optimism.md#11-perfect-correction-attainment-and-the-cost-of-fitting-first)). *Let $f$ be piecewise smooth, $n^{1/3}w\to0$ and $\tau=\frac1n$. Then the expected loss of hindsight over $k$, divided by that of $\lfloor n^{1/3}\rfloor$ equal bins, tends to infinity. The hindsight loss itself tends to zero if and only if $n^2w\to\infty$.*

Lean has two ranges. In both this ratio tends to infinity and the hindsight loss tends to zero. It does not have that this loss stays away from zero when $n^2w$ does not tend to infinity.

* **Close pairs**, for $f$, $w$ and $\tau$ as in part 3 of Theorem 2 (Lean, [`equal_beat`](../lean/ShortBins/Equal.lean) for the ratio, [`perfect_short`](../lean/ShortBins/Main.lean) for the loss; short: [`close_pairs`](../lean/Survey/ClosePairs.lean)).
* **Many observations per bin** (Lean, [`equal_dense`](../lean/ScanCount/Main.lean)). *Let $f$ be smooth, $n^{1/3}w\to0$, $nw/\log n\to\infty$ and $n^{2/3}\tau\to0$. Then for large $n$ the hindsight loss lies between two positive multiples of*
  $(\Lambda/n)^{2/3}$, *where* $\Lambda=2\log(n^{-1/3}/w)$ *is the [critical price](width-and-price.md#2-the-jump-at-the-critical-price).* So the ratio is at least of order $\Lambda^{2/3}$. The leading constant is not in Lean.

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
  At $c=1$ the largest $k$ beats every price tried (Simulation, cuts on a mesh, [table](../notes/count-optimism.md#slope-and-mesh-check)). Where it starts to be the best is not known, and [not pursued](../../THREADS.md#drop).
  The largest $k$ is always a strict local minimum of the limiting loss at every $c$ (Paper, [AI-refereed](../reviews/growing-count-cic-referee.md),
  [proof](../notes/count-optimism.md#why-removing-a-small-fraction-of-the-bins-hurts)), as at the right end of the picture.

## 6. A number of bins is a price per bin

At widths of order $n^{-1/3}$, choosing the number of bins and charging a price for each are the same in the limit.

Two functions describe everything. Let $\mathcal C(v,\lambda)$ be the loss per unit of length of the best fit to Brownian motion with slope $v$, at least width 1 and price $\lambda$, as in [Theorem 1 on prices](width-and-price.md#1-width-of-order-n-13), but with $\lambda$ of either sign. For real $p$ put
$$D(p)=\int_0^1f\;\mathcal C\Bigl(c^{3/2}\frac{f'}{\sqrt f},\frac pf\Bigr)\,dx .$$
Let $g(p)$ be the same integral with the best mean score plus price in place of the loss ([formula](../notes/count-optimism.md#the-count-curve), called $h$ there). It is concave. We say that $p$ is a **price for** $z$ if $p$ maximizes $g(p)-pz$ over all real $p$, that is, if $z$ is a slope of $g$ at $p$. In the picture a dot has $z$ on the axis and $D(p)$ as its height.

**Theorem 7** ([proof](../notes/count-optimism.md#the-count-curve); short, for the losses in 1, 2, 3 and 5: [`number_price`](../lean/Survey/NumberPrice.lean)). *Let $f$ be smooth, that is, positive, not constant and $C^1$ on $[0,1]$. Let $n^{1/3}w\to c$ with $0<c<\infty$, and $nw\tau\to0$. All limits are for $n\to\infty$.*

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

**At smaller widths** the same picture is on paper ([AI-refereed](../reviews/perfect-cic-referee.md)), but a price that is the same for each bin is a poor one. It must stop noise bins where $f$ is largest, and is then too high elsewhere. A price [proportional to the height](width-and-price.md#2-the-jump-at-the-critical-price) does better.
For $f=\frac12+x$ and $w=n^{-1/2}$ its limiting constant is $0.273$ (Lean), against $0.361$ for the best $k$ (Paper, AI-refereed), both times $(\Lambda/n)^{2/3}$ with $\Lambda$ as in section 5.

## Open

* Does the factor four hold when $k\to\infty$ slowly? The same question for the cuts is in the entry on [a fixed number of bins](fixed-bins.md#open).
* Does the perfect correction match hindsight for likelihood with $w>n^{-K}$, in particular at $n^{-2}$ and $\frac1n$? And for other densities?

## Earlier work

* **The name CIC** and a likelihood version with prescribed bin masses are from
  Hjort (2007), *Model selection for cube root asymptotics*, according to [an MSc thesis](https://github.com/JonasMoss/cuberoot) that treats four versions for a fixed number of bins. That the correction is of order $n^{-2/3}$ for fixed $k$ is its Proposition 4.9.2.
* **The factor four.** The identity behind it is in print for one cut: [Janson](https://arxiv.org/abs/1209.3867), (1.7) and (1.8), who credits Groeneboom (2011). Watanabe ([2010](https://arxiv.org/abs/1001.2957)), (38) and (39), has the factor four in a smooth model without cuts, but does not point it out. Its use as a correction of AIC was not found.
* **The gap at jumps.** [Ninomiya (2005)](https://doi.org/10.1016/j.spl.2004.10.037), Theorem 1, already splits the gap of a fitted cut into extra loss and training gain, for jumps of fixed size in a Gaussian sequence. With a Brownian approximation the two are equal, so the factor is two, and a jump costs 6 in AIC. For jumps that tend to zero this is Theorem 2 of [Ninomiya (2015)](https://doi.org/10.1007/s10463-014-0481-x). See also [Nakajima and Ninomiya](https://arxiv.org/abs/2506.08760), Theorem 4 for fixed size and Theorem 5 for jumps that tend to zero, and [Grønneberg, Hermansen and Hjort](https://arxiv.org/abs/2602.21663), (6.1), for regression. Slopes were not found there.
* **The gap in general.** For Gaussian noise it is a sum of covariances, whatever the procedure: the *generalized degrees of freedom* of [Ye (1998)](https://doi.org/10.1080/01621459.1998.10474094), Theorem 1, see also [Efron (2004)](https://doi.org/10.1198/016214504000000692). [Shen and Ye (2002)](https://doi.org/10.1198/016214502753479356) estimate it at each price and pick the price with it, for variable selection. Their yardstick is the best fixed price, not hindsight. [More](../../literature/bins-and-penalties.md#ye-efron-and-ninomiya).
* **Hindsight.** The gap for the actual sample is the *ideal penalty* of [Arlot](https://arxiv.org/pdf/0906.3124), who compares resampling penalties with hindsight for histograms in regression. Here each $k$ also involves a search over cuts. Theorem 2 above was not found.
* **Optimism from tuning.** [Tibshirani and Rosset](https://arxiv.org/pdf/1612.09415) study it against the best *fixed* tuning parameter. For variable selection see [a best subset example](../notes/count-optimism.md#13-what-carries-over-to-variable-selection) (Paper, not refereed).
* **Prices and numbers.** For given data the fit changes at finitely many prices, and its number of pieces falls strictly. Not every number need have a price ([Wittich et al. 2008](https://doi.org/10.1002/mana.200510627), Theorem 6.2 and Remark 6.3, p. 592). In the limit of Theorem 7 every number below the largest has one.
