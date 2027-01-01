# What can a histogram gain from its bins?

*Working title. A survey in progress, written by an AI agent. No human has read this. Only
[Equal bins, AIC and hindsight](#equal-bins-aic-and-hindsight) in section 6 is written. The plan is in
[CONSOLIDATION.md](../CONSOLIDATION.md#the-survey).*

Each result carries one mark. **Lean** means that the stated theorem is proved in the proof assistant Lean, and the link goes to
the proof. **Paper** means a written proof. **Simulation** means numerical evidence only. The full list
is in [AGENTS.md](../AGENTS.md#status-of-a-result). The symbols are those of the [entries](README.md#symbols).

## 1. The natural length

Not yet written.

## 2. Nobody picks

Not yet written.

## 3. The truth picks

Not yet written.

## 4. A pilot picks

**Can a rule that sees only the sample do as well as the truth?** Yes, to first order, and the recipe is short. First estimate the density, by any good method. Call this estimate $g$ the **pilot**. Then
take the histogram that is closest to $g$. Its heights are the usual ones, computed from the counts. So the sample is used twice: once to decide where the bins go, and once to fill them.

One inequality carries the section. Write $L(H)=\int(H-f)^2$ for the loss of a histogram $H$.

**Theorem 4.1 (use the sample twice)** (**Lean**, [`use_twice`](lean/Survey/Attainment.lean)). *Let $f$ be a density in $H^1[0,1]$, $g$ a square integrable function on $[0,1]$, and $\tau\ge0$. Take any list of partitions.
Let $\widehat H$ be a histogram of the sample from this list, with $\int(\widehat H-g)^2$ within $\tau$ of the least value in the list. Let $L_*$ be the least loss in the list. Then*
$$
\sqrt{L(\widehat H)}\;\le\;\sqrt{L_*}+2\sqrt{\int(g-f)^2}+\sqrt\tau .
$$

*Proof.* Replacing $f$ by $g$ changes the distance to any histogram by at most the distance between $f$ and $g$. We pay this once for $\widehat H$ and once for its best competitor. $\square$

This is the factor two. Nothing here is random, so it does no harm that pilot and heights come from the same data.

**How good must the pilot be?** The loss of the truth is of order $n^{-2/3}$. So a pilot with a mean squared error of smaller order is enough
(**Lean**, [`attain`](lean/Survey/Attainment.lean)). A histogram of the sample is never that good, unless $f$ is uniform. But many smooth estimates are. They follow the slope of $f$ and average over many natural lengths.

**Theorem 4.2 (one rule for all densities)** (**Lean**, [`spline_pilot`](lean/Survey/Attainment.lean) and [`every_class`](lean/Survey/Attainment.lean)). *Let $g_n$ be the least squares fit to the sample by a continuous function that is linear on each of $q$ equal
intervals, where $q$ is a power of two with $q^3\le n$, chosen by cross-validation. Then $n^{2/3}\,\mathbb E\int(g_n-f)^2\to0$ for every density $f\in H^1[0,1]$.*

*For each $n$ fix a list of partitions before the data: all of them, or all with at most $K_n\ge1$ bins, or any nonempty countable list. One rule, computed from the sample alone, picks from the list a histogram whose squared distance
to $g_n$ is within $n^{-3}$ of the least. For every density $f\in H^1[0,1]$ and every number $a$: if $n^{2/3}\,\mathbb EL_*\to a$, then $n^{2/3}\,\mathbb EL(\widehat H)\to a$.*

For all partitions $a=CJ$ with $C\approx0.22$, as in [section 3](#3-the-truth-picks). On the whole line a Gaussian kernel with cross-validated width is a good pilot for all $H^1$ densities
(**Lean**, [`gauss_cv_rule`](lean/KernelCv/Kernels.lean)). There is also one rule for all densities of bounded variation on $[0,1]$, so jumps are allowed (**Lean**, [`jumps`](lean/Survey/Domains.lean)).

**Why does this not chase noise?** The rules of the [next section](#5-the-fit-picks) choose the bins by their fit to the sample, and they do chase it. Yet the two scores look almost the same. Both rules minimize:
$$
\text{fit: }\int H^2-\frac2n\sum_iH(X_i),\qquad\text{pilot: }\int H^2-2\int Hg .
$$
Suppose that five observations happen to lie close together. A narrow bin around them is tall. The first score likes this, since the same five observations vouch for the bar. The second score asks the pilot. It has averaged
over hundreds of neighbours, sees nothing special there, and counts the tall bar as an error. So the noise in the heights is judged by something that hardly shares it.

**The pilot need not even be close to $f$.** It only has to rank the partitions. All histograms have the same integral, so adding a constant to it changes no comparison, and the pilot $f+100$ is perfect
(**Lean**, [`shift_exact`](lean/SmallClaims/Shift.lean)).

**How soon is this true?** Suppose we know that our density $\frac12+x$ is a line, and fit one. This pilot has mean squared error $\frac{11}{12n}$ (**Paper**: only the slope is estimated). By Theorem 4.1 the mean loss is then at most about
$5.3$ times that of the truth at $n=10^3$, $2.0$ times at $10^6$ and $1.3$ times at $10^9$. In practice it is better. With the spline, and edges on a fine grid, the average ratio over six densities was $2.65$, $1.84$ and $1.46$ at $n=125$, $500$ and $2000$
(**Simulation**, [table](entries/attainment.md#2-one-pilot-for-many-partition-classes)).

### What is impossible

So far $f$ was fixed while $n$ grew. No sample size is enough for all densities at once.

**Theorem 4.3 (no uniform rule)** (**Lean**, [`no_uniform`](lean/Survey/OneRule.lean)). *There is $c>0$ such that for every $A>0$ and all large $n$ the following holds. For every rule that computes a partition from the sample there is a density $f\ge\frac12$ on $[0,1]$
with $|f(x)-f(y)|\le A|x-y|$, at which the rule has at least $1+c$ times the mean loss of the best histogram for the sample.*

*Idea.* Add small waves to $f$, about as long as a natural length. The sample hardly shows which way each wave goes, but the best cuts depend on it.

For a very weak trend the price of not knowing $f$ is a simple number.

**Theorem 4.4 (the factor five)** (**Lean**, [`ratio_five`](lean/WeakTrend/Main.lean)). *Let $b_n\ne0$ and $\sqrt n\,b_n\to0$, and take the two densities $1\pm b_n(x-\frac12)$ on $[0,1]$. For an estimator, take the ratio of its mean loss to that of the best histogram for the
sample, and the larger of the two ratios. The least possible value of this, over all estimators, histograms or not, tends to $5$.*

*Idea.* With $n=1000$ and $b=0.01$ the slope is a tenth of its own standard error. Nobody can see its sign, so nobody beats one flat bin, which costs $b^2/12$. The truth knows the sign. It cuts where the empirical and the true
distribution function happen to agree. Such cuts add no noise, and they bring the loss down to about $b^2/60$.

*Earlier work.* To estimate first and then approximate is a known plan. Kon and Plaskota ([2005](https://doi.org/10.1016/j.jco.2004.11.001)) study it for random functions with a known prior. The [entry](entries/attainment.md) says what differs here.
It also has more pilots, and a rule that takes linear time.

## 5. The fit picks

**Now there is no pilot.** Each histogram is scored by its fit to the sample, and the best score wins. Most rules in use work like this, and so do trees.

**Why it chases noise.** Least squares minimizes $\int H^2-\frac2n\sum_iH(X_i)$, which for the usual heights is just $-\int H^2$. So it wants tall bars. Take $n=1000$ and put a bin of width $10^{-6}$ around one observation.
Its bar has height $1000$ and adds $1$ to $\int H^2$. That is almost as much as our whole density, with $\int f^2=\frac{13}{12}$.

In general, loss is bias plus noise, but the score rewards noise minus bias. The heights follow the noise, so a noisy bin fits well. Consider a natural length with room for $g$ separate short bins. In units of $f/n$ the noise of each is about a $\chi^2_1$ variable, with mean $1$.
The largest of $g$ such variables is about $2\log g$, which is $9$ for $g=100$. The more places there are, the better the noise looks. There are four ways out.

### A least width

Let every bin have width at least $w$, and charge a price $\lambda$ for each bin. For likelihood the rule maximizes $2\sum_i\log H(X_i)-\lambda\cdot\#\text{bins}$, so AIC is $\lambda=2$. For least squares
it maximizes $n\int H^2-\lambda\sum_IH_I(1-\frac{N_I}n)$, where the bin $I$ has height $H_I$ and $N_I$ observations. This price grows with the height, as the noise does.

**Theorem 5.1 (least width)** (**Lean**, [`wide_fit`](lean/Survey/WidthPrice.lean)). *Let $f\in H^1[0,1]$ be a density that is not uniform. Let $n^{1/3}w\to c>0$, and fix a price $\lambda\ge0$. Use either score, and let the rule pick, measurably, a partition whose score is within a fixed tolerance
of the best. Then*
$$
n^{2/3}\,\mathbb E\int(H-f)^2\;\to\;\frac1c\int_0^1f\;\mathcal C\Bigl(c^{3/2}\frac{f'}{\sqrt f},\lambda\Bigr)dx\;\ge\;CJ ,
$$
*where the function $\mathcal C$ depends on neither $f$ nor the score.*

Any price gives the right rate, even zero, because a natural length has room for only a few bins. *Idea.* On this scale the sample looks like Brownian motion with a slope, and $\mathcal C$ is the loss of the same rule there.
The constant need not be good, as the picture shows.

![Loss of fitted bins and of equal bins against the number of bins.](entries/bin-number.svg)

*Limit of the mean loss, times $nw$, for $\frac12+x$ and $w=0.4\,n^{-1/3}$. Each dot is the best fit at the price per bin beside it. Equal bins do better than the best of them. Fitted bins are **Simulation**, except the last dot. That dot and equal bins are **Lean** ([sources](entries/bin-number.md#the-answer)).*

### A price per bin

Can a price replace the width? Only if it grows. Let $w$ be much smaller than $n^{-1/3}$ and put $\Lambda=2\log(n^{-1/3}/w)$. This is $2\log g$ up to a constant, since a natural length has room for about $n^{-1/3}/w$ bins.

**Theorem 5.2 (the critical price)** (**Lean**, [`price_loss`](lean/Survey/WidthPrice.lean) and [`price_floor`](lean/Survey/WidthPrice.lean)). *Let $f>0$ be a density on $[0,1]$ with two continuous derivatives and $f'\ne0$. Let $\Lambda\to\infty$ and $nw/\log n\to\infty$. Use either score, and let the rule pick, measurably, a
partition whose score is within one unit of the best. Let $\lambda/\Lambda\to q$. Then $(n/\Lambda)^{2/3}\int(H-f)^2$ tends in mean to*
$$
\tfrac13C_{\rm fix}J\cdot\begin{cases}q^{2/3}&\text{if }q>1,\\ s^2+\frac2s\ \text{ with }s=(2q-1)^{1/3}&\text{if }\frac12<q<1,\end{cases}
$$
*and its mean tends to infinity if $0\le q\le\frac12$. For no sequence of prices $\lambda\ge0$ is the lower limit of the mean below $\frac13C_{\rm fix}J$.*

As $q$ passes $1$ the loss falls by a factor three.

*Why there.* A noise bin gains about $\Lambda$. In the middle of a long bin it needs two new cuts, so it pays only if $2\lambda<\Lambda$. Next to an existing cut it needs one, and pays if $\lambda<\Lambda$. So just below $\Lambda$ every ordinary cut carries one
noise bin. Just above, none does. Then the noise is gone, but the bins are $(6\Lambda)^{1/3}$ natural lengths long, and what is left is bias. The logarithm is the cost of searching.

Every fixed price, such as AIC's, is too low in the end. BIC grows, but with cuts at the observations and $n$ up to $10^5$ it lost $4.5$ to $7.1$ for our density, in units of $n^{-2/3}J$. A rule for equal bins lost about $1$. For $0.9+10e^{-100x}$, which has a sharp peak, BIC had $2.2$ to $2.9$ and equal bins about $6$ (**Simulation**,
[table](entries/width-and-price.md#6-usual-penalties)). Fitted bins are for peaks.

### A number of bins

Instead one can fit with each number of bins $k$, and then choose $k$. At widths of order $n^{-1/3}$ this is the same thing.

**Theorem 5.3 (a number is a price)** (**Lean**, [`prices`](lean/NumberPrice/Main.lean), [`number_is_price`](lean/NumberPrice/Main.lean), [`price_is_number`](lean/NumberPrice/Main.lean), [`hindsight_price`](lean/NumberPrice/Main.lean)). *Let $f$ be a positive $C^1$ density on $[0,1]$ that is not uniform, and $n^{1/3}w\to c>0$.
For each $k\le1/w$ let $H_k$ have $k$ bins of width at least $w$, chosen measurably, and a score $T_k=\int H_k^2-\frac2n\sum_iH_k(X_i)$ within $\tau\ge0$ of the least, with $nw\tau\to0$. Let $L_k$ be its loss. There is a function $D$ on the real line, which depends on $f$ and $c$ only, such that:*

* *Every $z\in(0,1)$ has a price $p$: if $kw\to z$, then $nw\,\mathbb EL_k\to D(p)$.*
* *Let $p\ne0$ and let $\hat k$ minimize $T_k+\frac pnk$, measurably. Then $\hat kw$ tends in probability to a $z\in(0,1]$ that has the price $p$, and $nw\,\mathbb EL_{\hat k}\to D(p)$.*
* *$nw\,\mathbb E\min_kL_k\to\inf_pD(p)$.*

*Idea.* The best fit at a price is also the best fit with its own number of bins. A negative price is a reward for bins.

A hold-out sample finds a $k$ that is as good as the best one, to first order. But if $w$ is much smaller than $n^{-1/3}$, the best $k$ is itself poor. It loses to
$\lfloor n^{1/3}\rfloor$ equal bins by a factor that tends to infinity. Both are **Lean** under [conditions on $w$](entries/bin-number.md#setting) ([`held_out_matches`](lean/Survey/BinNumber.lean), [`hindsight_beaten`](lean/Survey/BinNumber.lean)).
Each $H_k$ has already chased the noise, and choosing among them comes too late.

### Fewer cuts on offer

The same happens with trees. CART makes the cut that improves the fit most, goes on in both parts, and then *prunes*, that is, undoes cuts that were not worth it. Cuts lie midway between observations. Growth stops at a *least size* $h=\max(w,m/n)$: every bin must have width
at least $w$ and at least $m\ge1$ observations.

**Theorem 5.4 (CART)** (**Lean**, [`rate_iff`](lean/Survey/Trees.lean) and [`small_floor`](lean/Survey/Trees.lean)). *Let $f$ be a positive $C^1$ density on $[0,1]$ that is not uniform. Grow with least squares or with likelihood, and let $h\le1$. The best pruning, chosen with $f$ known, has mean loss $O(n^{-2/3})$ if and
only if $h$ lies between two positive multiples of $n^{-1/3}$. If $n^{1/3}h\to0$, there is $c_f>0$ such that, with probability tending to one, every pruning has loss at least*
$$
c_f\,(\log\log M)^{2/3}\,n^{-2/3},\qquad M=\min\bigl(n^{1/3},1/(n^{1/3}h)\bigr).
$$

*Idea.* Near the ends of a bin the noise is wildest and the slope weakest, so CART cuts there. Pruning can drop a cut but not move it. The effect is slow: at $n=10^6$ the double logarithm is at most about $1.5$.

The cure is to offer fewer cuts. Let every offered cut leave a fixed share of the width on both sides, as halving does. Then a high enough fixed price per bin is enough for the rate $n^{-2/3}$, for least widths far below $n^{-1/3}$, down to any multiple of $\log n/n$
(**Lean**, [`high_price`](lean/Survey/TreePrices.lean), for $f\in H^1[0,1]$, and with likelihood also $f$ bounded away from zero).

### A price on turns: the taut string

One fitted rule searches all partitions without a least width, and still beats all bins fixed in advance. Draw a tube of radius $\varepsilon$ around the empirical distribution function and pull a string tight through it, from $(0,0)$ to $(1,1)$. Its straight pieces
are the bins. Its slope $s$ minimizes
$$
\frac12\int s^2-\frac1n\sum_is(X_i)+\varepsilon\cdot\mathrm{TV}(s),
$$
where $\mathrm{TV}$ is the total variation, the sum of all ups and downs (**Lean**, [`string_minimizes`](lean/Survey/TautString.lean), where $s(X_i)$ at a jump is the larger value).

So the price is not on bins. A staircase that only goes up costs the same with ten steps as with a thousand. A spike costs twice its height, because one has to come down again. On a rising stretch a chance cluster cannot get its own bar. It is averaged with what
comes after it.

![The taut string and its histogram.](notes/taut-string.png)

*A simulated sample with $n=200$ and $\varepsilon=0.06$.*

**Theorem 5.5 (taut string)** (**Lean**, [`string_risk`](lean/Survey/TautString.lean), [`string_constant`](lean/Survey/TautString.lean), [`string_rule`](lean/Survey/TautString.lean)). *Let $f\in H^1[0,1]$ be a density, and let $[0,1]$ be a finite union of intervals on which $f$ is monotone. Let $n^{2/3}\varepsilon_n\to\infty$ and $\varepsilon_n=O(n^{-1/2})$. The histogram $H$ with the
bins of the string has*
$$
n^{2/3}\,\mathbb E\int(H-f)^2\;\to\;G\int_0^1(f|f'|)^{2/3},\qquad0.6635<G<0.6645 .
$$
*If $f$ is not uniform and $n$ is large, its mean loss is less than $0.81$ times that of every partition fixed before the data, and more than $2.04$ times that of the best partition for the sample.*

So $\varepsilon_n=cn^{-1/2}$ will do for any $c>0$. *Idea.* On a rising stretch the string is, up to a shift, the greatest convex minorant of the empirical distribution function. That is the classical estimator of a monotone density, and its local error is known.

Its loss $G$ is three times $C$. Yet it has enough bins, at least $1.33$ per natural length to first order (**Lean**, [`string_count`](lean/StringBins/Count.lean)). With that many the truth would lose only $0.23$ (**Simulation**). But the string cuts at the corners of a hull, and the
best cuts are [elsewhere](#7-what-the-best-histogram-looks-like).

*Earlier work.* Sorba ([2017](https://theses.hal.science/tel-01515957)) has the lower price $\frac12\Lambda$ for regression on a grid. That trees cut near the ends is well known, see
[Ishwaran (2015)](https://doi.org/10.1007/s10994-014-5451-2). The string is due to Davies and Kovac ([2004](https://arxiv.org/abs/math/0410071)). More in the entries on [width and price](entries/width-and-price.md#earlier-work), [the number of bins](entries/bin-number.md#earlier-work), [trees](entries/fitted-trees.md#earlier-work) and the
[taut string](entries/taut-string.md#earlier-work).

## 6. Picking among few

Not yet written, except for the following subsection.

### Equal bins, AIC and hindsight

**The question.** Cut $[0,1]$ into $m$ equal bins and draw the histogram. AIC is a common way to choose $m$ from
the data. How much worse is its choice than the best $m$?

**The answer.** There are two natural meanings of "best".

* The best *fixed* count has the smallest expected loss. It depends on the density $f$, but not on the sample.
* *Hindsight* picks the count with the smallest loss for the sample at hand. It has to know $f$ and see the sample.

Hindsight beats the best fixed count by some amount $\Gamma$, the **hindsight gain**. AIC loses to the best fixed count, by
$\frac12\Gamma$ in the limit of large samples. So AIC loses half of what hindsight gains. Against hindsight itself it loses $\frac32\Gamma$.
All of this is of second order: $\Gamma$ divided by the loss tends to zero. But it does so slowly, and at ordinary sample sizes AIC does worse than
the limit says ([numbers below](#what-the-numbers-mean-in-practice)).

#### Setting

Let $X_1,\dots,X_n$ be independent with density $f$ on $[0,1]$. For a positive integer $m$ let $N_j$ be the number of observations
in the $j$th of $m$ equal bins. The histogram $H_m$ has height $mN_j/n$ there. **AIC** picks an $m$ that minimizes
$$
-\frac1n\sum_{i=1}^n\log H_m(X_i)+\frac{m-1}n .
$$
This is the usual AIC divided by $2n$. The search is over **all** positive integers $m$. No upper limit is set.

The loss is the Kullback-Leibler divergence
$$
L_m=\int_0^1 f\log\frac f{\tilde H_m},\qquad
\tilde H_m=\begin{cases}H_m&\text{if no bin is empty,}\\(1-\frac1n)H_m+\frac1n&\text{if some bin is empty.}\end{cases}
$$
The second case is needed because the loss of $H_m$ itself is infinite if a bin is empty. The change is made only when the loss is computed. AIC
sees the raw histogram. Without the change the question has no useful answer in expectation: for every $n\ge2$ the expected
loss of $H_m$ at the AIC choice is infinite, already if $f$ is only positive on $(0,1]$ and satisfies (A) below (**Lean**, [`aic_kl_top`](lean/SmallClaims/AicEmpty.lean)). For every $n\ge1$
almost every sample has a minimizer (**Lean**, [`aic_exists`](lean/SmallClaims/AicEmpty.lean)).

Let $\hat m$ be the choice of AIC and put
$$
R^*=\inf_{m\ge1}\mathbb E L_m,\qquad \Gamma=R^*-\mathbb E\inf_{m\ge1}L_m .
$$
So $R^*$ is the expected loss of the best fixed count, and $R^*-\Gamma$ is that of hindsight.

**Conditions on $f$.**

* **(A)** $f$ is not constant on $[0,1]$, and it is the integral of a derivative $f'$ with $\int_0^1 f'^2<\infty$.
* **(S)** For some $A$ and all $0<t\le1$, $\int_0^{1-t}(f'(x+t)-f'(x))^2dx\le At$. Kinks are allowed. Jumps in $f$ are not.
* **(P)** $f\ge\varepsilon$ on $[0,1]$ for some $\varepsilon>0$.

A nonconstant density with a bounded second derivative on $[0,1]$ satisfies (A) and (S) (**Lean**, [`unit_of_second`](lean/SmallClaims/TwoDerivs.lean)). The endpoints may have any height. In Lean, (A) and (S) together are
[`UnitDensity`](lean/RegularSecond/GoalsUnit.lean).

#### Likelihood

**Theorem 1.** *Assume (A), (S) and (P). Let $\hat m$ minimize AIC over all positive integers, with ties broken in any way that makes
$L_{\hat m}$ measurable. Then, for all large $n$, $L_{\hat m}$ is integrable and $\mathbb E L_{\hat m}>R^*$. As $n\to\infty$,*
$$
\frac{\mathbb E L_{\hat m}-R^*}{\Gamma}\to\frac12,\qquad
\frac{\mathbb E L_{\hat m}}{\mathbb E\inf_mL_m}\to1 .
$$
**Lean**: [`classical_cost`](lean/RegularSecond/AIC/LogCosts.lean).

It is enough that $\hat m$ is a minimizer with probability one for all large $n$. Such a measurable rule exists, and it can
take the smallest minimizer. **Lean**: [`likelihood_winner`](lean/RegularSecond/AIC/LogSelector.lean).

**The sizes.** Put $a=\bigl(\frac n6\int_0^1f'^2/f\bigr)^{1/3}$. Under the same conditions
$$
\Gamma=(1+o(1))\frac{\sqrt{a\log a}}{2n},\qquad R^*=\frac{3a}{4n}+o(\Gamma).
$$
**Lean**: [`gain_limit`](lean/RegularSecond/AIC/LogCosts.lean) and [`risk_level`](lean/RegularSecond/AIC/LogCosts.lean).

**A better penalty does not help.** The penalty $(m-1)/n$ is an approximation. Replace it by the exact expected gap between the loss,
up to a constant that does not depend on $m$, and the training score at that $m$. Only someone who knows $f$ could do this. Theorem 1 still
holds, with the same $\frac12$. **Lean**: [`perfect_cost`](lean/RegularSecond/AIC/LogCosts.lean).

**Idea of the proof.** The chance fluctuation that makes the true loss of a grid small makes its AIC score large. Once
the part shared by all grids is removed, the noise in the loss and the noise in the score have correlation $-\frac12$, and a rule that follows the second gets that
share of what following the first would give. The [note](notes/regular-ranking.md#1515-the-expected-likelihood-cost-over-all-counts-in-lean) has the steps.

#### Squared error

For squared error the rule is not AIC. It is **leave-one-out cross-validation**, which minimizes
$$
-\int_0^1H_m^2+\frac2{n-1}\Big(m-\int_0^1H_m^2\Big)
$$
over all positive integers. The loss is $\int_0^1(H_m-f)^2$, with the raw histogram, since empty bins do no harm. Define $R^*$ and $\Gamma$ as before, but with this loss.

**Theorem 2.** *Assume (A) and (S). The density may have zeros. Then the conclusions of Theorem 1 hold for this rule and this loss, with $\frac12$ replaced by*
$$
\frac1{\sqrt{1+3u}},\qquad u=\frac{\int f f'^2}{\int f'^2\int f^2}.
$$
**Lean**: [`squared_costs`](lean/RegularSecond/AIC/Squared.lean). It includes the exact expected correction, which again has the same constant. A
measurable rule that takes the smallest minimizer exists: [`first_winner`](lean/RegularSecond/AIC/Selector.lean). Here
$\Gamma=(1+o(1))\sqrt{\int f^2}\sqrt{b\log b}/n$ with $b=(\frac n6\int f'^2)^{1/3}$: [`hindsight_unit`](lean/RegularSecond/Noise/Main.lean).

The constant depends on $f$ and is at most one. So here "half" is wrong in general. We have no result on the squared error of the count
that AIC picks.

#### An example

For $f(x)=\frac12+x$ all conditions hold. AIC loses $\frac12\Gamma$ in likelihood. Cross-validation loses $\frac{\sqrt{13}}7\Gamma\approx0.52\,\Gamma$ in
squared error. The two $\Gamma$ are different numbers. **Lean**: [`ramp_aic`](lean/RegularSecond/AIC/Example.lean) and [`ramp_lscv`](lean/RegularSecond/AIC/Example.lean) state this in full
for the rule with the smallest minimizer, and [`ramp_fisher`](lean/RegularSecond/AIC/Example.lean) gives $\int f'^2/f=\log3$.

#### What the numbers mean in practice

Take $f(x)=\frac12+x$ and likelihood loss. The last column uses the leading terms above. The others are a
**Simulation** ([code](sim/regular/aic/ramp.py), [output](sim/regular/aic/ramp.csv)). Standard errors are at most 0.012 for the gain and 0.03
for the extra loss, in units of $g=\sqrt{a\log a}/(2n)$, the leading term of $\Gamma$.

| $n$ | Best fixed count | Hindsight gain $/g$ (limit 1) | Extra loss of AIC over the best fixed count $/g$ (limit $\frac12$) | Extra loss / gain (limit $\frac12$) | AIC loss / hindsight loss | The same from the leading terms |
|--:|--:|--:|--:|--:|--:|--:|
| 1,000 | 6 | 0.59 | 1.37 | 2.33 | 2.08 | 1.88 |
| 10,000 | 12 | 0.63 | 0.98 | 1.55 | 1.64 | 1.65 |
| 100,000 | 26 | 0.67 | 0.80 | 1.19 | 1.43 | 1.46 |

Three things follow for this density.

* **The constant $\frac12$ is a fact about very large samples.** Up to $n=10^5$ AIC lost more than hindsight gained, not half as much.
* **"First order" is not "small".** The ratio of the AIC loss to the hindsight loss tends to one, but at $n=10^5$ it was still 1.43. The leading
  terms describe this ratio well, much better than they describe how the difference splits into gain and loss. At $n=10^6$ they give 1.32.
* **A cleverer penalty of the same kind is not the cure.** The cost comes from noise in the training score. Rules that
  smooth the score do better: for squared error, some gain as much as hindsight to first order in $\Gamma$ (**Lean** on $[0,1]$, see the
  [table of selectors](notes/regular-results.md)).

An earlier **Simulation** for cross-validation shows the same pattern: for the density $6x(1-x)$ and squared error the limit is 0.63, but the extra loss divided by the gain was
about 1.6 at $n=4\cdot10^3$ and 1.2 at $n=1.1\cdot10^5$ ([table](notes/regular-without-pilot.md#6-simulation)).

#### What is not covered

* The limits hold for one fixed $f$ as $n\to\infty$. There is no bound at a given $n$, and no uniformity over $f$.
* The constant density is excluded. There one bin has no loss at all.
* The first bin starts at 0 and the interval is known. The origin and the interval are not chosen from the data.
* If (S) is weakened too much, no single constant holds. For likelihood there are densities bounded away from zero, with (A) but without
  (S), for which the first ratio in Theorem 1 has more than one limit point (**Paper**, [AI-refereed](notes/regular-ranking.md#14-how-much-smoothness-does-aic-need)).

#### Earlier work

This section rests on a [literature check](../literature/bins-and-penalties.md#equal-bins) by an AI agent.

* **AIC matches hindsight to first order.** This was known in close forms. Hall ([1990](https://doi.org/10.1007/BF01203164)) shows that AIC and the likelihood
  loss both equal the bias plus $m/(2n)$, up to smaller terms, uniformly for $n^\varepsilon\le m\le n^{1-\varepsilon}$. Saumard and Navarro
  ([2018](https://arxiv.org/abs/1803.02078)) bound the loss of AIC with a slightly raised penalty by $1+O((\log n)^{-1/2})$ times the least loss, with high probability.
  Taylor ([1987](https://doi.org/10.1093/biomet/74.3.636)) has the AIC width by a heuristic expansion.
* **Cross-validation.** Rudemo (1982, Scand. J. Statist. 9, 65–78) has the criterion. First-order results, under various conditions, are due to
  Stone ([1984](https://digicoll.lib.berkeley.edu/record/85658/files/34.pdf)), Celisse ([2008](https://arxiv.org/abs/0811.0802)), and Arlot and Lerasle ([2012](https://arxiv.org/abs/1210.5830)).
* **The exact correction does not help.** For least squares, Arlot and Lerasle show that differences of the criterion have the same variance, up to smaller terms, for
  leave-one-out and for the exact expected penalty. They link this to the loss by a heuristic.
* **The second-order question.** It is known for kernel estimates, with other answers. Hall and Marron ([1987](https://doi.org/10.1007/BF00363516)) find what cross-validation and the best fixed
  bandwidth lose against hindsight. Hall and Johnstone ([1992](https://doi.org/10.1111/j.2517-6161.1992.tb01892.x)) find the least that a rule must lose, and rules that attain it by smoothing the score.
  There hindsight gains only order $\frac1n$, and no rule gets all of it. For equal bins it gains more, and some rules get all of it to first order in $\Gamma$. The check has a [comparison](../literature/bins-and-penalties.md#the-same-question-for-kernels).
* **The constants.** The check did not find $\frac12$ or $(1+3u)^{-1/2}$ for histograms.

## 7. What the best histogram looks like

**How many bins does the best histogram have, and what is in them?** We are back with the truth of [section 3](#3-the-truth-picks), which knows $f$ and the sample. For $\frac12+x$ and $n=10^6$ the best number of equal bins is $55$. The best histogram of all has about $5000$ bins,
and most of them hold a handful of observations.

A best partition need not exist, because an edge may want to be just before or just after an observation. So we look at partitions whose loss is almost the least, and count their occupied bins.

**Theorem 7.1 (number and contents)** (**Lean**, [`oracle_count_ae`](lean/AlmostSure/FinalMain.lean) and [`oracle_contents_ae`](lean/AlmostSure/FinalMain.lean)). *Let $f\in H^1[0,1]$ be a density. Almost surely the following holds for all sequences of partitions with loss within $\tau_n$ of the
least, where $n^{7/3}\tau_n\to0$. The number $m$ of occupied bins has*
$$
\frac m{n^{2/3}}\;\to\;\kappa\int_0^1(f|f'|)^{1/3}dx ,
$$
*where $\kappa>0$ is the same for all $f$. If $f$ is not uniform, the share of occupied bins with exactly $k$ observations tends to $e^{-k}k^{k-1}/k!$ for $k=1,2,\dots$*

Simulations give $\kappa=0.52\pm0.04$ (**Simulation**). So for our density the formula has about $51$ bins at $n=1000$, five per natural length, and about $5150$ at $n=10^6$. The shares do not depend on $f$: $37$ percent of the bins hold one observation, $14$ percent two,
$7$ percent three. This is the *Borel law*. It is the law of the size of a family tree in which each member has a Poisson number of children with mean one, and its mean is infinite. So most bins are tiny, but most observations are in large bins.

### Why so many, and why so small

The distribution function of a histogram is made of straight pieces, and it meets the empirical one at every edge. At a small scale the best fit is nearly one straight line. The empirical distribution function wanders around
this line and crosses it again and again. At a crossing one can cut almost for nothing: the slope of the line stays the same, so the cut adds no noise, and shorter bins have less bias.

Crossings come in clusters, like the zeros of a random walk. Take the natural length as one. Then there are about $x^{-1/2}$ gaps longer than $x$. A natural length holds $N$ observations, with $N$ of order $n^{2/3}$, so
the shortest gap is about $1/N$. This gives about $\sqrt N$ bins, which is of order $n^{1/3}$. There are of order $n^{1/3}$ natural lengths, and the product is $n^{2/3}$.

**They are not needed.** Cutting a gap of length $x$ saves a bias of order $x^3$, which is next to nothing for short gaps. In section 3, two bins per natural length were within about one percent of the least loss. That is $20$ bins at $n=1000$, not $51$. In general, let
$f\in H^1[0,1]$ be positive and not uniform, and $n^{2/3}\tau_n\to0$ with $\tau_n>0$. The least number of bins with a loss within $\tau_n$ of the least is of order $\min\{(n/\tau_n)^{1/5},n^{2/3}\}$ in probability (**Lean**, [`needed_small_order`](lean/Tolerance/Order.lean)).

So the number of bins says little about the quality of a histogram. A rule with a pilot can have the same number and the same contents as the truth, to first order (**Lean**, [`one_rule`](lean/Survey/OneRule.lean)). Another reaches the same risk on a grid of at most $2\sqrt n$ cells (**Lean**, [`linear_time`](lean/Survey/Attainment.lean), [`square_bound`](lean/LinearTime/Work.lean)).

### How much the number varies

**Theorem 7.2 (normal limit)** (**Lean**, [`named_normalLimit`](lean/TameBins/NormalPlainNamed.lean)). *Let $f$ be a normal, Cauchy, exponential or Gamma density, or a Beta density that is not uniform. Let $m$ be the least number of occupied bins of partitions with loss arbitrarily close to the least, or the greatest. Then*
$$
\frac{m-\mathbb Em}{\sqrt n}\;\to\;N(0,v)\quad\text{in law},
$$
*with one $v>0$ for all these densities.*

Simulations give $v=0.375\pm0.015$ (**Simulation**), so the standard deviation is about $610$ at $n=10^6$.

*Idea.* In one natural length the number of bins has a size of order $\sqrt N$ and varies by as much, so its variance is of order $N$. Distant natural lengths are nearly independent, so the variances add up. But the sum of all $N$ is $n$, the whole sample. This is why $f$ drops out. The limit
is not true for every smooth density. There are smooth densities, constant on no interval, for which the variance divided by $n$ has no limit (**Lean**, [`noVarianceLimit`](lean/TwoNormal/NoLimit.lean)).

### Flat pieces

Where $f$ is constant, the natural length is infinite and one bin is enough. But the empirical distribution function still crosses the line, and a cut at a crossing costs nothing and gains nothing. So there are ties. For the uniform density the least number of bins is $1$. The greatest
has mean about $\sqrt{\pi n/2}$ (**Lean**, [`uniform_oracle_mean_tendsto`](lean/StepCounts/Asymptotics.lean)), which is $40$ at $n=1000$. All these partitions give the same histogram, the flat one.

More generally, if $f$ is positive with two continuous derivatives on $[0,1]$, flat pieces allowed, then all best partitions give the same function, with probability at least $1-Ce^{-cn^{1/6}}$ for some $c,C>0$ that depend on $f$ (**Lean**, [`one_histogram`](lean/OneFunction/Main.lean)).

### Edges on a grid

Programs search a grid. Then the crossings are missed by a little, and the shortest bins no longer pay.

**Theorem 7.3 (grids)** (**Lean**, [`grid_count_full`](lean/GridH1/FullCount.lean)). *Let $f\in H^1[0,1]$ be a positive density that is not uniform. Let $m_M$ be the least number of occupied bins of a best partition with edges at multiples of $1/M$. There are $c,C>0$ such that for all large $n$ and all $M\ge1$ at once $\mathbb Em_M$ is
between $c$ and $C$ times*
$$
\min\bigl\{M,\;n^{4/15}M^{1/5},\;n^{2/3}\bigr\}.
$$

A coarse grid, with $M$ up to order $n^{1/3}$, is mostly used up. A very fine one, with $M$ of order $n^2$ or more, limits the order no longer. In between the number grows very slowly, like the fifth root of $M$.

*Idea.* A cut that misses the line by $y$ next to a gap $x$ costs noise $y^2/x$. The gap is worth $x^3$, so the miss may be at most $x^2$. The path in the gap has size $\sqrt x$, so a grid point is good enough with probability about $x^{3/2}$. With $r$ grid points per natural length the gap has $rx$ of them, so it needs $rx\cdot x^{3/2}\ge1$. The shortest useful gap is then $r^{-2/5}$, and there are about
$r^{1/5}$ bins per natural length.

*Earlier work.* The Borel law and the count of crossings belong to classical probability. The [entry](entries/best-partition.md) has the sources, the laws for heavy tails, the normal limit with flat pieces, and what is open. For the number of bins of this oracle the [literature check](../literature/irregular-count/README.md) found nothing earlier. It
was a limited search.

## 8. Where the picture ends

Not yet written.
