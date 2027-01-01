# What can a histogram gain from its bins?

*A survey in progress, written by an AI agent. No human has read this. The opening and sections 1 to 3 are written, and a part of section 6.
The plan is in [CONSOLIDATION.md](../CONSOLIDATION.md#the-survey).*

Draw a histogram of $n$ independent observations from a density $f$ on $[0,1]$. Its heights are fixed by the counts. Only the bins are free.
How much does it matter how they are chosen?

The answer depends on two things: **who picks the bins, and from which list of partitions.** For a smooth density most sensible choices have a loss of about a constant times $n^{-2/3}$.
What changes is the constant.

* Someone who knows $f$ but has to pick before the data arrive gets the constant $0.83$.
* Someone who knows $f$ and also sees the data gets $0.22$. That is worth about seven times as many observations.
* This gain is made of many small choices, a few for each stretch of the axis. Allow only a few choices in all, such as the number of equal bins, and it is gone to first order.
* The gain is not reserved for those who know $f$. A rough estimate of $f$ from the same data picks bins that are as good to first order. The common idea, to pick the bins whose histogram
  fits the data best, costs more. The taut string, a rule of this kind with a known constant, gets $0.66$.

The table gives the loss in units of $n^{-2/3}J$, where $J=\int_0^1(f|f'|)^{2/3}$ holds all that depends on $f$. Only equal bins need a second row, because one width cannot suit every place.

| Who picks | From which list | Loss | Section |
|:--|:--|--:|:-:|
| Nobody, the bins are fixed before the data | all partitions | 0.826 | [2](#2-nobody-picks) |
| The truth, which knows $f$ and the sample | the numbers of equal bins | no better than that | [6](#6-picking-among-few) |
| The truth | edges on a list, one per natural length | 0.56 | [3](#3-the-truth-picks) |
| The truth | one cut at a time, never taken back | 0.29 | [3](#3-the-truth-picks) |
| The truth | all partitions | 0.22 | [3](#3-the-truth-picks) |
| A pilot, that is a first estimate of $f$ | all partitions | 0.22 | [4](#4-a-pilot-picks) |
| The fit, with a price on ups and downs (the taut string) | all partitions | 0.664 | [5](#5-the-fit-picks) |

The first and the last number come from proofs. The values $0.56$, $0.29$ and $0.22$ are simulated. That $0.22$ stands for a constant which is the same for every density is proved.

**How to read the marks.** **Lean** means that the stated theorem is proved in the proof assistant Lean, and the link goes to the proof. **Paper** means a written proof, here
always one by an AI agent. **Simulation** means numerical evidence only. The full list is in [AGENTS.md](../AGENTS.md#status-of-a-result). Details and the steps of the proofs are in the
[entries](README.md), which use the same [symbols](README.md#symbols).

## 1. The natural length

**How far can one see?** Take $f(x)=\frac12+x$ and $n=1000$. We use this density throughout. Look at a bin of length $h$ around $x=\frac12$, where $f=1$. Across the bin $f$ changes by $h$. The height of the bin
has a standard error of about $1/\sqrt{1000h}$. In a short bin the noise hides the slope, and in a long bin the slope stands out. The two are equal at $h=0.1$, where both are $0.1$. A bin of this length
holds 100 observations.

In general the change is $|f'|h$ and the standard error is $\sqrt{f/(nh)}$. They are equal at the **natural length**
$$
\ell(x)=\Bigl(\frac{f(x)}{n\,f'(x)^2}\Bigr)^{1/3}=\frac1{\theta(x)\,n^{1/3}},\qquad \theta=\Bigl(\frac{f'^2}f\Bigr)^{1/3}.
$$
It is the distance over which the change in the density stands out from the noise. For $\frac12+x$ and $n=1000$ it grows from $0.08$ at the left end to $0.11$ at the right end, because more observations
mean more noise in the counts. The unit interval holds $n^{1/3}\int_0^1\theta$ natural lengths. That is about 10 here, and 102 for a million observations. Where $f$ is flat the natural length is infinite: there is nothing to see.

![Natural lengths, and a resource shared over them.](notes/bins-per-length.png)

*The density $2x$ with 20 natural lengths. Everything in this survey is counted per natural length: bins, allowed edges, or whatever else is limited. Code: [picture.py](sim/string-budget/picture.py).*

**What a bin costs.** Measure the loss by $\int(H-f)^2$, where $H$ is the histogram. Zoom in until $f$ looks like a straight line and the noise in the counts looks like a Brownian motion $W$. Take a bin of $h$
natural lengths, and let $\Delta W$ be the increase of $W$ over it. In units of $f/n$ the bin costs
$$
\frac{h^3}{12}+\frac{(\Delta W)^2}h .
$$
The first term is the bias, from drawing a flat top on a slope. The second is the noise, with mean 1. Neither $f$ nor $n$ is left in it. So in natural lengths all densities look alike, and a rule
for choosing bins has the same cost per natural length everywhere.

**Adding up.** A natural length at $x$ contributes its cost times $f/n$, and there are $dx/\ell(x)$ of them in $dx$. Now $\frac fn\cdot\frac1\ell=n^{-2/3}\theta f$. Suppose that the rule has a limited resource, say bins,
with $r(x)$ of them per natural length at $x$. Let $\psi(r)$ be its cost per natural length there. Then
$$
n^{2/3}\int_0^1(H-f)^2\;\approx\;\int_0^1\theta f\;\psi\bigl(r(x)\bigr)\,dx. \qquad(1)
$$
If $\psi$ is one number $K$, the right side is $KJ$, since $\theta f=(f|f'|)^{2/3}$. This is where $J$ comes from. For $\frac12+x$ we get $J=0.990$. In this survey a rule is described by its curve $\psi$ or its number $K$.

**What is proved.** Formula (1) has two halves. That a rule really has a local cost is a limit theorem, and each rule needs its own. They follow in the next sections. The other half is a change of units,
and it can be stated once. Let $c(a,b,s)$ be the limiting cost per unit of $x$ where the slope is $a$, the density is $b$, and the rule has $sn^{1/3}$ of its resource per unit of $x$.

**Theorem 1.1 (one formula)** (**Lean**, [`one_formula`](lean/OneFormula/Basic.lean)). *Let $f$ be a density in $H^1[0,1]$. Suppose that $c(a,b,s)=\theta b\,\psi(s/\theta)$ with $\theta=(a^2/b)^{1/3}$, for all $a,b,s>0$. Let
$s(x)>0$ for almost all $x$, and let $c(|f'|,f,s)$ be integrable. Then, with $r=s/\theta$,*
$$
\int_0^1c(|f'|,f,s)\,dx=\int_{f'\ne0}\theta f\,\psi(r)\,dx+\int_{f'=0}c(0,f,s)\,dx .
$$

Here $H^1[0,1]$ means that $f$ is the integral of a derivative with $\int f'^2<\infty$. Corners and zeros are allowed, jumps are not. The last term is the noise that a rule pays on flat stretches. It is zero for the truth, which
can use one long bin there. The theorem proves no limit for any histogram. Its use is that only $\psi$ has to be found for each new rule, and
that different rules can be drawn in one picture ([all of them](entries/oracle-loss.md#one-formula)).

**Other losses.** With a weight $v$ in the loss, $\int v(H-f)^2$, each natural length counts $v$ times as much and nothing else changes. For the best partition of the sample this is proved for every continuous $v>0$
(**Lean**, [`oracle_weighted`](lean/LossWeight/Main.lean)). With $v=1/f$ every natural length counts the same. This is also what one expects for likelihood, where the loss is close to
$\frac12\int(H-f)^2/f$, but there it is proved [for some rules only](simplify/natural-length.md).

## 2. Nobody picks

**The classical histogram has its bins fixed before the data.** The best case is a statistician who knows $f$, chooses a partition from that, and then draws the sample. Nobody has looked at the
observations, so each bin pays the average noise. A bin of $h$ natural lengths costs $\frac{h^3}{12}+1$, which is
$$
\frac{h^2}{12}+\frac1h\quad\text{per natural length.}
$$
This is least for $h=6^{1/3}\approx1.8$ natural lengths, and the least value is
$$
C_{\rm fix}=\tfrac32\,6^{-1/3}=(3/4)^{2/3}\approx0.8255 .
$$
One third of it is bias and two thirds are noise.

So the best bins are everywhere $1.8$ natural lengths long. Equal bins are not, unless the natural length is the same everywhere.

**Theorem 2.1 (bins fixed before the data)** (**Lean**, [`fixed_bins`](lean/Survey/Oracle.lean)). *Let $f$ be any density in $H^1[0,1]$. As $n\to\infty$,*

* *the least expected loss over all partitions fixed before the data, times $n^{2/3}$, tends to $C_{\rm fix}\int_0^1(f|f'|)^{2/3}$,*
* *the least expected loss over all numbers of equal bins, times $n^{2/3}$, tends to $C_{\rm fix}\bigl(\int_0^1f'^2\bigr)^{1/3}$.*

*The two limits are equal if and only if $f'^2=af$ almost everywhere, for some number $a$.*

For smoother densities this is classical. Scott (1979) and Freedman and Diaconis (1981) have equal bins, and Kogure (1987) has bins of varying width
([sources](../literature/README.md#closest-results)). *Idea.* The bias of a short bin is its length cubed times $f'^2/12$, and its noise is about $f/n$. Hölder's inequality gives the best lengths. The work is to show that nothing is lost where $f'$ is
rough or $f$ is zero.

**Our example.** For $f=\frac12+x$ one can do better than a limit. With $m$ equal bins the expected loss is exactly (**Paper**, add up the variances of the heights)
$$
\frac1{12m^2}+\frac1n\Bigl(m-\frac{13}{12}+\frac1{12m^2}\Bigr).
$$

| $n$ | Natural lengths | Best number of equal bins | Its expected loss | The limit $0.8255\,n^{-2/3}$ |
|--:|--:|--:|--:|--:|
| 1,000 | 10 | 6 | 0.00723 | 0.00825 |
| 10,000 | 22 | 12 | 0.00167 | 0.00178 |
| 1,000,000 | 102 | 55 | 0.0000815 | 0.0000825 |

With a thousand observations six bins are best. Their edges are five numbers. With varying widths the bins would go from about $0.14$ on the left to $0.21$ on the right, and the limit falls from $0.8255$ to $0.8175$, by one percent. For this
density it is not worth the trouble.

It is for others. For $6x(1-x)$ the two constants are $1.89$ and $1.37$. This density is flat in the middle, where the bins should be long, and steep at the ends.

**With few bins nobody can do better.** So far the number of bins was free, and came out near half a bin per natural length. What if there are fewer, say ten bins for a million observations? Then a bin
covers many natural lengths and the noise hardly matters. The only question is how to approximate $f$ by a step function, and looking at the sample does not help with that.

**Theorem 2.2 (few bins)** (**Lean**, [`few_edges`](lean/Survey/Edges.lean)). *Let $f$ be a density in $H^1[0,1]$, $K\to\infty$ and $K/n^{1/3}\to0$. Then*
$$
K^2\,\mathbb E L\;\to\;\frac1{12}\Bigl(\int_0^1|f'|^{2/3}\Bigr)^3,
$$
*both for the best histogram with at most $K$ bins, chosen with $f$ and the sample known, and for the best one with edges on a list of $K$ cells, when the list is the best that can be fixed before the data.*

For $\frac12+x$ this is $1/(12K^2)$, the bias of $K$ equal bins. The edges should be dense where $|f'|^{2/3}$ is large. The height of $f$ plays no role, because the noise plays none
([where the edges go](entries/oracle-loss.md#where-the-edges-go)).

So hindsight can only gain something when there are enough bins to compete with the noise, that is, at least of the order of one per natural length. That case is next.

## 3. The truth picks

**Now let someone pick who knows both $f$ and the sample.** Among all partitions this *oracle* takes the one whose histogram is closest to $f$. Write $L_*$ for its loss. It shows how much there is to gain. [Section 4](#4-a-pilot-picks) says that it can be reached.

**Theorem 3.1 (the least loss)** (**Lean**, [`oracle_loss`](lean/Survey/Oracle.lean)). *There is a number $C>0$ such that for every density $f$ in $H^1[0,1]$*
$$
n^{2/3}L_*\;\to\;C\int_0^1(f|f'|)^{2/3}
$$
*in expectation and almost surely.*

Simulations give $C\approx0.220$ (**Simulation**). Lean has $0.118<C<0.326$ ([`constant`](lean/Survey/Oracle.lean)). So the loss is $C_{\rm fix}/C\approx3.75$ times smaller than with the best fixed bins.

*Idea.* Cut the axis into blocks of many natural lengths. In each block the problem is the one of section 1, a line plus Brownian motion. There the oracle looks for the partition with the least total of $\frac{h^3}{12}+\frac{(\Delta W)^2}h$.
Distant blocks are nearly independent, so the cost per natural length settles at a mean value, and that is $C$.

**Where does the gain come from?** From the noise. A fixed bin has to take the increment $\Delta W$ that it gets. The oracle puts its edges where increments are small, so that high and low counts cancel within bins. Still two thirds of its
loss is noise and one third is bias, as for fixed bins (**Lean**, [`shares`](lean/Survey/Oracle.lean)).

**In observations.** A factor of $3.75$ in the loss is a factor of $3.75^{3/2}\approx7.3$ in the sample size.

**Theorem 3.2 (what hindsight is worth)** (**Lean**, [`hindsight`](lean/Survey/Oracle.lean)). *Let $f$ be a density in $H^1[0,1]$ that is not constant. Let $N$ be the least sample size at which the best partition fixed before the data has an expected loss of at most $\mathbb EL_*$ at $n$
observations. Then $N/n\to\frac34C^{-3/2}$.*

Lean has this number between $4$ and $19$. For $\frac12+x$ and $n=1000$ the leading terms are $0.0022$ for the oracle and $0.0082$ for fixed bins. Fixed bins need about 7000 observations to get down to the first number.

### What each limit costs

![The loss against the number of bins or edges per natural length.](entries/oracle-loss.svg)

*The curve $\psi$ of section 1 for three rules. The horizontal line is $C$ (**Simulation**).*

**Bins are cheap.** Let the oracle have at most $\nu n^{1/3}$ bins, in any places. Then its loss follows formula (1) with a curve $E(r)$ that depends on the bins per natural length. With one bin per natural length it loses 14 percent against $C$, with two about 1 percent
(**Simulation**). But it never gets all of the gain:

**Theorem 3.3 (how many bins)** (**Lean**, [`bins_needed`](lean/Survey/Edges.lean)). *Let $f$ be a density in $H^1[0,1]$ that is not constant, and let $L_{K_n}$ be the least loss for the sample with at most $K_n$ bins. Then $L_{K_n}/L_*\to1$ in probability if and only if $K_n/n^{1/3}\to\infty$.*

**Allowed edges are expensive.** In practice the edges come from a list, such as the multiples of $0.01$.

**Theorem 3.4 (a list of edges)** (**Lean**, [`menu_limit`](lean/Survey/Edges.lean)). *Let $f$ be a density in $H^1[0,1]$ that is not constant, and let $\rho$ be a density on $[0,1]$ with $\rho\ge c>0$. Allow as edges the ends of $G_n$ cells that each hold the
share $1/G_n$ of $\rho$, with $G_n/n^{1/3}\to\nu>0$. Then the best histogram for the sample with these edges has*
$$
n^{2/3}\,\mathbb E L\to\int_0^1\theta f\,\varphi\Bigl(\frac{\nu\rho}\theta\Bigr)dx .
$$

*The curve $\varphi$ is the same for all $f$ and $\rho$.* Equally spaced edges are $\rho=1$. Simulated values are

| Allowed edges per natural length | 1 | 2 | 4 | 8 | 16 | 64 |
|:--|--:|--:|--:|--:|--:|--:|
| Loss $\varphi$ (**Simulation**) | 0.56 | 0.43 | 0.36 | 0.31 | 0.28 | 0.25 |

For $\frac12+x$ and $n=1000$ the multiples of $0.01$ are about ten edges per natural length. By the formula that costs a third more than free edges. Free placement of ten *bins* costs a seventh more.

**Why the difference?** With $r$ bins per natural length the oracle misses $C$ by order $r^{-5}$, and with $r$ allowed edges by order $r^{-1/2}$ (**Lean**, [`bins_tail`, `menus_tail`](lean/Survey/Edges.lean)). An oracle that is short of bins merges the pairs that matter
least. An oracle with a list has to move *every* edge to the next allowed point, and Brownian motion is rough: over a short distance $\delta$ it moves by $\sqrt\delta$, not by $\delta$.

**Few choices, no gain.** Now give the oracle a list of whole partitions. The list may depend on $f$ but not on the sample.

**Theorem 3.5 (how much freedom)** (**Lean**, [`budget_iff`](lean/Information/Main.lean), [`sharp_budget_iff`](lean/HaarRisk/FiniteRate.lean)). *Let $f$ be a density in $H^1[0,1]$ that is not constant, and consider lists of at most $e^{b_n}$ partitions.*

* *The best lists beat the best fixed partition by a fixed factor, for all large $n$, if and only if $b_n\ge cn^{1/3}$ for some $c>0$ and all large $n$.*
* *They reach $C\int(f|f'|)^{2/3}$ in the limit if and only if $b_n/n^{1/3}\to\infty$.*

So the oracle needs a real choice in every natural length, or at least in a fixed share of them. Changes of bin width have the same threshold, $n^{1/3}$ of them ([freedom](entries/freedom.md)).
The number of equal bins is a single choice, and [section 6](#6-picking-among-few) shows how little it gives.

**Cuts that stay.** Let the truth build a tree. It starts with one bin, always makes the cut that lowers the true loss most, never takes a cut back, and stops where no cut helps.

**Theorem 3.6 (greedy cuts)** (**Lean**, [`one_bin`](lean/Survey/Greedy.lean)). *Let $f$ be continuous and made of finitely many pieces. On each piece $f$ is constant, or it is $C^1$ inside with $f'\ne0$ and $|f'|$ behaves like a power $|x-e|^{\alpha-1}$, $\alpha\ge1$, at each end $e$. Then there is a number
$A_f$ such that every greedy rule with a measurable loss has $\mathbb E L\le A_fn^{-2/3}$ for all $n\ge1$.*

The loss is about $0.29\,n^{-2/3}J$ (**Simulation**), 1.3 times the best. Splitting does not stop too early: where $f$ is monotone, no further cuts can improve a bin at which it has stopped (**Lean**, [`stuck`](lean/Survey/Greedy.lean)).
The trouble is old edges in the wrong places ([greedy splitting](entries/greedy.md)).

## 4. A pilot picks

Not yet written.

## 5. The fit picks

Not yet written.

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

Not yet written.

## 8. Where the picture ends

Not yet written.
