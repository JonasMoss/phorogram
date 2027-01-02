# What can a histogram gain from its bins?

*A first draft, written by AI agents. No human has read this. Other agents have checked it against Lean ([opening and sections 1, 2, 3 and 6](reviews/survey-text.md), [sections 4, 5, 7 and the present 9](reviews/survey-text-2.md), [all of it](reviews/survey-text-3.md) after the wording was edited, [section 8 and the other newer parts](reviews/survey-text-4.md), and [sections 8 and 9](reviews/survey-text-5.md) once more).
The plan is in [CONSOLIDATION.md](../CONSOLIDATION.md#the-survey).*

Draw a histogram of $n$ independent observations from a density $f$ on $[0,1]$. First the interval is cut into bins. Where two bins meet there is an *edge*, also called a *cut*. Then a bin $I$ with $N_I$ observations gets the height $N_I/(n|I|)$.
So only the bins are free. How much does it matter how they are chosen?

The answer depends on two things: **who picks the bins, and from which list of partitions.** For a smooth density most sensible choices have a loss of about a constant times $n^{-2/3}$.
What changes is the constant.

* An **oracle** knows $f$. If it has to pick before the data arrive, it gets the constant $0.83$.
* If it sees the data first, it gets $0.22$. This gain from **hindsight** is worth about seven times as many observations.
* The gain is made of many small choices, a few for each stretch of the axis. Allow only a few choices in all, such as the number of equal bins, and it is gone to first order.
* The gain is not reserved for those who know $f$. A **pilot**, that is a first estimate of $f$ from the same data, picks bins that are as good to first order. This is a limit: in simulations the loss with a pilot was $2.65$, $1.84$ and $1.46$ times that of the oracle at $n=125$, $500$ and $2000$ ([details](#4-a-pilot-picks)). The common idea, to pick the bins whose histogram
  fits the data best, costs more. The [taut string](#a-price-on-turns-the-taut-string), a rule of this kind with a known constant, gets $0.66$.

Two numbers describe the roughness of $f$:
$$
R=\int_0^1f'^2,\qquad J=\int_0^1(f|f'|)^{2/3}.
$$
$R$ goes with equal bins, and $J$ with bins of free width. By Hölder's inequality and $\int f=1$ we have $J\le R^{1/3}$, so free widths are never worse.

**The oracle.** The limit of its mean loss times $n^{2/3}$ is

| Bins | Before the data | After the data |
|:--|--:|--:|
| Equal | $0.825\,R^{1/3}$ | $0.825\,R^{1/3}$ |
| Free | $0.825\,J$ | $0.22\,J$ |

Hindsight helps only where there are many choices. Sections [2](#2-the-oracle-before-the-data), [3](#3-the-oracle-after-the-data) and [6](#6-picking-among-few) have the theorems.

**Rules that see only the sample.** The same limit, in squared error:

| Rule | Bins | Limit | Section |
|:--|:--|--:|:-:|
| Cross-validation | equal | $0.825\,R^{1/3}$ | [6](#6-picking-among-few) |
| Pilot | free | $0.22\,J$ | [4](#4-a-pilot-picks) |
| Pruned tree, if $J<\infty$ and $f$ is tame, as all usual densities are | dyadic tree | bounded, no constant known | [8](#8-rough-densities) |
| Taut string, if $f$ is piecewise monotone | free | $0.664\,J$ | [5](#a-price-on-turns-the-taut-string) |
| Best fit, with least width of order $n^{-1/3}$ | free | finite, depends on width and price | [5](#a-least-width) |
| Best fit, with the best price per bin | free | infinite, a power of a logarithm | [5](#a-price-per-bin) |
| CART with small leaves | tree | infinite | [5](#fewer-cuts-on-offer) |

With equal bins the rules tie, and the difference is of second order. There hindsight does gain a little, and the usual rules lose a little: AIC loses half as much as hindsight gains, in likelihood loss.

The numbers $0.825$ and $0.664$ come from proofs, and $0.22$ is simulated. That $0.22$ stands for a constant which is the same for every density is proved.

**A simple rule.** The pruned tree only cuts intervals into halves. A cut has to pay a price that follows the number of observations in the interval, and intervals with few observations are left alone. It gives up the constant, but it has the rate $n^{-2/3}$ for every tame density with $J<\infty$ ([Theorem 8.2](#8-rough-densities)). With a price that is higher where the interval is high for its width, no count has to be left alone. Then the rate holds with one constant over large classes of rough and unbounded densities, and no estimator of any kind has a better one there ([Theorem 8.5](#without-a-floor)).

**Rough densities.** The limit $0.22\,J$ does not need a smooth $f$. It holds for the oracle, and for one rule that sees only the sample, for all densities of bounded variation, with any jumps, and at poles $x^{-\beta}$ with $\beta<\frac14$ ([Theorem 8.1](#8-rough-densities)). At such a pole equal bins no longer have the rate $n^{-2/3}$ ([Theorem 8.3](#8-rough-densities)). At a pole with $\beta\ge\frac14$ we have $J=\infty$, and free bins lose it too.

**Marks.** **Lean** means that the stated theorem is proved in the proof assistant Lean, and the link goes to the proof. **Paper** means a written proof, here
always one by an AI agent. **Simulation** means numerical evidence only. The full list is in [AGENTS.md](../AGENTS.md#status-of-a-result). Details and the steps of the proofs are in the
[entries](README.md), which use the same [symbols](README.md#symbols).

## 1. The natural length

Why does one number $J$ describe so many rules? Because in the right unit of length all densities look alike.

**How far can one see?** Take $f(x)=\frac12+x$ and $n=1000$. We use this density throughout. Look at a bin of length $h$ around $x=\frac12$, where $f=1$. Across the bin $f$ changes by $h$. The height of the bin
has a standard error of about $1/\sqrt{1000h}$. In a short bin the noise hides the slope, and in a long bin the slope stands out. The two are equal at $h=0.1$, where both are $0.1$. A bin of this length
holds 100 observations.

In general the change is $|f'|h$ and the standard error is $\sqrt{f/(nh)}$. They are equal at the **natural length**
$$
\ell(x)=\Bigl(\frac{f(x)}{n\,f'(x)^2}\Bigr)^{1/3}=\frac1{\theta(x)\,n^{1/3}},\qquad \theta=\Bigl(\frac{f'^2}f\Bigr)^{1/3}.
$$
Over this distance the change in the density begins to stand out from the noise. For $\frac12+x$ and $n=1000$ it grows from $0.08$ at the left end to $0.11$ at the right end, because more observations
mean more noise in the counts. The unit interval holds $n^{1/3}\int_0^1\theta$ natural lengths. That is about 10 here, and 102 for a million observations. Where $f$ is flat the natural length is infinite: there is nothing to see.

![Natural lengths, bins per natural length, and the loss.](notes/bins-per-length.png)

*Panel 1 has the density $2x$ with 20 natural lengths. In the others $r$ is the number of bins per natural length. Panel 4 looks ahead to sections 2, 3 and 5. Code: [picture.py](sim/string-budget/picture.py).*

**What a bin costs.** Measure the loss by $L(H)=\int_0^1(H-f)^2$, where $H$ is the histogram. Zoom in until $f$ looks like a straight line and the noise in the counts looks like a Brownian motion $W$. Take a bin of $h$
natural lengths, and let $\Delta W$ be the increase of $W$ over it. In units of $f/n$ the bin costs
$$
\frac{h^3}{12}+\frac{(\Delta W)^2}h .
$$
The first term is the bias, from drawing a flat top on a slope. The second is the noise, with mean 1. Neither $f$ nor $n$ is left in it. So a rule
for choosing bins has the same cost per natural length everywhere.

**Adding up.** A natural length at $x$ contributes its cost times $f/n$, and there are $dx/\ell(x)$ of them in $dx$. Now $\frac fn\cdot\frac1\ell=n^{-2/3}\theta f$. Suppose that the rule has a limited resource, say bins,
with $r(x)$ of them per natural length at $x$. Let $\psi(r)$ be its cost per natural length there. Then
$$
n^{2/3}\int_0^1(H-f)^2\;\approx\;\int_0^1\theta f\;\psi\bigl(r(x)\bigr)\,dx. \qquad(1)
$$
If $\psi$ is one number $K$, the right side is $KJ$, since $\theta f=(f|f'|)^{2/3}$. This is where $J$ comes from. For $\frac12+x$ we get $J=0.990$. In this survey a rule is described by its curve $\psi$ or its number $K$.

**What is proved.** That a rule really has a local cost is a limit theorem, and each rule needs its own. They follow in the next sections. Once $\psi$ is known, the rest of (1) is a change of units (**Lean**, [`one_formula`](lean/Survey/Formula.lean), for $f\in H^1[0,1]$). Where $f$ is flat there is an extra term for the noise. It is zero for the oracle, which can use one long bin there ([all the curves](entries/oracle-loss.md#one-formula)).

Here $H^1[0,1]$ means that $f$ is the integral of a derivative with $\int f'^2<\infty$. Corners and zeros are allowed, jumps are not.

**Other losses.** With a weight $v$ in the loss, $\int v(H-f)^2$, each natural length counts $v$ times as much and nothing else changes. For the best partition of the sample this is proved for every continuous $v>0$
(**Lean**, [`weighted_loss`](lean/Survey/Formula.lean)). With $v=1/f$ every natural length counts the same. For likelihood, where the loss is close to
$\frac12\int(H-f)^2/f$, one expects the same, but it is proved [for some rules only](simplify/natural-length.md).

## 2. The oracle before the data

**How good can bins be that are fixed before the data?** The oracle knows $f$, chooses the best partition from that, and then draws the sample. Its loss is about $0.83\,n^{-2/3}J$, and all other rules are compared with it. It has not looked at the
observations, so each bin pays the average noise. For $f\in L^2$ the mean loss of fixed bins is, up to an error of at most $\frac1n\int f^2$,
$$
\sum_I\Bigl(\int_I(f-\bar f_I)^2+\frac{\bar f_I}n\Bigr),
$$
where $\bar f_I$ is the mean of $f$ over $I$. So we look for the best step function near $f$, with the price $\bar f_I/n$ for each step. The price grows with $f$, and that is why $J$ has $f|f'|$ and not $|f'|$. In the units of section 1 a bin of $h$ natural lengths costs $\frac{h^3}{12}+1$, which is
$$
\frac{h^2}{12}+\frac1h\quad\text{per natural length.}
$$
This is least for $h=6^{1/3}\approx1.8$ natural lengths, and the least value is
$$
C_{\rm fix}=\tfrac32\,6^{-1/3}=(3/4)^{2/3}\approx0.8255 .
$$
One third of it is bias and two thirds are noise.

So the best bins are everywhere $1.8$ natural lengths long. Another way to say it: across the best bin $f$ changes by $\sqrt6\approx2.4$ standard errors of the height. Equal bins do not do this, unless the natural length is the same everywhere.

**Theorem 2.1 (bins fixed before the data)** (**Lean**, [`fixed_bins`](lean/Survey/Oracle.lean)). *Let $f$ be any density in $H^1[0,1]$. As $n\to\infty$,*

* *the least expected loss over all partitions fixed before the data, times $n^{2/3}$, tends to $C_{\rm fix}J$,*
* *the least expected loss over all numbers of equal bins, times $n^{2/3}$, tends to $C_{\rm fix}R^{1/3}$.*

*The two limits are equal if and only if $f'^2=af$ almost everywhere, for some number $a$.*

*Idea.* The bias of a short bin is its length cubed times $f'^2/12$, and its noise is about $f/n$. Hölder's inequality gives the best lengths. The work is to show that nothing is lost where $f'$ is
rough or $f$ is zero.

*Earlier work.* For equal bins this is Theorem 1.7 of Freedman and Diaconis ([1981](https://doi.org/10.1007/BF01025868)), under the same condition and also on the whole line. Scott ([1979](https://doi.org/10.1093/biomet/66.3.605), (4) and (5)) derives it for two bounded derivatives.
For bins of varying width Kogure (1987) has the first part for smoother densities ([sources](notes/survey-sources.md#2-the-oracle-before-the-data)).

**When are equal bins good enough?** When the natural length varies little. If $X$ has density $f$, then
$$
J=\mathbb E\,\theta(X),\qquad R^{1/3}=\bigl(\mathbb E\,\theta(X)^3\bigr)^{1/3},
$$
and $\theta$ is one over the natural length, in units of $n^{1/3}$. If the longest natural length is at most $t$ times the shortest, equal bins cost at most 13 percent more for $t=2$, 70 percent for $t=5$ and 156 percent for $t=10$ (**Lean**, [`equal_free`](lean/Survey/EqualFree.lean), [`price_values`](lean/Survey/EqualFree.lean);
[the bound for every $t$](entries/oracle-loss.md#equal-bins-against-free-widths), which is sharp). Without such a condition there is no bound: a short steep stretch makes $R^{1/3}/J$ as large as one likes (**Lean**, [`equal_free_unbounded`](lean/Survey/EqualFree.lean)). For the normal density equal bins cost 12 percent more, for a lognormal density with log-scale $1$ it is 82 percent ([picture and more densities](entries/oracle-loss.md#equal-bins-against-free-widths)).

**Can the sample find these bins?** Yes. Cut the axis into equal blocks, and let an unbiased estimate of the risk choose the number of equal bins in each block (Kogure 1989, [sources](notes/survey-sources.md#2-the-oracle-before-the-data)). But a [pilot](#4-a-pilot-picks) does better with the same data.

**Our example.** For $f=\frac12+x$ one can do better than a limit. With $m$ equal bins the expected loss is exactly (**Lean**, [`line_equal`](lean/Survey/LineEqual.lean): bias plus the variances of the heights)
$$
\frac1{12m^2}+\frac1n\Bigl(m-\frac{13}{12}+\frac1{12m^2}\Bigr).
$$

| $n$ | Natural lengths | Best number of equal bins | Its expected loss | The limit $0.8255\,n^{-2/3}$ |
|--:|--:|--:|--:|--:|
| 1,000 | 10 | 6 | 0.00723 | 0.00825 |
| 10,000 | 22 | 12 | 0.00167 | 0.00178 |
| 1,000,000 | 102 | 55 | 0.0000815 | 0.0000825 |

With a thousand observations six bins are best. With varying widths the bins would go from about $0.14$ on the left to $0.21$ on the right, and the limit falls from $0.8255$ to $0.8175$, by one percent. For this
density it is not worth the trouble. For $6x(1-x)$ it is: the constant is $1.89$ with equal bins and $1.37$ with the best ones. This density is flat in the middle, where the bins should be long, and steep at the ends.

**With few bins nobody can do better.** So far the number of bins was free, and came out near half a bin per natural length. What if there are fewer, say ten bins for a million observations? Then a bin
covers many natural lengths and the noise hardly matters. The only question is how to approximate $f$ by a step function, and looking at the sample does not help with that.

**Theorem 2.2 (few bins)** (**Lean**, [`few_edges`](lean/Survey/Edges.lean)). *Let $f$ be a density in $H^1[0,1]$, $K\to\infty$ and $K/n^{1/3}\to0$. Then*
$$
K^2\,\mathbb E L\;\to\;\frac1{12}\Bigl(\int_0^1|f'|^{2/3}\Bigr)^3,
$$
*where $L$ is the least loss for the sample, chosen with $f$ known, in either of two cases: among all histograms with at most $K$ bins, or among those whose edges are on a list of $K+1$ allowed edges, $0$ and $1$ included, if that list is the best one fixed before the data.*

For $\frac12+x$ this is $1/(12K^2)$, the bias of $K$ equal bins. The edges should be dense where $|f'|^{2/3}$ is large. The height of $f$ plays no role, because the noise plays none
([where the edges go](entries/oracle-loss.md#where-the-edges-go)).

*Earlier work.* Without a sample both limits are known, as best approximation of $f$ by step functions. Burchard and Hale ([1975](https://doi.org/10.1016/0021-9045%2875%2990084-2), Theorem 1.1) have the error for every absolutely continuous $f$, and Barrow and Smith ([1978](https://doi.org/10.1090/qam/508773), Theorem 3) the density of the edges for continuous $f'$. Theorem 2.2 adds that the sample does not change them.

So hindsight can only gain something when there are more bins, at least of the order of one per natural length. That case is next.

## 3. The oracle after the data

**How much does hindsight gain?** The loss becomes nearly four times smaller. From here on *the oracle* has seen the data. Among all partitions, or all on a given list, it takes the one whose histogram is closest to $f$. Write $L_*$ for its loss when all partitions are allowed. [Section 4](#4-a-pilot-picks) says that this can be reached without knowing $f$.

**Theorem 3.1 (the least loss)** (**Lean**, [`oracle_loss`](lean/Survey/Oracle.lean)). *There is a number $C>0$ such that for every density $f$ in $H^1[0,1]$*
$$
n^{2/3}L_*\;\to\;CJ
$$
*in expectation and almost surely.*

Simulations give $C\approx0.220$ (**Simulation**). Lean has $0.118<C<0.326$ ([`constant`](lean/Survey/Oracle.lean)). So the loss is $C_{\rm fix}/C\approx3.75$ times smaller than with the best fixed bins.

*Idea.* Cut the axis into blocks of many natural lengths. In each block the problem is the one of section 1, a line plus Brownian motion. There the oracle looks for the partition with the least total of $\frac{h^3}{12}+\frac{(\Delta W)^2}h$.
Distant blocks are nearly independent, so the cost per natural length settles at a mean value, and that is $C$.

**Where does the gain come from?** From the noise. A fixed bin has to take the increment $\Delta W$ that it gets. The oracle puts its edges where increments are small, so that high and low counts cancel within bins. Still, in every rule that
reaches this least loss to first order, two thirds of the loss is noise and one third is bias, as for fixed bins (**Lean**, [`shares`](lean/Survey/Oracle.lean)). Here, and in Theorems 4.3, 5.1 and 5.2, a *rule* is measurable and can return only countably many partitions, as every rule on a computer does.

In observations, a factor of $3.75$ in the loss is a factor of $3.75^{3/2}\approx7.3$.

**Theorem 3.2 (what hindsight is worth)** (**Lean**, [`more_observations`](lean/Survey/Oracle.lean)). *Let $f$ be a density in $H^1[0,1]$ that is not constant. Let $N$ be the least sample size at which the best partition fixed before the data has an expected loss of at most $\mathbb EL_*$ at $n$
observations. Then $N/n\to\frac34C^{-3/2}$.*

Lean has the limit between $4$ and $19$. For $\frac12+x$ and $n=1000$ the leading terms are $0.0022$ for the oracle and $0.0082$ for fixed bins. By these terms fixed bins need about 7000 observations to match the oracle.

### What each limit costs

Now restrict the oracle. The picture shows the curve $\psi$ of formula (1) for two restrictions.

![The loss against the number of bins or edges per natural length.](entries/oracle-loss.svg)

*A unit of length is one natural length. **Simulation**, except the curve for fixed bins, which is $r+\frac1{12r^2}$ by section 2. The dashed line is $C$.*

**A limit on bins costs little.** Let the oracle have at most $\nu n^{1/3}$ bins, in any places. Then its loss follows formula (1) with a curve $E(r)$ that depends on the bins per natural length. With one bin per natural length it loses 14 percent against $C$, with two about 1 percent
(**Simulation**). But it never gets all of the gain:

**Theorem 3.3 (how many bins)** (**Lean**, [`bins_needed`](lean/Survey/Edges.lean)). *Let $f$ be a density in $H^1[0,1]$ that is not constant, and let $L_{K_n}$ be the least loss for the sample with at most $K_n$ bins. Then $L_{K_n}/L_*\to1$ in probability if and only if $K_n/n^{1/3}\to\infty$.*

**A list of edges costs much.** In practice the edges come from a list, such as the multiples of $0.01$.

**Theorem 3.4 (a list of edges)** (**Lean**, [`menu_limit`](lean/Survey/Edges.lean)). *Let $f$ be a density in $H^1[0,1]$ that is not constant, and let $\rho$ be a density on $[0,1]$ with $\rho\ge c>0$. Allow as edges the ends of $K_n$ cells that each hold the
share $1/K_n$ of $\rho$, with $K_n/n^{1/3}\to\nu>0$. Then the best histogram for the sample with these edges has*
$$
n^{2/3}\,\mathbb E L\to\int_0^1\theta f\,\varphi\Bigl(\frac{\nu\rho}\theta\Bigr)dx .
$$

*The curve $\varphi$ is the same for all $f$ and $\rho$.* Equally spaced edges are $\rho=1$. Simulated values are

| Allowed edges per natural length | 1 | 2 | 4 | 8 | 16 | 64 |
|:--|--:|--:|--:|--:|--:|--:|
| Loss $\varphi$ (**Simulation**) | 0.56 | 0.43 | 0.36 | 0.31 | 0.28 | 0.25 |

For $\frac12+x$ and $n=1000$ the multiples of $0.01$ are about ten edges per natural length. By the formula that costs a third more than free edges. Free placement of ten *bins* costs a seventh more.

**Why the difference?** With $r$ bins per natural length the oracle misses $C$ by order $r^{-5}$, and with $r$ allowed edges by order $r^{-1/2}$ (**Lean**, [`bins_tail`, `menus_tail`](lean/Survey/Edges.lean)). An oracle that is short of bins merges the pairs that matter
least. An oracle with a list has to move *every* edge, and over a short distance $\delta$ Brownian motion moves by $\sqrt\delta$, not by $\delta$.

**Few choices, no gain.** Now give the oracle a list of whole partitions. The list may depend on $f$ but not on the sample.

**Theorem 3.5 (how much freedom)** (**Lean**, [`list_length`](lean/Survey/Lists.lean)). *Let $f$ be a density in $H^1[0,1]$ that is not constant, and consider lists of at most $e^{b_n}$ partitions.*

* *The best lists beat the best fixed partition by a fixed factor, for all large $n$, if and only if $b_n\ge cn^{1/3}$ for some $c>0$ and all large $n$.*
* *They reach $CJ$ in the limit if and only if $b_n/n^{1/3}\to\infty$.*

So the oracle needs a real choice in every natural length, or at least in a fixed share of them. Changes of bin width have the same threshold (**Lean**, [`oracle_gap_iff`](lean/PseudoRegular/Critical.lean), see [freedom](entries/freedom.md)).
The number of equal bins is a single choice, and [section 6](#6-picking-among-few) shows how little it gives.

**Hindsight as a message.** Theorem 3.5 has a reading in information theory. A partition is a message about the noise, and a list of $e^b$ partitions is a code with $b$ nats. With no nats the limit is $0.83\,J$, and with more and more nats per natural length it falls to $0.22\,J$. In between there is a curve, as for the distortion of a compressed signal. Lists are as good as messages of any other kind with the same number of nats (**Paper**, [Proposition 2](simplify/other-views.md#lists-do-as-well-as-descriptions), checked by a second AI agent). Once the problem is cut into independent blocks, this is Shannon's theorem. The values between the ends are not known ([freedom](entries/freedom.md#1-nats)).

## 4. A pilot picks

**Can a rule that sees only the sample do as well as the oracle?** Yes, to first order, and the recipe is short. First estimate the density, by any good method. This estimate $g$ is the **pilot**. Then
take the histogram that is closest to $g$. Its heights still come from the counts. So the sample is used twice: once to decide where the bins go, and once to fill them. One inequality carries the section.

**Theorem 4.1 (use the sample twice)** (**Lean**, [`use_twice`](lean/Survey/Attainment.lean)). *Let $f$ be a density in $H^1[0,1]$, $g$ a square integrable function on $[0,1]$, and $\tau\ge0$. Take any list of partitions.
Let $\widehat H$ be a histogram of the sample from this list, with $\int(\widehat H-g)^2$ within $\tau$ of the least value in the list. Let $L_*$ be the least loss in the list. Then*
$$
\sqrt{L(\widehat H)}\;\le\;\sqrt{L_*}+2\sqrt{\int(g-f)^2}+\sqrt\tau .
$$

*Proof.* Replacing $f$ by $g$ changes the distance to any histogram by at most the distance between $f$ and $g$. We pay this once for $\widehat H$ and once for its best competitor. $\square$

Nothing here is random, so it does no harm that pilot and heights come from the same data.

**How good must the pilot be?** The loss of the oracle is of order $n^{-2/3}$. So a pilot with a mean squared error of smaller order is enough
(**Lean**, [`attain`](lean/Survey/Attainment.lean)). A histogram of the sample is never that good, unless $f$ is uniform. But many smooth estimates are. They follow the slope of $f$ and average over many natural lengths.

**Theorem 4.2 (one rule for all densities)** (**Lean**, [`spline_pilot`](lean/Survey/Attainment.lean) and [`every_class`](lean/Survey/Attainment.lean)). *Let $g_n$ be the least squares fit to the sample by a continuous function that is linear on each of $q$ equal
intervals, where $q$ is a power of two with $q^3\le n$, chosen by cross-validation. Then $n^{2/3}\,\mathbb E\int(g_n-f)^2\to0$ for every density $f\in H^1[0,1]$.*

*For each $n$ fix a list of partitions before the data: all of them, or all with at most $K_n\ge1$ bins, or any nonempty countable list. One rule, computed from the sample alone, picks from the list a histogram whose squared distance
to $g_n$ is within $n^{-3}$ of the least. For every density $f\in H^1[0,1]$ and every number $a$: if $n^{2/3}\,\mathbb EL_*\to a$, with $L_*$ the least loss in the list, then $n^{2/3}\,\mathbb EL(\widehat H)\to a$.*

For all partitions $a=CJ$ with $C\approx0.22$, as in [section 3](#3-the-oracle-after-the-data). There are also pilots for densities [on the whole line](entries/attainment.md#5-tails-and-jumps) and for densities [with jumps](#8-rough-densities).

**Monotone densities.** If $f$ increases, so does the best histogram for the sample, without being asked to (**Lean**, [`closest_monotone`](lean/Survey/Monotone.lean)). If two neighbouring bins were in the wrong order, one bin in their place would be closer to $f$ ([proof](entries/oracle-loss.md#1-the-least-loss)).
So the demand for a monotone histogram costs the oracle nothing. There is also a rule that always gives a monotone histogram, and has the loss $CJ$ for every monotone density in $H^1[0,1]$ (**Lean**, [`monotone_rule`](lean/Survey/Monotone.lean)).

*Earlier work.* Cross-validation of splines on equal cells is Burman's ([1985](https://doi.org/10.1007/BF00532670), section 3d), and the first part of the theorem follows from that paper in probability, up to details of the score (**Paper**, [remark](entries/attainment.md#earlier-work)). To estimate first and then approximate is a known plan. Kon and Plaskota ([2005](https://doi.org/10.1016/j.jco.2004.11.001)) study it for random functions with a known prior. Such a pilot used to choose bins was not found. The [entry](entries/attainment.md#earlier-work) says what differs here.

**Why does this not chase noise?** The rules of the [next section](#5-the-fit-picks) score a histogram by its fit to the sample, and they do chase it. Yet the two scores, to be minimized, look almost the same:
$$
\text{fit: }\int H^2-\frac2n\sum_iH(X_i),\qquad\text{pilot: }\int H^2-2\int Hg .
$$
Suppose that five observations happen to lie close together. A narrow bin around them is tall. The first score likes this, since the same five observations vouch for the bar. The second score asks the pilot. It has averaged
over hundreds of neighbours, sees nothing special there, and counts the tall bar as an error. So the noise in the heights is judged by something that hardly shares it.

**The pilot need not even be close to $f$.** It only has to rank the partitions. All histograms have the same integral, so adding a constant to the pilot changes no comparison, and the pilot $f+100$ is perfect
(**Lean**, [`shifted_pilot`](lean/Survey/Shift.lean)).

**How soon is this true?** Theorem 4.1 alone promises little at real sample sizes. For our density, and a pilot that knows that $f$ is a line, it still allows about [twice the loss of the oracle](entries/attainment.md#finite-samples-and-open-questions) at $n=10^6$ (**Paper**).
Simulations are better. With the spline, the loss divided by that of the oracle, both with edges on the same fine grid and averaged over six densities, was $2.65$, $1.84$ and $1.46$ at $n=125$, $500$ and $2000$
(**Simulation**, [table](entries/attainment.md#2-one-pilot-for-many-partition-classes)).

### What is impossible

So far $f$ was fixed while $n$ grew. No sample size is enough for all densities at once. Rules are again those of [section 3](#3-the-oracle-after-the-data): measurable, with countably many possible partitions.

**Theorem 4.3 (no uniform rule)** (**Lean**, [`no_uniform`](lean/Survey/OneRule.lean)). *There is $c>0$ such that for every $A>0$ and all large $n$ the following holds. For every rule that computes a partition from the sample there is a density $f\ge\frac12$ on $[0,1]$
with $|f(x)-f(y)|\le A|x-y|$, at which the rule has at least $1+c$ times the mean loss of the best histogram for the sample.*

*Idea.* Add small waves to $f$, about as long as a natural length. The sample hardly shows which way each wave goes, but the best cuts depend on it.

For a very weak trend the cost of not knowing $f$ is a simple number.

**Theorem 4.4 (the factor five)** (**Lean**, [`factor_five`](lean/Survey/TwoSlopes.lean)). *Let $b_n\ne0$ and $\sqrt n\,b_n\to0$, and take the two densities $1\pm b_n(x-\frac12)$ on $[0,1]$. For an estimator, take the ratio of its mean loss to that of the best histogram for the
sample, and the larger of the two ratios. The least possible value of this, over all measurable estimators, histograms or not, tends to $5$. It does not help to use random numbers.*

*Idea.* With $n=1000$ and $b=0.01$ the slope is a tenth of its own standard error. Nobody can see its sign, so nobody beats one flat bin, which costs $b^2/12$. The oracle knows the sign. It cuts where the empirical and the true
distribution function happen to agree. Such cuts add no noise, and they bring the loss down to about $b^2/60$, a fifth.

### A sharp histogram knows the slope

The rules above first estimate $f$ or $f'$. Is there a way around that? Not as far as the result goes: any histogram that matches the oracle fits the right slope, however it was found. Let $d$ be the distance in $L^2$ to the closest histogram of the sample. For a slope $s\in L^2[0,1]$ put $S(x)=\int_0^xs$ and
$$
D_s(H)=\|H-S\|^2-d(S)^2 .
$$
This is how far $H$ is from being the best histogram for a pilot with slope $s$. Adding a constant to $S$ changes nothing, so $D_{f'}(H)$ is the excess of $H$ over the oracle.

**Theorem 4.5** (**Lean**, [`hindsight`](lean/SlopeNeeded/Rules.lean)). *Let $f\in H^1[0,1]$ be a density, and let a rule give histograms $H_n$ with $n^{2/3}\bigl(L(H_n)-L_*\bigr)\to0$ in probability. Let $\mathcal K\subset L^2[0,1]$ be compact with $f'\in\mathcal K$, and let $s_n$ minimize $D_s(H_n)$ over $s\in\mathcal K$. Then $s_n\to f'$ in measure on the set where $f'\ne0$, in probability.*

Conversely a pilot whose slope tends to $f'$ in $L^2$ is enough, with a slowly growing bound on the bins. If $f'\ne0$ almost everywhere and the slopes stay in a compact set, it is also necessary (**Lean**, [`slope_iff`](lean/SlopeNeeded/Iff.lean), [entry](entries/attainment.md)).

*Idea.* In some natural lengths the noise allows two good sets of edges, one for each of two slopes. No histogram is close to both lines there. Such places are rare, but they make up a fixed share.

## 5. The fit picks

**What if there is no pilot?** Then each histogram is scored by its fit to the sample, and the best score wins. Most rules in use work like this. They chase noise. With a least bin width of order $n^{-1/3}$ they still have the rate $n^{-2/3}$. A price for each bin without such a width leaves a logarithm in the loss. The taut string has the constant $0.664$.

**Why the fit chases noise.** The first score of [section 4](#4-a-pilot-picks) is just $-\int H^2$ for the usual heights. So least squares wants tall bars. Take $n=1000$ and put a bin of width $10^{-6}$ around one observation.
Its bar has height $1000$ and adds $1$ to $\int H^2$. That is almost as much as our whole density, with $\int f^2=\frac{13}{12}$.

In general, loss is bias plus noise, but the score rewards noise minus bias. The heights follow the noise, so a noisy bin fits well. Consider a natural length with room for $k$ separate short bins. In units of $f/n$ the noise of each is about a $\chi^2_1$ variable, with mean $1$.
The largest of $k$ such variables is about $2\log k$ for large $k$. Its mean is already $7.7$ for $k=100$. The more places there are, the better the noise looks. There are four ways out: allow no short bins, charge a *price* for each bin, offer fewer cuts, or put the price on ups and downs instead of bins.

### A least width

Let every bin have width at least $w$, and charge a price $\lambda$ for each bin. For likelihood the rule maximizes $2\sum_i\log H(X_i)-\lambda\cdot\#\text{bins}$, so AIC is $\lambda=2$. For least squares
it maximizes $n\int H^2-\lambda\sum_IH_I(1-\frac{N_I}n)$, where $H_I$ is the height of the bin $I$. This price grows with the height, as the noise does.

**Theorem 5.1 (least width)** (**Lean**, [`wide_fit`](lean/Survey/WidthPrice.lean)). *Let $f\in H^1[0,1]$ be a density that is not uniform. Let $n^{1/3}w\to c>0$, and fix a price $\lambda\ge0$. Use either score, and let the rule pick, measurably, a partition whose score, price included, is within a fixed tolerance
of the best. Then*
$$
n^{2/3}\,\mathbb E\int(H-f)^2\;\to\;\frac1c\int_0^1f\;\mathcal C\Bigl(c^{3/2}\frac{f'}{\sqrt f},\lambda\Bigr)dx\;\ge\;CJ ,
$$
*where the function $\mathcal C$ depends on neither $f$ nor the score.*

*Idea.* On this scale the sample looks like Brownian motion with a slope, and $\mathcal C$ is the loss of the same rule there. Any price gives the right rate, even zero, because a natural length has room for only a few bins. The constant can be poor:

![Loss of fitted bins and of equal bins against the number of bins.](entries/bin-number.svg)

*Limit of the mean loss, times $nw$, for $\frac12+x$ and $w=0.4\,n^{-1/3}$, against the number of bins divided by $1/w$. Each dot is the best fit at the price per bin beside it. Equal bins in the right number beat the best of them. Fitted bins are **Simulation**, except the last dot. That dot and equal bins are **Lean** ([sources](entries/bin-number.md#the-answer)).*

### A price per bin

Can a price replace the width? Not quite. It has to grow with $n$, and even the best price leaves a logarithm in the loss. Let $w$ be much smaller than $n^{-1/3}$ and put $\Lambda=2\log(n^{-1/3}/w)$. This is the $2\log k$ above, up to a constant.

**Theorem 5.2 (the critical price)** (**Lean**, [`price_loss`](lean/Survey/WidthPrice.lean) and [`price_floor`](lean/Survey/WidthPrice.lean)). *Let $f>0$ be a density on $[0,1]$ with two continuous derivatives and $f'\ne0$. Let $\Lambda\to\infty$ and $nw/\log n\to\infty$. Use either score, and let the rule pick, measurably, a
partition whose score, price included, is within one unit of the best. Let $\lambda\ge0$ and $\lambda/\Lambda\to q$. Then $(n/\Lambda)^{2/3}\int(H-f)^2$ tends in $L^1$ to*
$$
\tfrac13C_{\rm fix}J\cdot\begin{cases}q^{2/3}&\text{if }q>1,\\ s^2+\frac2s\ \text{ with }s=(2q-1)^{1/3}&\text{if }\frac12<q<1,\end{cases}
$$
*and its mean tends to infinity if $0\le q\le\frac12$. For no sequence of prices $\lambda\ge0$ is the lower limit of the mean below $\frac13C_{\rm fix}J$.*

As $q$ passes $1$ the loss falls by a factor three. At $q=1$ smaller terms of the price decide ([where it falls](entries/width-and-price.md#2-the-jump-at-the-critical-price)).

*Why there.* Call a short bin around a chance cluster a noise bin. It gains about $\Lambda$. In the middle of a long bin it needs two new cuts, so it pays only if $2\lambda<\Lambda$. Next to an existing cut on a slope it needs one, since that cut can move to the cluster at little cost, and it pays if $\lambda<\Lambda$. So just below $\Lambda$ every ordinary cut carries one
noise bin. Just above, none does. The price $\Lambda$ is also what it costs to say where the edges are: to name $k$ of $1/w$ places takes about $k\log\frac1{kw}$ nats, and with $k$ of order $(n/\Lambda)^{1/3}$ twice this is $\Lambda$ per bin, to first order.

*Why three.* Just below $\Lambda$ the sum is that of section 2, with noise $\Lambda$ per bin in place of $1$. The bins are $(6\Lambda)^{1/3}$ natural lengths long, and the loss is one third bias and two thirds noise. Just above $\Lambda$ the bins are as long, but the noise is gone. Only the third that is bias is left.

**What the usual prices do.** Every fixed price, such as AIC's, is too low in the end. BIC has a price that grows. Take $w=(\log n)^4/n$, so that $\Lambda\approx\frac43\log n$.

| Price per bin | Share $q$ of $\Lambda$ | Limit, in units of $\frac13C_{\rm fix}J$ |
|:--|:-:|--:|
| AIC: $2$ | $0$ | $\infty$ |
| BIC, one parameter per bin: $\log n$ | $\frac34$ | $3.15$ |
| BIC that counts places too: $2\log n$ | $\frac32$ | $1.31$ |
| Just above $\Lambda$, by $\frac23\log\Lambda$ | $1$ | $3$ |

The third is from [Yao (1988)](https://doi.org/10.1016/0167-7152%2888%2990118-6). The last is the margin that Rozenholc, Mildenberger and Gather have in their penalty. It is not enough to get past the jump (**Lean**, [`rmg_below`](lean/PriceSides/BelowMain.lean)). At real sample sizes the order of the rules can be [another](entries/width-and-price.md#6-usual-penalties).

**Choosing a number of bins is not another way out.** One can fit with each number of bins $k$, and then choose $k$. That amounts to choosing a price. At widths of order $n^{-1/3}$ the best number and the best price have the same limiting loss (**Lean**, [`number_price`](lean/Survey/NumberPrice.lean), with its [conditions](entries/bin-number.md#6-a-number-of-bins-is-a-price-per-bin)). At much smaller widths even the best $k$, chosen with $f$ known, loses to $\lfloor n^{1/3}\rfloor$ equal bins by a factor that tends to infinity (**Lean**, [`hindsight_beaten`](lean/Survey/BinNumber.lean), for positive $C^1$ densities that are not uniform, and with conditions on [the setting](entries/bin-number.md#setting)).

*Earlier work.* Sorba ([2017](https://theses.hal.science/tel-01515957)) has the lower price $\frac12\Lambda$ for regression on a grid. That a price of logarithmic order is enough for all partitions of a grid is known, for example from Barron, Birgé and Massart ([1999](https://doi.org/10.1007/s004400050210), Theorem 2 and (3.17)). They use likelihood and Hellinger distance, and their bound holds for every density and every $n$.
The rate is $(\log n/n)^{2/3}$ if $\sqrt f$ has bounded variation ((4.35) there). Theorem 5.2 is about the constant in the price, which they leave open.

### Fewer cuts on offer

CART makes the cut that improves the fit most, goes on in both parts, and then *prunes*, that is, undoes cuts that were not worth it. Cuts lie midway between observations. Growth stops at a *least size* $h=\max(w,m/n)$: every bin must have width
at least $w$ and at least $m\ge1$ observations.

**Theorem 5.3 (CART)** (**Lean**, [`rate_iff`](lean/Survey/Trees.lean) and [`small_floor`](lean/Survey/Trees.lean)). *Let $f$ be a positive $C^1$ density on $[0,1]$ that is not uniform. Grow with least squares or with likelihood, and let $h\le1$. The best pruning, chosen with $f$ known, has mean loss $O(n^{-2/3})$ if and
only if, for all large $n$, $h$ lies between two fixed positive multiples of $n^{-1/3}$. If $n^{1/3}h\to0$, there is $c_f>0$ such that, with probability tending to one, every pruning has loss at least*
$$
c_f\,(\log\log M)^{2/3}\,n^{-2/3},\qquad M=\min\bigl(n^{1/3},1/(n^{1/3}h)\bigr).
$$

*Idea.* Near the ends of a bin the noise is wildest and the slope weakest, so CART cuts there. Each halving of the distance to the end is a partly new draw of the noise. That makes about $\log M$ draws, and the largest is about $2\log\log M$. Pruning can drop such a cut but not move it. So this takes the place of $\Lambda$. The effect is slow: at $n=10^6$ the double logarithm is at most about $1.5$.

The cure is to offer fewer cuts. Let every offered cut leave a fixed share of the width on both sides, as halving does. Then a fixed price per bin is enough for the rate $n^{-2/3}$, if it is above a bound that depends on that share and on the bounds of $f$. This holds for least widths far below $n^{-1/3}$, down to $a\log n/n$ for any fixed $a>0$, on which the price then depends too
(**Lean**, [`high_price`](lean/Survey/TreePrices.lean), for $f\in H^1[0,1]$, and with likelihood also $f$ bounded away from zero).

The [pruned tree](#a-simple-rule) of section 8 is a tree of this kind. It only halves, and instead of a least width it asks for a least count. It has the rate $n^{-2/3}$ for every tame density with $J<\infty$.

**Is it the greed?** Not by itself. Let an oracle, which knows $f$, build a tree in the same greedy way. It starts with one bin, always makes the cut that lowers the true loss most, never takes a cut back, and stops where no cut helps.

**Theorem 5.4 (greedy cuts)** (**Lean**, [`one_bin`](lean/Survey/Greedy.lean)). *Let $f$ be continuous and made of finitely many pieces. On each piece $f$ is constant, or it is $C^1$ inside with $f'\ne0$ and $|f'|$ behaves like a power $|x-e|^{\alpha-1}$, $\alpha\ge1$, at each end $e$. Then there is a number
$A_f$ such that every greedy rule with a measurable loss has $\mathbb E L\le A_fn^{-2/3}$ for all $n\ge1$. Such rules exist.*

The loss is about $0.29\,n^{-2/3}J$ (**Simulation**), 1.3 times the best. Splitting does not stop too early: where $f$ is monotone, no further cuts can improve a bin at which it has stopped (**Lean**, [`stuck`](lean/Survey/Greedy.lean)).
The trouble is old edges in the wrong places ([greedy splitting](entries/greedy.md)).

*Earlier work.* That trees cut near the ends is well known, see [Ishwaran (2015)](https://doi.org/10.1007/s10994-014-5451-2).

### A price on turns: the taut string

One fitted rule searches all partitions without a least width, and for many densities it still beats all bins fixed in advance. Draw a tube of radius $\varepsilon$ around the empirical distribution function and pull a string tight through it, from $(0,0)$ to $(1,1)$. Its straight pieces
are the bins. Its slope $s$ minimizes
$$
\frac12\int s^2-\frac1n\sum_is(X_i)+\varepsilon\cdot\mathrm{TV}(s),
$$
where $\mathrm{TV}$ is the total variation, the sum of all ups and downs (**Lean**, [`string_minimizes`](lean/Survey/TautString.lean), where $s(X_i)$ at a jump is the larger value).

A staircase that only goes up costs the same with ten steps as with a thousand. A spike costs twice its height, because one has to come down again. So on a rising stretch a chance cluster gets no bar of its own.

![The taut string and its histogram.](notes/taut-string.png)

*A simulated sample with $n=200$ and $\varepsilon=0.06$, from a density with two peaks. The histogram has the bins of the string and the usual heights. At peaks, dips and ends these differ from the slope of the string.*

**Theorem 5.5 (taut string)** (**Lean**, [`string_risk`](lean/Survey/TautString.lean), [`string_constant`](lean/Survey/TautString.lean), [`string_rule`](lean/Survey/TautString.lean)). *Let $f\in H^1[0,1]$ be a density, and let $[0,1]$ be a finite union of intervals on which $f$ is monotone. Let $n^{2/3}\varepsilon_n\to\infty$ and $\varepsilon_n=O(n^{-1/2})$. The histogram $H$ with the
bins of the string, where an observation at an edge counts for the bin in which the string is steeper, has*
$$
n^{2/3}\,\mathbb E\int(H-f)^2\;\to\;G\int_0^1(f|f'|)^{2/3},\qquad0.6635<G<0.6645 .
$$
*If $f$ is not uniform and $n$ is large, its mean loss is less than $0.81$ times that of every partition fixed before the data, and more than $2.04$ times that of the best partition for the sample.*

So $\varepsilon_n=cn^{-1/2}$ will do for any $c>0$. *Idea.* On a rising stretch the string is, up to a shift, the highest convex function below the empirical distribution function. Its slope is the classical (Grenander) estimator of a monotone density. The error of that at $x$ is known: about $(4f|f'|/n)^{1/3}Z$, where the law of $Z$ is the same for all $f$. Its square integrates to $n^{-2/3}J$ times $4^{2/3}\operatorname{Var}Z=G$.

Its loss $G$ is three times $C$. This is not for lack of bins. It has at least $1.32$ per natural length, with probability tending to one (**Lean**, [`string_bins`](lean/Survey/StringCount.lean)), and with $1.33$ the oracle would lose only $0.23$ (**Simulation**, panel 4 of the [first picture](#1-the-natural-length)). The string cuts at the corners of a hull, and the
best cuts are [elsewhere](#7-what-the-best-histogram-looks-like).

*Earlier work.* Davies and Kovac use the string for densities ([2004](https://arxiv.org/abs/math/0410071)) and for regression ([2001](https://doi.org/10.1214/aos/996986501)). In both its error at a point away from the peaks is at most of order $(\log n/n)^{1/3}$ (2004, Theorem 4.2 (d), and 2001, Theorem 6), without a constant.
That the string is locally a monotone fit is due to Mammen and van de Geer ([1997](https://doi.org/10.1214/aos/1034276635), Theorem 12), for regression and at one point.
For smooth, strictly monotone densities the limit $GJ$ is known for the Grenander estimator, in probability (Kulikov and Lopuhaä [2005](https://doi.org/10.1214/009053605000000462), Durot [2007](https://doi.org/10.1214/009053606000001497)).
More in the entries on [width and price](entries/width-and-price.md#earlier-work), [the number of bins](entries/bin-number.md#earlier-work), [trees](entries/fitted-trees.md#earlier-work) and the
[taut string](entries/taut-string.md#earlier-work).

## 6. Picking among few

**What if only few things can be chosen?** In practice that is common: how many equal bins, or where to put two or three cuts. Then hindsight has little to offer, as [section 3](#3-the-oracle-after-the-data) said. But the two cases differ in what the data can do.
The number of equal bins can be chosen almost perfectly. A few free cuts cannot, and they cost more than the heights.

### Equal bins, AIC and hindsight

Cut $[0,1]$ into $m$ equal bins. AIC chooses $m$ from the data. How much worse is that than the best fixed $m$, and than the best $m$ for the sample?

Let $H_m$ be the histogram. **AIC** minimizes $-\frac1n\sum_i\log H_m(X_i)+\frac{m-1}n$ over all $m\ge1$. The loss $L_m$ is the Kullback-Leibler divergence from $f$ to $H_m$. If a bin is empty this is infinite, so in that case $H_m$
is first mixed with a uniform density of weight $\frac1n$. Put
$$
\bar L=\inf_{m\ge1}\mathbb E L_m,\qquad \Gamma=\bar L-\mathbb E\inf_{m\ge1}L_m .
$$
$\bar L$ is the expected loss of the best fixed number, and $\Gamma$ is the **hindsight gain**. To first order all the rules here match $\bar L$. At second order each gets a share of $\Gamma$, where a minus means a loss:

| Choice of $m$ | Share of $\Gamma$ |
|:--|--:|
| Hindsight | $1$ |
| A [rule with a spline](entries/regular.md#rules-computed-from-the-sample), for squared error (**Lean**, [`spline_share`](lean/RegularSecond/Share/Rows.lean)) | $1$ |
| The best fixed number | $0$ |
| AIC, for likelihood loss (Theorem 6.1) | $-\frac12$ |
| Cross-validation, for squared error (Theorem 6.2) | $-(1+3u)^{-1/2}$, between $-1$ and $0$ |

**Theorem 6.1 (AIC loses half of what hindsight gains)** (**Lean**, [`aic_cost`](lean/Survey/EqualBins.lean)). *Let $f$ be a density in $H^1[0,1]$ that is not constant, with $f\ge\varepsilon>0$ and*
$$
\int_0^{1-t}(f'(x+t)-f'(x))^2dx\le At\quad\text{for some }A\text{ and all }0<t\le1. \qquad\text{(S)}
$$
*Let $\hat m$ minimize AIC over all $m\ge1$, with ties broken so that $L_{\hat m}$ is measurable. Then for all large $n$ the mean $\mathbb EL_{\hat m}$ is finite and larger than $\bar L$, and*
$$
\frac{\mathbb E L_{\hat m}-\bar L}{\Gamma}\to\frac12,\qquad \frac{\mathbb E L_{\hat m}}{\mathbb E\inf_mL_m}\to1 .
$$

Condition (S) allows $f$ to have corners. Two bounded derivatives are enough. So AIC matches the best number of bins to first order, and at second order it does a little *worse* than a number fixed in advance.

*Idea.* When chance puts a grid close to $f$, it tends to give it a poor training score. After removing what all grids share, the noise in the loss and the noise in AIC have correlation $-\frac12$. So AIC leans away from the grids that hindsight would
take. The cause is not the penalty: with the exact expected correction in its place the limit is the same $\frac12$ ([details](entries/regular.md#aic-and-cross-validation)).

**Theorem 6.2 (cross-validation)** (**Lean**, [`cross_cost`](lean/Survey/EqualBins.lean)). *Take the loss $\int(H_m-f)^2$ and leave-one-out cross-validation instead. Under the same conditions on $f$, now with zeros allowed, the same holds with $\frac12$ replaced by*
$$
\frac1{\sqrt{1+3u}},\qquad u=\frac{\int ff'^2}{\int f'^2\int f^2}.
$$

For $\frac12+x$ this is $0.52$.

*Earlier work.* To first order Theorem 6.2 is known: hindsight gains nothing, and cross-validation loses nothing. This is Burman's ([1985](https://doi.org/10.1007/BF00532670), Corollary to Lemma 2.1 and Theorem 2.3, pp. 612–615), in probability, for a score that differs from ours by factors $1+O(\frac1n)$. There $f$ is any bounded density on $[0,1]$ that is not itself a histogram with equal bins, and $m\le n^{2-\delta}$ for a small $\delta>0$.
We add expected values, all $m\ge1$, and the second order. For kernel estimates the second order is known, with other answers ([Grund, Hall and Marron 1994](https://doi.org/10.1080/10485259408832605)). For AIC there are [similar results](entries/regular.md#earlier-work) to first order.

**Second order is not small.** The gain $\Gamma$ is a share of order $\sqrt{\log n}\,/\,n^{1/6}$ of the loss, and $n^{1/6}$ is only 10 for a million observations. For $\frac12+x$ and likelihood loss
(**Simulation**, [table](entries/regular.md#aic-at-real-sample-sizes)):

| $n$ | Best fixed $m$ | Hindsight gains | AIC loses |
|--:|--:|--:|--:|
| 1,000 | 6 | 25% | 57% |
| 10,000 | 12 | 20% | 31% |
| 100,000 | 26 | 16% | 19% |

Both are in percent of $\bar L$. The ratio of the two columns is still far from $\frac12$ at these sizes.

**A better rule than AIC.** For squared loss, fit a rough linear spline to the data first. Among the numbers of bins between $n^{1/3}/\log n$ and $n^{1/3}\log n$, take the one whose
histogram is closest to it. Under the conditions of Theorem 6.2, this is *the same* number that hindsight picks, with probability tending to one (**Lean**, [`spline_count`](lean/Survey/SplineCount.lean), see [equal bins](entries/regular.md#rules-computed-from-the-sample)). The spline does not know the noise in the bins, so it does not lean the wrong way.

### A fixed number of fitted bins

Now fix the number of bins and let the data place the cuts, by least squares. Take two bins and $f=\frac12+x$. With endless data the cut is at $\frac12$, the heights are $\frac34$ and $\frac54$, and the loss is $\frac1{48}\approx0.021$.

With $n$ observations the heights have errors of order $n^{-1/2}$ if the cut is known. But the cut has an error of order $n^{-1/3}$, and the heights follow it. Around the best cut the true loss is a parabola, and the noise in the score is a Brownian motion. At distance $u$ they are of
size $u^2$ and $\sqrt{u/n}$, which balance at $u=n^{-1/3}$. That is of the order of one natural length.

So the fit loses order $n^{-2/3}$ from its cuts, and $\frac1n$ from its heights. It also flatters itself. Let $L_k$ be the loss of the fit $H$ with $k$ bins, $T_k=\int H^2-\frac2n\sum_iH(X_i)$ its score on the sample, and $\Delta_k=\mathbb E\bigl[L_k-\int f^2-T_k\bigr]$ the expected gap between the two.

**Theorem 6.3 (factor four)** (**Lean**, [`gap_four`](lean/Survey/BinNumber.lean)). *Let $f$ be positive with a continuous derivative on $[0,1]$. Fix $k\ge2$ and a least width $w>0$. Suppose that among all histograms of $f$ itself with $k$ bins of width at least $w$ exactly one has the least loss $L_k^*$, that its bins are wider than $w$, and that
the second derivative of the loss in the cuts is positive definite there. Let $L_k$ be the loss of fits whose score is within $\tau_n$ of the best, $n^{2/3}\tau_n\to0$. Then for some $m>0$*
$$
n^{2/3}(\mathbb EL_k-L_k^*)\to m,\qquad n^{2/3}\Delta_k\to4m .
$$

For the same $f$ with fixed cuts the factor is exactly two, for every $n$ (**Lean**, [`gap_two`](lean/Survey/BinNumber.lean)). That is the two in AIC. *Idea of the four.* The fit gains $M$ in score by moving the cut. Because the noise grows like $\sqrt u$ and the loss like $u^2$, the loss
goes up by only $\frac13M$ on average (for one cut this is known, Groeneboom [2011](https://doi.org/10.1214/EJP.v16-959), Lemma 2.4). The gap is $\frac43M$, four times as much.

So the four comes from the rate and not from the cuts as such. Take a model with white noise of size $\sigma$, and any fit by least squares. If noise lowers the mean of the least score by about $c\sigma^a$, with $a>1$, then the gap is about $\frac a{a-1}$ times the extra loss. Errors of order $\frac1n$ are $a=2$, which gives two. Errors of order $n^{-2/3}$ are $a=\frac43$, which gives four (**Paper**, [Proposition 1](simplify/other-views.md#2-optimism), checked by a second AI agent). Watanabe ([2010](https://arxiv.org/abs/1001.2957), section 5) has a smooth model with this rate and no cuts, and his formulas give four as well.

In the example $m\approx0.42$ (**Simulation**). At $n=1000$ the leading terms are $0.0042$ for the extra loss and $0.0167$ for the correction that an honest score needs. AIC's correction is $0.0019$, too small by a factor of nine, and the factor grows like $n^{1/3}$. So a count
of parameters says little about what fitted cuts cost. What a corrected score can do is in the entry on [the number of bins](entries/bin-number.md).

Hindsight is no help either. With a fixed number of bins it gains at most the sum of the heights divided by $n$ (**Lean**, [`hindsight_gain`](lean/Survey/FixedBins.lean)), here $\frac2n$. So the cuts are worth fixing in advance, if one can. The full limit law of cuts and heights,
and what happens when the best cut is not unique, are in the entry on [fixed bins](entries/fixed-bins.md).

## 7. What the best histogram looks like

**How many bins does the best histogram have, and how many observations are in each?** We are back with the oracle of [section 3](#3-the-oracle-after-the-data), with all partitions allowed. For $\frac12+x$ and $n=10^6$ it has about $5000$ bins, not $55$ as the best equal ones,
and most of them hold a handful of observations.

A best partition need not exist, because an edge may want to be just before or just after an observation. So we look at partitions whose loss is almost the least, and count their occupied bins.

**Theorem 7.1 (number and contents)** (**Lean**, [`number_and_contents`](lean/Survey/Contents.lean)). *Let $f\in H^1[0,1]$ be a density. Almost surely the following holds for all sequences of partitions with loss within $\tau_n$ of the
least, where $n^{7/3}\tau_n\to0$. The number $m$ of occupied bins has*
$$
\frac m{n^{2/3}}\;\to\;\kappa\int_0^1(f|f'|)^{1/3}dx ,
$$
*where $\kappa>0$ is the same for all $f$. If $f$ is not uniform, the share of occupied bins with exactly $k$ observations tends to $e^{-k}k^{k-1}/k!$ for $k=1,2,\dots$*

Simulations give $\kappa=0.52\pm0.04$ (**Simulation**). So for our density the formula gives $51\pm4$ bins at $n=1000$, five per natural length, and $5150\pm400$ at $n=10^6$. The shares do not depend on $f$: $37$ percent of the bins hold one observation, $14$ percent two,
$7$ percent three. This is the *Borel law*. It is the law of the size of a family tree in which each member has a Poisson number of children with mean one, and its mean is infinite. So most bins are tiny, but most observations are in large bins.

### Why so many, and why so small

The distribution function of a histogram is made of straight pieces, and it meets the empirical one at every edge. At a small scale the best fit is nearly one straight line. The empirical distribution function wanders around
this line and crosses it again and again. At a crossing one can cut almost for nothing: the slope of the line stays the same, so the cut adds no noise, and shorter bins have less bias.

Crossings come in clusters, like the zeros of a random walk. Take the natural length as one. Then there are about $x^{-1/2}$ gaps longer than $x$. A natural length holds $N$ observations, with $N$ of order $n^{2/3}$, so
the shortest gap is about $1/N$. This gives about $\sqrt N$ bins, which is of order $n^{1/3}$. There are of order $n^{1/3}$ natural lengths, and the product is $n^{2/3}$.

**They are not needed.** Cutting a gap of length $x$ saves a bias of order $x^3$, which is next to nothing for short gaps. In section 3, two bins per natural length were within about one percent of the least loss. That is $20$ bins at $n=1000$, not $51$. In general, let
$f\in H^1[0,1]$ be positive and not uniform, and $n^{2/3}\tau_n\to0$ with $\tau_n>0$. The least number of bins with a loss within $\tau_n$ of the least is of order $\min\{(n/\tau_n)^{1/5},n^{2/3}\}$ in probability (**Lean**, [`few_suffice`](lean/Survey/Contents.lean)).

So the number of bins says little about the quality of a histogram. A rule with a pilot can have the same number and the same contents as the oracle, to first order (**Lean**, [`one_rule`](lean/Survey/OneRule.lean)). Another has the same limit of the mean loss in linear time, with edges on a grid of at most $2\sqrt n$ cells (**Lean**, [`linear_time`](lean/Survey/Attainment.lean), [`square_bound`](lean/LinearTime/Work.lean)).

### How much the number varies

**Theorem 7.2 (normal limit)** (**Lean**, [`normal_limit`](lean/Survey/CountLimit.lean)). *Let $f$ be a normal, Cauchy, exponential or Gamma density, or a Beta density that is not uniform. On an unbounded interval the bins are bounded, lie in the interval and cover the sample, and the histogram is zero elsewhere. If $\int f^2=\infty$, which a pole can cause, the loss is $\int(H^2-2Hf)$. Let $m$ be the least number of occupied bins of partitions with loss arbitrarily close to the least, or the greatest. Then*
$$
\frac{m-\mathbb Em}{\sqrt n}\;\to\;N(0,v)\quad\text{in law},
$$
*with one $v>0$ for all these densities.*

Simulations give $v=0.375\pm0.015$ (**Simulation**), so the standard deviation is about $610$ at $n=10^6$.

*Idea.* In one natural length the number of bins has a size of order $\sqrt N$ and varies by as much, so its variance is of order $N$. Distant natural lengths are nearly independent, so the variances add up. But the sum of all $N$ is $n$, the whole sample. This is why $f$ drops out. For some other
smooth densities, constant on no interval, the variance divided by $n$ has two limit points, and so no limit (**Lean**, [`no_variance_limit`](lean/Survey/CountLimit.lean)).

### Flat pieces

Where $f$ is constant, the natural length is infinite and one bin is enough. But the empirical distribution function still crosses the line. A cut there adds no noise, and there is no bias to save. So there are ties. For the uniform density the least number of bins is $1$. The greatest
has mean about $\sqrt{\pi n/2}$ (**Lean**, [`flat_numbers`](lean/Survey/FlatPieces.lean)), which is $40$ at $n=1000$. All these partitions give the same histogram, the flat one. The entry says [when the best histogram is unique](entries/best-partition.md#4-is-the-best-partition-unique).

### Edges on a grid

Programs search a grid. Then the crossings are missed by a little, and the shortest bins no longer pay.

**Theorem 7.3 (grids)** (**Lean**, [`grid_order`](lean/Survey/GridBins.lean)). *Let $f\in H^1[0,1]$ be a positive density that is not uniform. Let $m_M$ be the least number of occupied bins of a best partition with edges at multiples of $1/M$. There are $a,A>0$ such that for all large $n$ and all $M\ge1$ at once $\mathbb Em_M$ is
between $a$ and $A$ times*
$$
\min\bigl\{M,\;n^{4/15}M^{1/5},\;n^{2/3}\bigr\}.
$$

Of a coarse grid, with $M$ up to order $n^{1/3}$, at least a fixed share is used. A very fine one, with $M$ of order $n^2$ or more, limits the order no longer. In between the number grows very slowly, like the fifth root of $M$.

*Idea.* A cut that misses the line by $y$ next to a gap $x$ costs noise $y^2/x$. The gap is worth $x^3$, so the miss may be at most $x^2$. The path in the gap has size $\sqrt x$, so a grid point is good enough with probability about $x^{3/2}$. With $r$ grid points per natural length the gap has $rx$ of them, so it needs $rx\cdot x^{3/2}\ge1$. The shortest useful gap is then $r^{-2/5}$, and there are about
$r^{1/5}$ bins per natural length.

*Earlier work.* The Borel law and the count of crossings belong to classical probability. For the number of bins of this oracle nothing earlier was found in a [limited search](../literature/irregular-count/README.md). The [entry](entries/best-partition.md) has the sources, the laws for heavy tails, the normal limit with flat pieces, and what is open.

## 8. Rough densities

**How rough may $f$ be?** So far $f$ was mostly in $H^1$, without jumps. That is much more than is needed. At a jump there is no slope, and so no natural length, but the oracle just cuts there. Since $f|f'|=\frac12|(f^2)'|$, it is the roughness of $f^2$ that counts. For $p>0$ let
$$
V_p(f^2)=\sup\sum_I\Bigl(\frac{\omega_I}{|I|}\Bigr)^p|I|,
$$
over all finite families of disjoint intervals in $[0,1]$, where $\omega_I$ is the standard deviation of $f^2(x)$ for $x$ uniform on $I$, and infinite if $\int_If^4=\infty$. This is $\int|(f^2)'|^p$ without a derivative. It is finite for $p=2$ if $f\in H^1$, and for $p=1$ if $f$ has bounded variation.

**Theorem 8.1 (rough densities)** (**Lean**, [`rough`](lean/Survey/Rough.lean)). *One rule, computed from the sample alone, has $n^{2/3}\,\mathbb EL(\widehat H)\to CJ$ for every density $f$ on $[0,1]$ with $V_p(f^2)<\infty$ for some $p>\frac23$. The oracle has the same limit, and $J<\infty$. Here $f'$ is the slope in the mean-square sense, which exists almost everywhere where $f>0$.*

* **Fourth powers.** The interval $[0,1]$ alone shows that $V_p(f^2)<\infty$ gives $\int f^4<\infty$. In Lean this is a separate hypothesis, since there an integral that does not exist is $0$.
* **Jumps.** All densities of bounded variation are covered (also **Lean**, [`jumps`](lean/Survey/Domains.lean)).
* **Poles.** A pole $x^{-\beta}$ is allowed for $\beta<\frac14$, which is also when $J<\infty$. If $f$ has finitely many rising and falling pieces, the condition says $\int f^{4+\delta}<\infty$ for some $\delta>0$ (**Lean**, [`piecesPower`](lean/TameRisk/Pieces/Power.lean)). Near a strong pole the limit is reached so slowly that it says nothing about samples of ordinary size.
* **The number $\frac23$** cannot be lowered. At $p=\frac23$ every rule fails for some density between $\frac12$ and $\frac32$: $n^{2/3}$ times its mean loss is unbounded, and that of the oracle goes to $0$ (**Lean**, [`histogram_rule_fails`](lean/Survey/RuleFails.lean)).
* **Tame densities** need no condition. These are the ones that can be defined in an o-minimal structure, and all usual named densities are among them. If $\int f^2<\infty$, the oracle has the limit $CJ$, also if $J=\infty$ (**Lean**, [`tame`](lean/Survey/Tame.lean)). In every case, unless $f$ is piecewise constant, its mean loss is of the order of $\int_0^1\min\{f^2,n^{-2/3}(f|f'|)^{2/3}\}$ (**Lean**, [`best_rate`](lean/Survey/BestRate.lean)). What this gives at a pole is in Theorem 8.3.

Simple pilots can do worse, see [a kernel pilot at jumps](entries/attainment.md#5-tails-and-jumps).

### A simple rule

The rule in Theorem 8.1 is built for the constant, and it is complicated. For the rate a dyadic tree is enough. Cut $[0,1]$ into halves, some of these into halves, and so on, down to length $n^{-2}$. Let $I$ have $N$ observations, $N^-$ and $N^+$ in its halves. Cutting $I$ has the gain and the price
$$
\frac{(N^+-N^-)^2}{n^2|I|},\qquad\lambda\,\frac N{n^2|I|}.
$$
The price is about $\lambda$ times the mean gain without a trend. Only intervals with $N\ge K\log n$ may be cut. Among the trees that keep to this, take the one with the largest sum of gain minus price. This is [CART](#fewer-cuts-on-offer) for squared error that may only halve, whose price depends on the count, and which leaves small counts alone. We call it the **pruned tree**.

**Theorem 8.2 (one simple rule)** (**Lean**, [`flat_rule`](lean/Survey/FlatRule.lean)). *Let $\lambda=2500$ and $K=100$. The pruned tree has the following mean loss.*

* *Let $f$ be tame with $J<\infty$. For large $n$ it is at most $Cn^{-2/3}$.*
* *Let $f$ be tame with $\int f^2<\infty$, and not piecewise constant. For large $n$ it is at most $C(\log n)^{2/3}$ times the mean loss of the oracle, also if $J=\infty$.*
* *Let $f$ be as in Theorem 8.1. For every $n\ge2$ it is at most $C\bigl(\frac{\log n}n\bigr)^{2/3}$, where $C$ depends only on $p$ and a bound for $V_p(f^2)$.*

*In the first two parts $C$ depends on $f$.*

The rule knows nothing about $f$, not even which part applies. In the first part it has the order of the best bins, without a logarithm, unless $f$ is piecewise constant. The third part also holds for $p=\frac23$, and there no estimator has a better rate in the worst case (**Lean**, [`log_needed`](lean/Survey/LogNeeded.lean)). For $p>\frac23$ [the floor can go](#without-a-floor), and the logarithm with it. The constants are not known, and the $\lambda$ and $K$ of the theorem are far too large for practice. In simulations with $\lambda=6$ and $K=2$ no logarithm is seen for $f=\frac12+x$ (**Simulation**, [entry](entries/roughness.md#simulation)), but no theorem covers these values.

*Smoothness classes with poles.* Sobolev and Besov classes measure smoothness in $L^p$. For small $p$ they have poles $x^{-\beta}$ with $\beta<\frac12$, where $J$ may be infinite. For smoothness at most one the pruned tree has the best exponent there too, uniformly and up to a power of $\log n$ (**Lean**, [`flat_rule`](lean/Survey/FlatRule.lean) and [`class_bound`](lean/Survey/ClassBound.lean), [Theorem 8 of the entry](entries/roughness.md#5-the-worst-case-over-a-class)). These rates are known, from Birgé ([2014](https://doi.org/10.1007/s00440-013-0488-x)) and Sart ([2021](https://doi.org/10.1214/21-EJS1856)). Sart has a similar rule, whose price has a logarithm ([comparison](entries/roughness.md#dyadic-trees)).

*Idea.* On a tree the loss is a sum over the intervals. So the pruned tree loses at most a multiple of what the best tree costs, chosen with $f$ known, if that tree cuts only intervals with mass at least $\frac{2K\log n}n$ ([`flat_tree`](lean/Survey/FlatPrice.lean)). This holds for every $f\in L^2$. The price has no logarithm, so on the way down some cuts are made by chance. The floor on the counts keeps the sum of these small. What is left is to find one good tree for each $f$. Steps: [entry, section 6](entries/roughness.md#6-a-histogram-from-the-sample-with-these-rates).

### Poles

**Theorem 8.3 (poles)** (**Lean**, [`best_poles`](lean/Survey/BestRate.lean), [`equal_poles`](lean/Survey/Poles.lean), [`flat_rule`](lean/Survey/FlatRule.lean) and [`pole_order`](lean/Survey/PoleOrder.lean)). *Let $f(x)=(1-\beta)x^{-\beta}$ with $0<\beta<\frac12$. The mean loss has the following order.*

| | $\beta<\frac14$ | $\beta=\frac14$ | $\beta>\frac14$ |
|:--|:-:|:-:|:-:|
| Oracle, any bins, before or after the data | $n^{-2/3}$ | $n^{-2/3}\log n$ | $n^{-(1-2\beta)/(1-\beta)}$ |
| Pruned tree | $n^{-2/3}$ | $n^{-2/3}\log n$ | $\bigl(\frac{\log n}n\bigr)^{(1-2\beta)/(1-\beta)}$ |
| Oracle, equal bins, before the data | $n^{-(1-2\beta)/(2(1-\beta))}$ | $n^{-1/3}$ | $n^{-(1-2\beta)/(2(1-\beta))}$ |

For $\beta\ge\frac14$ equal bins have half the exponent of free bins, even if their number is chosen with $f$ known. Near the pole they are too wide, and far from it too narrow. For $\beta\le\frac14$ the pruned tree has the order of the oracle, which no histogram can beat. For $\beta>\frac14$ it loses a logarithm, because of the floor $K\log n$ on the counts. The floor $K(1+\log Z_I)$ removes it, where $Z_I$ counts the intervals of the same length with at least $\frac14N_I$ observations (**Paper**, [Theorem 11 of the entry](entries/roughness.md#a-floor-by-the-crowd)). The idea is from Sart ([2026](https://hal.science/hal-05497989)).

### The worst density of a class

So far the limits were for one $f$ at a time. Now fix $M>1$ and $v>0$, and take all densities with $f\le M$ and $V_p(f)\le v$. Here the roughness is that of $f$ itself. For $p=2$ these are densities in $H^1$, and for $p=1$ all densities of bounded variation are in such a class.

**Theorem 8.4 (rates for classes)** (**Lean**, [`flat_class`](lean/Survey/FlatClass.lean), [`best_class`](lean/Survey/RoughClassBest.lean), [`equal_class`](lean/Survey/RoughClassEqual.lean) and [`equal_class_two`](lean/Survey/RoughClassRule.lean)). *The worst mean loss over the class has the order*

| | $p=2$ | $p=1$ | $\frac23<p<1$ | $p=\frac23$ |
|:--|:-:|:-:|:-:|:-:|
| The pruned tree, and the best estimator of any kind | $n^{-2/3}$ | $n^{-2/3}$ | $n^{-2/3}$ | $\bigl(\frac{\log n}n\bigr)^{2/3}$ |
| Oracle, any bins, before or after the data | $n^{-2/3}$ | $n^{-2/3}$ | $n^{-2/3}$ | $n^{-2/3}$ |
| Equal bins, one number for the class | $n^{-2/3}$ | $n^{-1/2}$ | $n^{-p/(p+1)}$ | $n^{-2/5}$ |

So equal bins are made for $H^1$, and free bins for everything down to $p=\frac23$. There the sample no longer shows where the bins should be, and even the best estimator falls behind the oracle.

In the first row it is one and the same tree, with $\lambda=2500$ and $K=100$, for all $p\ge\frac23$, $M$ and $v$. It knows none of them. So up to constants a simple histogram rule is as good on these classes as any estimator, smooth ones included. *Idea.* Cut where the squared distance of $f$ from its mean is above $\frac1n$. By the bound on $V_p$ there are few such cuts on each level, and for $p>\frac23$ their numbers fall geometrically away from one level. At $p=\frac23$ all levels can count, and that is the logarithm.

*Earlier work.* The rates of the first row are classical in form. That one dyadic histogram has them for all $p\ge\frac23$ follows from an inequality of Akakpo ([2012](https://arxiv.org/abs/1102.3108), Theorem 3 and Proposition 5) and a count of the cuts, though we have not found it stated. Sart ([2026](https://hal.science/hal-05497989), p. 24) has $n^{-2/3}$ for $p>\frac23$ with a wavelet rule. More is in the [literature check](reviews/novelty-sample-tree.md).

### Without a floor

The floor guards against cuts made by chance. But it also forbids some cuts that are real. Let $f\le2$ have many small steps down to $0$, each with fewer than $K\log n$ observations. Then no tree with the floor cuts there. So every such tree, whatever it does above the floor, has mean loss at least $\frac14\bigl(\frac{\log n}n\bigr)^{2/3}$ at some such $f$ for large $n$, and these $f$ have a common bound for $V_p(f^2)$ with dyadic intervals (**Lean**, [`floor_log`](lean/Survey/FloorLog.lean)). There is a better guard: drop the floor, and raise the price where $I$ is high for its width.

**Theorem 8.5 (no floor, no logarithm)** (**Lean**, [`no_log_hist`](lean/Survey/NoLogHist.lean), and [`no_log`](lean/Survey/NoLog.lean) for the last sentence). *Take the tree of halves with the largest gain minus price, among all trees down to length $n^{-2}$, where the price of cutting $I$ is*
$$
960\Bigl(1+\log^+\frac N{n^{4/3}|I|^2}\Bigr)\frac N{n^2|I|},\qquad\log^+x=\max(\log x,0).
$$
*Let $p>\frac23$ and $W>0$. For every $n\ge1$ the mean loss of this histogram is at most $Cn^{-2/3}$ for all densities with $V_p(f^2)\le W$, where $C$ depends only on $p$ and $W$. No estimator of any kind has a better rate.*

There is no bound on $f$ from above or below. The classes of Theorem 8.4 with $p>\frac23$ are contained in these, since $f\le M$ gives $V_p(f^2)\le(2M)^pV_p(f)$. It has to be the roughness of $f^2$. If only $V_p(f)$ is bounded and $p<\frac45$, then poles $x^{-\beta}$ with $\beta>\frac14$ are allowed, and there even the oracle is slower (Theorem 8.3).

*Why this price?* The fraction compares the height $\frac N{n|I|}$ with $n^{1/3}|I|$. At height $1$ and the usual width $n^{-1/3}$ it is $1$, and there the price is a constant times the old one. Below that width each halving doubles the number of places where chance can look like a step. The logarithm in the price grows with the number of halvings, and pays for that.

*Idea.* The tree is the best one for its score. So its loss is at most a multiple of the cost of any one tree chosen with $f$ known, plus the noise that the prices do not cover. This noise adds up to the order $n^{-2/3}$. A cheap tree cuts $I$ until it is too high for its width, compared with the roughness of $f^2$ seen on the way down. The costs of its cuts form a geometric sum, and little of the squared distance to $f$ is left below ([proof in words](explore/addresses.md#a-histogram-with-this-rate)).

Neither guard is best everywhere:

| | Floor $K\log n$ | Raised price |
|:--|:--|:--|
| $V_p(f^2)\le W$, $p>\frac23$ | loses $(\log n)^{2/3}$ if $W$ is large enough | $n^{-2/3}$, the best rate |
| $f\le M$, $V_{2/3}(f)\le v$ | $\bigl(\frac{\log n}n\bigr)^{2/3}$, the best rate | loses at least another $(\log n)^{2/3}$ |
| Tame $f$ with $J<\infty$ | $n^{-2/3}$ | the same if $f$ is in a class of the first row. At a pole like $x^{-1/4}/\log\frac1x$ it loses at least $(\log n)^{1/3}$ |
| Pole $x^{-\beta}$, $\frac14<\beta<\frac12$ | loses $(\log n)^{(1-2\beta)/(1-\beta)}$ | loses at least the same |

The losses in the right column are **Paper** ([Proposition 10](explore/addresses.md#7-where-the-raised-price-loses), checked by a second AI agent). *Idea.* A cut is made only if it, or the cuts below it, gain more than they cost. Next to a pole the raised price is about $\log n$ times the old one. So an interval there is not cut unless it has about $\log n$ observations, as with the floor. In the second row, a tree pays for all the cuts on the way down to a narrow spike. There are about $\log n$ of them, and most cost about $\log n$ times the old price.

In the first row, for $p>1$ and with all intervals in $V_p$, the loss with the floor is **Paper** ([a wave](simplify/view-approximation.md#payoff-2-the-pruned-tree-needs-no-logarithm-for-bounded-classes)). For $p\ge1$ and small $W$ the density is bounded away from $0$, and the floor loses nothing ([Theorem 10 of the entry](entries/roughness.md#the-rates)).

The number $960$ comes from the proof and is far too large for practice. We have not tried smaller ones.

### Why trees are enough

A narrow spike among $2^m$ places has an address of $m$ bits. A tree needs about $m$ cuts to reach it. The sample needs about $m$ units of evidence to find it, because on the way down it sees nothing. So both pay the same. In white noise this is a theorem. Take a class of signals that is closed under shrinking the Haar coefficients and under swapping the halves of dyadic intervals. The cost of a tree is the squared distance of the signal from its averages on the bins, plus the noise variance $\sigma^2$ for each cut. Then the least worst risk of any estimator is between two absolute multiples of the worst cost of the best tree (**Lean**, [`sample_tree`](lean/Survey/SampleTree.lean), [proof in words](explore/sample-and-tree.md)). For densities with $f\le M$ the same holds with the price $\frac1n$ per cut, and with constants that depend only on $M$. There one only asks for the shrunken densities between $\frac12$ and $\frac32$ (**Lean**, [`sample_tree_density_upper`](lean/Survey/SampleTreeDensity.lean) and [`sample_tree_density_lower`](lean/Survey/SampleTreeDensity.lean), [proof in words](explore/sample-and-tree-densities.md)). The constants must grow with $M$ (**Paper**).

*Without a bound on $f$* the loss is counted in $L^2$, but the evidence in relative entropy. A high spike then has much loss and little evidence. So a spike that can be in $2^m$ places is lost if the sample's relative entropy to one without the spike is below a constant times $m$, however high the spike is. This, the noise, and the intervals with less than about one observation each bound the risk from below, with absolute constants. Here the class must be closed under swaps, and for the noise also under pulling $f$ on an interval toward its mean (**Paper**, [proofs](explore/addresses.md), checked by a second AI agent). Whether their sum is the right order for all such classes is open.

*Idea of the lower bound.* Hide a part of the signal at random addresses. Two independent copies of it then rarely overlap. An estimate that is good from one sample would also predict a second sample well, better than is possible if the copies do not overlap.

*A single density.* There the sample can do better than the best tree. With one jump, at $\frac13$, a tree needs about $\log n$ cuts and loses order $\frac{\log n}n$, but two bins with an edge fitted in the middle half lose order $\frac1n$. That address is as long, but every interval around the jump shows where to go next. So an address costs something only where the sample sees nothing.

*Earlier work.* The upper bound is model selection as in Birgé and Massart ([2001](https://doi.org/10.1007/s100970100031), Theorem 2). For some smoothness classes Donoho ([1997](https://doi.org/10.1214/aos/1069362377), section 10) has the risk of the best tree as the minimax risk, up to constants. There addresses never matter. For classes closed under shrinking, Donoho ([1993](https://doi.org/10.1006/acha.1993.1008), Theorem 11) has the risk up to a logarithm as $\sup\sum_I\min(b_I^2,\sigma^2)$ with the Haar coefficients $b_I$, the cost of the best terms without a tree. The theorem here says what becomes of that logarithm. Prasadan and Neykov ([2026](https://arxiv.org/abs/2412.03832)) give the risk in terms of local entropy. We have not found the lower bound for all classes with the two conditions ([search](reviews/novelty-sample-tree.md)).

## 9. Where the picture ends

**When does this picture fail?** Formula (1) needs a fixed density, a large sample and a cost that settles within a natural length. Here are five ways to leave this setting. After the first the formula for the loss still holds, but the number of bins changes.

### Five limits

**Tails.** The loss needs no condition on them. For densities of bounded variation on the whole line both limits still hold (**Lean**, [`unbounded`](lean/Survey/Domains.lean)). The number of bins does. On $[0,1]$ it is of order $n^{2/3}$ ([section 7](#7-what-the-best-histogram-looks-like)), but in a heavy tail the best histogram puts bins around
single observations.

**Theorem 9.1 (tails)** (**Lean**, [`heavy_tails`](lean/Survey/Tails.lean)). *Let $r_n>0$ and $r_n/n\to0$. Some smooth, positive, symmetric density in $H^1(\mathbb R)$ decreases on $[0,\infty)$, and for it the least number of occupied bins of a best histogram, divided by $r_n$, tends to infinity in probability.*

So no rate below $n$ covers all tails ([entry](entries/best-partition.md#1-the-number-of-bins)).

**Weak trends.** Let the slope shrink until the whole interval is a vanishing part of a natural length, as in [Theorem 4.4](#what-is-impossible). To first order the loss of the oracle then depends on the slope and not on $n$, and formula (1) is far too large
([entry](entries/attainment.md#weak-trends)).

**Whole classes.** Rates can hold for a whole class at once ([section 8](#without-a-floor)), but the constants cannot. All limits with a constant are for one $f$ at a time. Over all densities with bounded slope no rule keeps up with the oracle ([Theorem 4.3](#what-is-impossible)). Even near one good density $f$, no estimator stays at $CJ(f)$ uniformly.

**Theorem 9.2 (near one density)** (**Lean**, [`local_bound`](lean/Survey/TautString.lean)). *Let $f$ be a positive $C^1$ density on $[0,1]$, not uniform. There is $A$ such that for all large $n$ every estimator, histogram or not, has a density $g$ with $|g-f|\le An^{-1/3}$ everywhere, rising and falling where $f$ does, at which its mean
loss is at least $0.34\,n^{-2/3}J(f)$. This is more than $1.04\,CJ(f)n^{-2/3}$.*

This compares with the oracle at $f$. At $g$ it may lose more too. Such a $g$ bends unseen, within a few natural lengths ([entry](entries/taut-string.md#4-the-string-as-a-pilot)).

**Very small widths.** Fit by least squares with $k$ bins of width at least $w$. If $w$ is tiny, the fit finds the closest pairs of observations and puts a spike on them.

**Theorem 9.3 (close pairs)** (**Lean**, [`close_pairs`](lean/Survey/ClosePairs.lean)). *Let $f\in H^1[0,1]$ be a positive density, not uniform. Let $n^{\eta}\le n^2w\le n^{3/5-\eta}$ for some $\eta>0$ and all large $n$, and let each fit be within $\tau$ of the best score, with $(n^2w)^{2/3}\tau\to0$. Let $L_k$ be the loss with $k$ bins, $k\le1/w$. Then*
$$
(n^2w)^{2/3}\,\mathbb E\min_kL_k\;\to\;3^{-1/3}\int_0^1|f'|^{2/3}.
$$

For $w=n^{-3/2}$ this is order $n^{-1/3}$ in place of $n^{-2/3}$, and $J$ is gone ([entry](entries/bin-number.md#5-when-is-hindsight-itself-poor)).

**Flat densities.** If $f$ is uniform, one bin has loss zero, and by chance [finer partitions](#flat-pieces) fit perfectly too.

**Theorem 9.4 (birthdays)** (**Lean**, [`birthdays`](lean/Survey/FlatPieces.lean)). *Let $f$ be uniform on $[0,1]$ and $n\ge1$. Almost surely there is one finest best partition. It has $r$ occupied bins with probability $r\,n(n-1)\cdots(n-r+1)/n^{r+1}$, for $1\le r\le n$.*

That is the number of people one can ask before a birthday repeats, if a year has $n$ days ([entry](entries/best-partition.md#2-what-is-in-the-bins)). The law is due to [Dwass (1974)](https://doi.org/10.2307/1426298), p. 361, who counts how often an empirical distribution function meets the true one.

### All rules on the same samples

How much of this can be seen at real sample sizes? We ran twenty rules on the same samples from 510 densities of a [benchmark](benchmark/README.md) in 20 problems, with settings and predictions fixed before the first run (**Simulation**, [entry](comparison/README.md)). Let $Q$ be the mean loss over the least mean loss of bins fixed before the data, with $f$ known.

![Loss of each rule in each problem, at three sample sizes.](comparison/table.svg)

*$Q$ for each problem and rule. Blue is below $1$: better than every partition fixed in advance. The references at the right know $f$.*

* **Pilots can beat all fixed bins at $n=10^4$ already.** The closest histogram to an average of dyadic trees is the best single histogram in 15 of 20 problems there, and in 13 and 14 at $n=10^3$ and $10^5$.
* **A pilot is as good as what it can see.** A smooth pilot on equal cells misses narrow bumps, jumps and poles, and then loses to cross-validation for equal bins.
* **Heavy tails defeat every rule that divides the range of the sample evenly,** the average of trees too. There the taut string with a fixed tube is best, with $Q$ about $1.2$.
* **Pruned CART stays at $Q$ between 2 and 5** in nearly all problems. So it loses to good bins fixed in advance.

On 100 new densities with light tails, drawn after all choices were made, the average of trees had the least loss of the 18 single histograms at 99, for $n=10^4$ and $10^5$.

### What squared error leaves out

Denby and Mallows ([2009](https://doi.org/10.1198/jcgs.2009.0002), section 5) point out that limits like these treat $f$ as nearly a line within each bin. So they do not see spikes as narrow as a bin, or single outliers. Squared error hardly counts such a spike if it holds few observations.
We ask how well a histogram estimates $f$, not which bins show a data set best.

### Nine open problems

A [separate note](open-problems.md) explains them at more length, so far problems 1, 2, 4, 5, 6 and 8.

1. **The cost of not knowing the slope.** Let $f$ be increasing, positive and $C^1$. Take the worst mean excess of a histogram rule over the oracle, in units of $n^{-2/3}J(f)$, over increasing densities within $Bn^{-1/3}$ of $f$, for large $n$ and then large $B$. What is the least value, and can one rule reach it and also have $CJ$ at every fixed $f$? The string has about $0.61$ at the worst staircases tried, and no histogram rule has less than about $0.51$ (**Simulation**, [details](open-problems.md#1-the-cost-of-not-knowing-the-slope)).
   For the loss itself Theorem 9.2 gives the lower bound $0.34$. In simulations no estimator gets below $0.73$, and the string has about [$0.885$](entries/taut-string.md#4-the-string-as-a-pilot). An answer would say how good the [taut string](entries/taut-string.md#open) is.
2. **Equal bins or fitted bins?** Let $f=3x^2$, where all natural lengths are equal and equal bins reach $C_{\rm fix}J$. Does the limit in [Theorem 5.1](#5-the-fit-picks) exceed this by a fixed amount, for all widths $c$ and prices? Simulations say yes, and there are [proofs for some widths and prices](entries/width-and-price.md#1-width-of-order-n-13).
   If so, choosing edges by their fit, with a least width and a price, does not pay when natural lengths are nearly equal. The case is not special: if the constant is $1.08$ or more, as in simulations, equal bins win even for the shape of a normal density ([details](open-problems.md#2-equal-bins-or-fitted-bins)).
3. **CART with central cuts.** Let CART cut only in the middle half of each bin, start from one bin, go on to widths far below $n^{-1/3}$, and prune with $f$ known. Is its limiting loss above $C_{\rm fix}J$? So far this is proved only for positive $C^1$ densities with $f'\ne0$ and growth from given blocks, twice the best bin width and cut once each, with a tiny excess (**Lean**, [entry](entries/fitted-trees.md#5-cuts-in-the-middle-half-against-equal-bins)).
   Simulations say 8 to 11 percent. This would show a popular method losing to bins fixed in advance.
4. **Does greedy splitting have a constant?** Does $n^{2/3}$ times the loss in [Theorem 5.4](#fewer-cuts-on-offer) converge, or does it wave for ever with $\log n$? Simulations see no wave. In the local model, a rule that cuts only at midpoints [has one](entries/greedy.md#2-the-constant) (**Lean**). So $0.29$ may not be one number. [More](open-problems.md#4-does-greedy-splitting-have-a-constant).
5. **What is a choice of cuts worth?** Let trees cut each bin only at $q$ equally spaced fractions, and take the best tree for the sample, with $f$ known. How fast does its constant fall to $C$ as $q$ grows? The excess is at least of order $q^{-2}$ and at most of order $q^{-1/2}$, up to logarithms (**Lean**, [`equal_cuts`](lean/Survey/EqualFractions.lean)). On paper the lower bound is now $q^{-5/3-s}$ for every $s>0$ (**Paper**, [Corollary 3](explore/few-cuts.md#proved-statements), refereed by an AI agent). Simulations up to $q=31$ suggest $q^{-1}$ ([more](open-problems.md#5-what-is-a-choice-of-cuts-worth)).
   This tells how many candidates a tree needs.
6. **Are equally spaced edges best?** In [Theorem 3.4](#3-the-oracle-after-the-data), zoom in on a line plus noise and allow $r$ edges per natural length. Is equal spacing best for every $r$? Then $\varphi$ would be convex and decreasing ([proof](open-problems.md#6-are-equally-spaced-edges-best)), which is also not known. Equal spacing is best to first order for large $r$, and $\varphi(2r)<\varphi(r)$ (**Lean**, [entry](entries/oracle-loss.md#open)).
7. **How random is the number of bins?** Let $f\in H^1[0,1]$ be constant on no interval. Is the variance of the number of bins of the best histogram at most $A_fn$, and is the number, centred and divided by its standard deviation, asymptotically normal? Both hold for [well-behaved densities](entries/best-partition.md#3-how-random-the-number-is) (**Lean**). This says how much the picture varies between samples.
8. **How large must $n$ be?** At what rate does $n^{2/3}\,\mathbb EL_*$ approach $CJ$ in Theorem 3.1? Is there a next term, $n^{2/3}\,\mathbb EL_*=CJ+D(f)n^{-1/3}+o(n^{-1/3})$? There is a conjectured formula for $D(f)$, with the ends, $-\int f^2$ and two small terms, which agrees with simulations for three densities. For $\frac12+x$ it gives $D\approx-0.49$, and simulations $-0.46\pm0.03$, so that the limit is within 10 percent from about $n=10^4$, and too high before that (**Simulation**, [numbers and other readings of the question](open-problems.md#8-how-large-must-n-be)). If $f$ and $|f'|$ are bounded away from zero and $f'$ is Lipschitz, the error is $O(n^{-1/6}\sqrt{\log n})$ (**Paper**, [Proposition 3](simplify/other-views.md#a-rate-in-theorem-31), checked by a second AI agent). That bound has no explicit constant. Some pilots may even share the next term with the oracle. In the local model a wrong slope costs only the square of its error (**Paper**, [Theorem 1](explore/quadratic-bound.md#2-results), refereed by an AI agent).
9. **No logarithm at any pole?** The floor $K(1+\log Z_I)$ of [section 8](#poles) gives a tree the rate of the oracle for most densities with strong poles. Does it for every tame density in $L^2$ that is not piecewise constant? One that is steep on one side only, next to a coarse dyadic point, [may be a problem](entries/roughness.md#a-floor-by-the-crowd). Then one simple rule would have the rate of the best bins at all these densities. But this floor loses a logarithm on some classes of [Theorem 8.5](#without-a-floor) (**Paper**, [Proposition 8](explore/addresses.md#6-both-floors-lose-a-logarithm-here)), and the price of that theorem loses one at strong poles (**Paper**, [Proposition 10](explore/addresses.md#7-where-the-raised-price-loses)). Is there one price that is right for both?
