# What can a histogram gain from its bins?

*A first draft, written by AI agents. No human has read this. Other agents have checked it against Lean ([opening and sections 1, 2, 3 and 6](reviews/survey-text.md), [sections 4, 5, 7 and 8](reviews/survey-text-2.md)).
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

The table gives the loss in units of $n^{-2/3}J$, where $J=\int_0^1(f|f'|)^{2/3}$ holds all that depends on $f$. Equal bins have a different integral, never smaller, because one width cannot suit every place.

| Who picks | From which list | Loss | Section |
|:--|:--|--:|:-:|
| Nobody, the bins are fixed before the data | all partitions | 0.825 | [2](#2-nobody-picks) |
| The truth, which knows $f$ and the sample | the numbers of equal bins | no better than that | [6](#6-picking-among-few) |
| The truth | edges on a list, one per natural length | 0.56 | [3](#3-the-truth-picks) |
| The truth | one cut at a time, never taken back | 0.29 | [3](#3-the-truth-picks) |
| The truth | all partitions | 0.22 | [3](#3-the-truth-picks) |
| A pilot, that is a first estimate of $f$ | all partitions | 0.22 | [4](#4-a-pilot-picks) |
| The fit, with a price on ups and downs (the taut string, for piecewise monotone $f$) | all partitions | 0.664 | [5](#5-the-fit-picks) |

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

**Theorem 1.1 (one formula)** (**Lean**, [`one_formula`](lean/Survey/Formula.lean)). *Let $f$ be a density in $H^1[0,1]$. Suppose that $c(a,b,s)=\theta b\,\psi(s/\theta)$ with $\theta=(a^2/b)^{1/3}$, for all $a,b,s>0$. Let
$s(x)>0$ for almost all $x$, and let $c(|f'|,f,s)$ be integrable. Then, with $r=s/\theta$,*
$$
\int_0^1c(|f'|,f,s)\,dx=\int_{f'\ne0}\theta f\,\psi(r)\,dx+\int_{f'=0}c(0,f,s)\,dx .
$$

Here $H^1[0,1]$ means that $f$ is the integral of a derivative with $\int f'^2<\infty$. Corners and zeros are allowed, jumps are not. The last term is the noise that a rule pays on flat stretches. It is zero for the truth, which
can use one long bin there. The theorem proves no limit for any histogram. Its use is that only $\psi$ has to be found for each new rule, and
that different rules can be drawn in one picture ([all of them](entries/oracle-loss.md#one-formula)).

**Other losses.** With a weight $v$ in the loss, $\int v(H-f)^2$, each natural length counts $v$ times as much and nothing else changes. For the best partition of the sample this is proved for every continuous $v>0$
(**Lean**, [`weighted_loss`](lean/Survey/Formula.lean)). With $v=1/f$ every natural length counts the same. This is also what one expects for likelihood, where the loss is close to
$\frac12\int(H-f)^2/f$, but there it is proved [for some rules only](simplify/natural-length.md).

**Is squared error the right yardstick?** Not for a first look at data, say Denby and Mallows ([2009](https://doi.org/10.1198/jcgs.2009.0002), section 5). Limits like ours treat $f$ as nearly a line within each bin. So they do not see spikes as narrow as a bin, or single outliers, and squared error hardly counts a spike with few observations.
Their own bins lie between equal widths and equal counts, to show both. We take the histogram as an estimate of $f$, and claim nothing about which bins show a data set best.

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

The second part is not ours. Freedman and Diaconis ([1981](https://doi.org/10.1007/BF01025868), Theorem 1.7) prove it under the same condition, and also on the whole line. Scott ([1979](https://doi.org/10.1093/biomet/66.3.605), (4) and (5)) derives it for two bounded derivatives.
For bins of varying width Kogure (1987) has the first part for smoother densities ([sources](notes/survey-sources.md#2-nobody-picks)). *Idea.* The bias of a short bin is its length cubed times $f'^2/12$, and its noise is about $f/n$. Hölder's inequality gives the best lengths. The work is to show that nothing is lost where $f'$ is
rough or $f$ is zero.

**Our example.** For $f=\frac12+x$ one can do better than a limit. With $m$ equal bins the expected loss is exactly (**Paper**: bias plus the variances of the heights)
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
*where $L$ is the least loss for the sample, chosen with $f$ known, in either of two cases: among all histograms with at most $K$ bins, or among those whose edges are on a list of $K+1$ allowed edges, $0$ and $1$ included, if that list is the best one fixed before the data.*

For $\frac12+x$ this is $1/(12K^2)$, the bias of $K$ equal bins. The edges should be dense where $|f'|^{2/3}$ is large. The height of $f$ plays no role, because the noise plays none
([where the edges go](entries/oracle-loss.md#where-the-edges-go)). Without a sample both limits are known, as best approximation of $f$ by step functions. [Burchard and Hale (1975)](https://doi.org/10.1016/0021-9045%2875%2990084-2), Theorem 1.1, have the error for every absolutely continuous $f$, and Barrow and Smith ([1978](https://doi.org/10.1090/qam/508773), Theorem 3) have the density of the edges for continuous $f'$. The theorem here adds that the sample does not change them.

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

**Where does the gain come from?** From the noise. A fixed bin has to take the increment $\Delta W$ that it gets. The oracle puts its edges where increments are small, so that high and low counts cancel within bins. Still, in every rule that
reaches this least loss to first order, two thirds of the loss is noise and one third is bias, as for fixed bins (**Lean**, [`shares`](lean/Survey/Oracle.lean)).

**In observations.** A factor of $3.75$ in the loss is a factor of $3.75^{3/2}\approx7.3$ in the sample size.

**Theorem 3.2 (what hindsight is worth)** (**Lean**, [`more_observations`](lean/Survey/Oracle.lean)). *Let $f$ be a density in $H^1[0,1]$ that is not constant. Let $N$ be the least sample size at which the best partition fixed before the data has an expected loss of at most $\mathbb EL_*$ at $n$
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

**Theorem 3.5 (how much freedom)** (**Lean**, [`list_length`](lean/Survey/Lists.lean)). *Let $f$ be a density in $H^1[0,1]$ that is not constant, and consider lists of at most $e^{b_n}$ partitions.*

* *The best lists beat the best fixed partition by a fixed factor, for all large $n$, if and only if $b_n\ge cn^{1/3}$ for some $c>0$ and all large $n$.*
* *They reach $C\int(f|f'|)^{2/3}$ in the limit if and only if $b_n/n^{1/3}\to\infty$.*

So the oracle needs a real choice in every natural length, or at least in a fixed share of them. Changes of bin width have the same threshold, $n^{1/3}$ of them (**Lean**, [`oracle_gap_iff`](lean/PseudoRegular/Critical.lean), see [freedom](entries/freedom.md)).
The number of equal bins is a single choice, and [section 6](#6-picking-among-few) shows how little it gives.

**Cuts that stay.** Let the truth build a tree. It starts with one bin, always makes the cut that lowers the true loss most, never takes a cut back, and stops where no cut helps.

**Theorem 3.6 (greedy cuts)** (**Lean**, [`one_bin`](lean/Survey/Greedy.lean)). *Let $f$ be continuous and made of finitely many pieces. On each piece $f$ is constant, or it is $C^1$ inside with $f'\ne0$ and $|f'|$ behaves like a power $|x-e|^{\alpha-1}$, $\alpha\ge1$, at each end $e$. Then there is a number
$A_f$ such that every greedy rule with a measurable loss has $\mathbb E L\le A_fn^{-2/3}$ for all $n\ge1$. Such rules exist.*

The loss is about $0.29\,n^{-2/3}J$ (**Simulation**), 1.3 times the best. Splitting does not stop too early: where $f$ is monotone, no further cuts can improve a bin at which it has stopped (**Lean**, [`stuck`](lean/Survey/Greedy.lean)).
The trouble is old edges in the wrong places ([greedy splitting](entries/greedy.md)).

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

Cross-validation of splines on equal cells is [Burman's](https://doi.org/10.1007/BF00532670) (1985, section 3d), and the first part follows from that paper in probability, up to details of the score (**Paper**, [remark](entries/attainment.md#earlier-work)). We did not find such a pilot used to choose bins.

For all partitions $a=CJ$ with $C\approx0.22$, as in [section 3](#3-the-truth-picks). On the whole line a Gaussian kernel with cross-validated width is a good pilot for all $H^1$ densities
(**Lean**, [`gauss_cv_rule`](lean/KernelCv/Kernels.lean)). There is also one rule for all densities of bounded variation on $[0,1]$, so jumps are allowed (**Lean**, [`jumps`](lean/Survey/Domains.lean)).

**Why does this not chase noise?** The rules of the [next section](#5-the-fit-picks) choose the bins by their fit to the sample, and they do chase it. Yet the two scores look almost the same. Each rule minimizes its own:
$$
\text{fit: }\int H^2-\frac2n\sum_iH(X_i),\qquad\text{pilot: }\int H^2-2\int Hg .
$$
Suppose that five observations happen to lie close together. A narrow bin around them is tall. The first score likes this, since the same five observations vouch for the bar. The second score asks the pilot. It has averaged
over hundreds of neighbours, sees nothing special there, and counts the tall bar as an error. So the noise in the heights is judged by something that hardly shares it.

**The pilot need not even be close to $f$.** It only has to rank the partitions. All histograms have the same integral, so adding a constant to it changes no comparison, and the pilot $f+100$ is perfect
(**Lean**, [`shift_exact`](lean/SmallClaims/Shift.lean)).

**How soon is this true?** Suppose we know that our density $\frac12+x$ is a line, and fit one by least squares. This pilot has mean squared error $\frac{11}{12n}$ (**Paper**: the integral is one, so only the slope is estimated, and its variance is $\frac{11}n$). Take $0.22\,n^{-2/3}J$ for the loss of the truth. By Theorem 4.1 the mean loss is then at most about
$5.3$ times that of the truth at $n=10^3$, $2.0$ times at $10^6$ and $1.3$ times at $10^9$. So the theorem alone promises little at real sample sizes. Simulations are better. With the spline, the loss divided by that of the truth, both with edges on the same fine grid and averaged over six densities, was $2.65$, $1.84$ and $1.46$ at $n=125$, $500$ and $2000$
(**Simulation**, [table](entries/attainment.md#2-one-pilot-for-many-partition-classes)).

### What is impossible

So far $f$ was fixed while $n$ grew. No sample size is enough for all densities at once. In Theorems 4.3, 5.1 and 5.2, and for the shares of bias and noise in section 3, a rule is measurable and can return only countably many partitions, as every rule on a computer does.

**Theorem 4.3 (no uniform rule)** (**Lean**, [`no_uniform`](lean/Survey/OneRule.lean)). *There is $c>0$ such that for every $A>0$ and all large $n$ the following holds. For every rule that computes a partition from the sample there is a density $f\ge\frac12$ on $[0,1]$
with $|f(x)-f(y)|\le A|x-y|$, at which the rule has at least $1+c$ times the mean loss of the best histogram for the sample.*

*Idea.* Add small waves to $f$, about as long as a natural length. The sample hardly shows which way each wave goes, but the best cuts depend on it.

For a very weak trend the price of not knowing $f$ is a simple number.

**Theorem 4.4 (the factor five)** (**Lean**, [`factor_five`](lean/Survey/TwoSlopes.lean)). *Let $b_n\ne0$ and $\sqrt n\,b_n\to0$, and take the two densities $1\pm b_n(x-\frac12)$ on $[0,1]$. For an estimator, take the ratio of its mean loss to that of the best histogram for the
sample, and the larger of the two ratios. The least possible value of this, over all measurable estimators, histograms or not, tends to $5$. It does not help to use random numbers.*

*Idea.* With $n=1000$ and $b=0.01$ the slope is a tenth of its own standard error. Nobody can see its sign, so nobody beats one flat bin, which costs $b^2/12$. The truth knows the sign. It cuts where the empirical and the true
distribution function happen to agree. Such cuts add no noise, and they bring the loss down to about $b^2/60$, a fifth.

*Earlier work.* To estimate first and then approximate is a known plan. Kon and Plaskota ([2005](https://doi.org/10.1016/j.jco.2004.11.001)) study it for random functions with a known prior. The [entry](entries/attainment.md) says what differs here.
It also has more pilots, and a rule that takes linear time.

## 5. The fit picks

**Now there is no pilot.** Each histogram is scored by its fit to the sample, and the best score wins. Most rules in use work like this.

**Why it chases noise.** Least squares minimizes $\int H^2-\frac2n\sum_iH(X_i)$, which for the usual heights is just $-\int H^2$. So it wants tall bars. Take $n=1000$ and put a bin of width $10^{-6}$ around one observation.
Its bar has height $1000$ and adds $1$ to $\int H^2$. That is almost as much as our whole density, with $\int f^2=\frac{13}{12}$.

In general, loss is bias plus noise, but the score rewards noise minus bias. The heights follow the noise, so a noisy bin fits well. Consider a natural length with room for $g$ separate short bins. In units of $f/n$ the noise of each is about a $\chi^2_1$ variable, with mean $1$.
The largest of $g$ such variables is about $2\log g$ for large $g$. Its mean is already $7.7$ for $g=100$. The more places there are, the better the noise looks. There are four ways out: allow no short bins, charge for each bin, offer fewer cuts, or charge for ups and downs instead of bins.

### A least width

Let every bin have width at least $w$, and charge a price $\lambda$ for each bin. For likelihood the rule maximizes $2\sum_i\log H(X_i)-\lambda\cdot\#\text{bins}$, so AIC is $\lambda=2$. For least squares
it maximizes $n\int H^2-\lambda\sum_IH_I(1-\frac{N_I}n)$, where the bin $I$ has height $H_I$ and $N_I$ observations. This price grows with the height, as the noise does.

**Theorem 5.1 (least width)** (**Lean**, [`wide_fit`](lean/Survey/WidthPrice.lean)). *Let $f\in H^1[0,1]$ be a density that is not uniform. Let $n^{1/3}w\to c>0$, and fix a price $\lambda\ge0$. Use either score, and let the rule pick, measurably, a partition whose score, price included, is within a fixed tolerance
of the best. Then*
$$
n^{2/3}\,\mathbb E\int(H-f)^2\;\to\;\frac1c\int_0^1f\;\mathcal C\Bigl(c^{3/2}\frac{f'}{\sqrt f},\lambda\Bigr)dx\;\ge\;CJ ,
$$
*where the function $\mathcal C$ depends on neither $f$ nor the score.*

*Idea.* On this scale the sample looks like Brownian motion with a slope, and $\mathcal C$ is the loss of the same rule there. Any price gives the right rate, even zero, because a natural length has room for only a few bins. The constant can be poor:

![Loss of fitted bins and of equal bins against the number of bins.](entries/bin-number.svg)

*Limit of the mean loss, times $nw$, for $\frac12+x$ and $w=0.4\,n^{-1/3}$. Each dot is the best fit at the price per bin beside it. Equal bins do better than the best of them. Fitted bins are **Simulation**, except the last dot. That dot and equal bins are **Lean** ([sources](entries/bin-number.md#the-answer)).*

### A price per bin

Can a price replace the width? Not quite. It has to grow with $n$, and even the best price leaves a logarithm in the loss. Let $w$ be much smaller than $n^{-1/3}$ and put $\Lambda=2\log(n^{-1/3}/w)$. This is $2\log g$ up to a constant.

**Theorem 5.2 (the critical price)** (**Lean**, [`price_loss`](lean/Survey/WidthPrice.lean) and [`price_floor`](lean/Survey/WidthPrice.lean)). *Let $f>0$ be a density on $[0,1]$ with two continuous derivatives and $f'\ne0$. Let $\Lambda\to\infty$ and $nw/\log n\to\infty$. Use either score, and let the rule pick, measurably, a
partition whose score, price included, is within one unit of the best. Let $\lambda\ge0$ and $\lambda/\Lambda\to q$. Then $(n/\Lambda)^{2/3}\int(H-f)^2$ tends in $L^1$ to*
$$
\tfrac13C_{\rm fix}J\cdot\begin{cases}q^{2/3}&\text{if }q>1,\\ s^2+\frac2s\ \text{ with }s=(2q-1)^{1/3}&\text{if }\frac12<q<1,\end{cases}
$$
*and its mean tends to infinity if $0\le q\le\frac12$. For no sequence of prices $\lambda\ge0$ is the lower limit of the mean below $\frac13C_{\rm fix}J$.*

As $q$ passes $1$ the loss falls by a factor three. At $q=1$ smaller terms of the price decide ([where it falls](entries/width-and-price.md#2-the-jump-at-the-critical-price)).

*Why there.* A noise bin gains about $\Lambda$. In the middle of a long bin it needs two new cuts, so it pays only if $2\lambda<\Lambda$. Next to an existing cut it needs one, and pays if $\lambda<\Lambda$. So just below $\Lambda$ every ordinary cut carries one
noise bin. Just above, none does.

*Why three.* Just below $\Lambda$ the sum is that of section 2, with noise $\Lambda$ per bin in place of $1$. The bins are $(6\Lambda)^{1/3}$ natural lengths long, and the loss is one third bias and two thirds noise. Just above $\Lambda$ the bins are as long, but the noise is gone. Only the third that is bias is left.

Every fixed price, such as AIC's, is too low in the end. The price of BIC grows. With cuts at the observations, which the theorem does not cover, and $n$ from $10^3$ to $10^5$ it lost $4.5$ to $7.1$ for our density, in units of $n^{-2/3}J$. A rule for equal bins lost about $1$. At a sharp peak, $0.9+10e^{-100x}$, BIC had $2.2$ to $2.9$ and equal bins $5.6$ to $6.0$ (**Simulation**,
[table](entries/width-and-price.md#6-usual-penalties)).

**Choosing a number of bins is not another way out.** One can fit with each number of bins $k$, and then choose $k$. At widths of order $n^{-1/3}$ this is the same as a price.

**Theorem 5.3 (a number is a price)** (**Lean**, [`number_price`](lean/Survey/NumberPrice.lean)). *Let $f$ be a positive $C^1$ density on $[0,1]$ that is not uniform, and $n^{1/3}w\to c>0$.
For each $k\le1/w$ let $H_k$ be a measurable least squares fit with $k$ bins of width at least $w$. Let its score $T_k$ be within $\tau\ge0$ of the least, with $nw\tau\to0$, and let $L_k$ be its loss. There is a function $D$ on the real line, which depends on $f$ and $c$ only, such that:*

* *Every $z\in(0,1)$ has a price $p$: if $kw\to z$, then $nw\,\mathbb EL_k\to D(p)$. Every real $p$ is the price of some $z\in(0,1]$.*
* *If $\hat k$ minimizes $T_k+\frac pnk$, measurably, for a fixed $p\ne0$, then $nw\,\mathbb EL_{\hat k}\to D(p)$.*
* *$nw\,\mathbb E\min_kL_k\to\inf_pD(p)$.*

*Idea.* The best fit at a price is also the best fit with its own number of bins. Conversely, one can change the price stretch by stretch until the number is the wanted one. A negative price is a reward for bins.

Let $f$ be as in the theorem. A hold-out sample finds a $k$ that is as good as the best one, to first order. But if $w$ is much smaller than $n^{-1/3}$, the best $k$ is itself poor. It loses to
$\lfloor n^{1/3}\rfloor$ equal bins by a factor that tends to infinity. Both are **Lean** under conditions on [$w$](entries/bin-number.md#setting), on $\tau$ and on the [hold-out sample](entries/bin-number.md#without-a-smooth-estimate) ([`held_out_matches`](lean/Survey/BinNumber.lean), [`hindsight_beaten`](lean/Survey/BinNumber.lean)).

### Fewer cuts on offer

CART makes the cut that improves the fit most, goes on in both parts, and then *prunes*, that is, undoes cuts that were not worth it. Cuts lie midway between observations. Growth stops at a *least size* $h=\max(w,m/n)$: every bin must have width
at least $w$ and at least $m\ge1$ observations.

**Theorem 5.4 (CART)** (**Lean**, [`rate_iff`](lean/Survey/Trees.lean) and [`small_floor`](lean/Survey/Trees.lean)). *Let $f$ be a positive $C^1$ density on $[0,1]$ that is not uniform. Grow with least squares or with likelihood, and let $h\le1$. The best pruning, chosen with $f$ known, has mean loss $O(n^{-2/3})$ if and
only if, for all large $n$, $h$ lies between two fixed positive multiples of $n^{-1/3}$. If $n^{1/3}h\to0$, there is $c_f>0$ such that, with probability tending to one, every pruning has loss at least*
$$
c_f\,(\log\log M)^{2/3}\,n^{-2/3},\qquad M=\min\bigl(n^{1/3},1/(n^{1/3}h)\bigr).
$$

*Idea.* Near the ends of a bin the noise is wildest and the slope weakest, so CART cuts there. Each halving of the distance to the end is a partly new draw of the noise. That makes about $\log M$ draws, and the largest is about $2\log\log M$. Pruning can drop such a cut but not move it. So this takes the place of $\Lambda$. The effect is slow: at $n=10^6$ the double logarithm is at most about $1.5$.

The cure is to offer fewer cuts. Let every offered cut leave a fixed share of the width on both sides, as halving does. Then a fixed price per bin is enough for the rate $n^{-2/3}$, if it is above a bound that depends on that share and on the bounds of $f$. This holds for least widths far below $n^{-1/3}$, down to $a\log n/n$ for any fixed $a>0$, on which the price then depends too
(**Lean**, [`high_price`](lean/Survey/TreePrices.lean), for $f\in H^1[0,1]$, and with likelihood also $f$ bounded away from zero).

### A price on turns: the taut string

One fitted rule searches all partitions without a least width, and for many densities it still beats all bins fixed in advance. Draw a tube of radius $\varepsilon$ around the empirical distribution function and pull a string tight through it, from $(0,0)$ to $(1,1)$. Its straight pieces
are the bins. Its slope $s$ minimizes
$$
\frac12\int s^2-\frac1n\sum_is(X_i)+\varepsilon\cdot\mathrm{TV}(s),
$$
where $\mathrm{TV}$ is the total variation, the sum of all ups and downs (**Lean**, [`string_minimizes`](lean/Survey/TautString.lean), where $s(X_i)$ at a jump is the larger value).

A staircase that only goes up costs the same with ten steps as with a thousand. A spike costs twice its height, because one has to come down again. So on a rising stretch a chance cluster gets no bar of its own.

![The taut string and its histogram.](notes/taut-string.png)

*A simulated sample with $n=200$ and $\varepsilon=0.06$.*

**Theorem 5.5 (taut string)** (**Lean**, [`string_risk`](lean/Survey/TautString.lean), [`string_constant`](lean/Survey/TautString.lean), [`string_rule`](lean/Survey/TautString.lean)). *Let $f\in H^1[0,1]$ be a density, and let $[0,1]$ be a finite union of intervals on which $f$ is monotone. Let $n^{2/3}\varepsilon_n\to\infty$ and $\varepsilon_n=O(n^{-1/2})$. The histogram $H$ with the
bins of the string, where an observation at an edge counts for the bin in which the string is steeper, has*
$$
n^{2/3}\,\mathbb E\int(H-f)^2\;\to\;G\int_0^1(f|f'|)^{2/3},\qquad0.6635<G<0.6645 .
$$
*If $f$ is not uniform and $n$ is large, its mean loss is less than $0.81$ times that of every partition fixed before the data, and more than $2.04$ times that of the best partition for the sample.*

So $\varepsilon_n=cn^{-1/2}$ will do for any $c>0$. *Idea.* On a rising stretch the string is, up to a shift, the highest convex function below the empirical distribution function. Its slope is the classical (Grenander) estimator of a monotone density. The error of that at $x$ is known: about $(4f|f'|/n)^{1/3}Z$, where the law of $Z$ is the same for all $f$. Its square integrates to $n^{-2/3}J$ times $4^{2/3}\operatorname{Var}Z=G$.

Its loss $G$ is three times $C$. This is not for lack of bins. It has at least $1.32$ per natural length, with probability tending to one (**Lean**, [`string_count`](lean/StringBins/Count.lean)), and with $1.33$ the truth would lose only $0.23$ (**Simulation**). The string cuts at the corners of a hull, and the
best cuts are [elsewhere](#7-what-the-best-histogram-looks-like).

*Earlier work.* Sorba ([2017](https://theses.hal.science/tel-01515957)) has the lower price $\frac12\Lambda$ for regression on a grid. That trees cut near the ends is well known, see
[Ishwaran (2015)](https://doi.org/10.1007/s10994-014-5451-2). Davies and Kovac use the string for regression ([2001](https://doi.org/10.1214/aos/996986501)) and for densities ([2004](https://arxiv.org/abs/math/0410071)), and trace it back to the 1970s. In regression they prove that its error is at most of order $(\log n/n)^{1/3}$ away from the peaks, without a constant ([2001](https://doi.org/10.1214/aos/996986501), Theorem 6).
That a price of logarithmic order is enough for a search over all partitions of a grid is known, for example from Barron, Birgé and Massart ([1999](https://doi.org/10.1007/s004400050210), Theorem 2 and (3.17)). They use likelihood and Hellinger distance, and their bound holds for every density and every $n$. It gives the rate $(\log n/n)^{2/3}$ if $\sqrt f$ has bounded variation ((4.35) there). That is also the order in Theorem 5.2 if $w=n^{-a}$ with $\frac13<a<1$. They leave the constant in the price open, and that constant is what Theorem 5.2 is about. More in the entries on [width and price](entries/width-and-price.md#earlier-work), [the number of bins](entries/bin-number.md#earlier-work), [trees](entries/fitted-trees.md#earlier-work) and the
[taut string](entries/taut-string.md#earlier-work).

## 6. Picking among few

In practice one often chooses among few things: how many equal bins, or where to put two or three cuts. Then hindsight has little to offer. But the two cases differ in what the data can do.
The number of equal bins can be chosen almost perfectly. A few free cuts cannot, and they cost more than the heights.

### Equal bins, AIC and hindsight

Cut $[0,1]$ into $m$ equal bins. AIC chooses $m$ from the data. How much worse is that than the best fixed $m$, and than the best $m$ for the sample?

Let $H_m$ be the histogram. **AIC** minimizes $-\frac1n\sum_i\log H_m(X_i)+\frac{m-1}n$ over all $m\ge1$. The loss $L_m$ is the Kullback-Leibler divergence from $f$ to $H_m$. If a bin is empty this is infinite, so in that case $H_m$
is first mixed with a uniform density of weight $\frac1n$. Put
$$
R^*=\inf_{m\ge1}\mathbb E L_m,\qquad \Gamma=R^*-\mathbb E\inf_{m\ge1}L_m .
$$
$R^*$ is the expected loss of the best fixed number, and $\Gamma$ is the **hindsight gain**.

**Theorem 6.1 (AIC loses half of what hindsight gains)** (**Lean**, [`aic_cost`](lean/Survey/EqualBins.lean)). *Let $f$ be a density in $H^1[0,1]$ that is not constant, with $f\ge\varepsilon>0$ and*
$$
\int_0^{1-t}(f'(x+t)-f'(x))^2dx\le At\quad\text{for some }A\text{ and all }0<t\le1. \qquad\text{(S)}
$$
*Let $\hat m$ minimize AIC over all $m\ge1$, with ties broken so that $L_{\hat m}$ is measurable. Then for all large $n$ the mean $\mathbb EL_{\hat m}$ is finite and larger than $R^*$, and*
$$
\frac{\mathbb E L_{\hat m}-R^*}{\Gamma}\to\frac12,\qquad \frac{\mathbb E L_{\hat m}}{\mathbb E\inf_mL_m}\to1 .
$$

Condition (S) allows $f$ to have corners. Two bounded derivatives are enough. So AIC matches the best number of bins to first order, and at second order it does a little *worse* than a number fixed in advance.
The first-order part was known in close forms ([earlier work](entries/regular.md#earlier-work)).

*Idea.* When chance puts a grid close to $f$, it tends to give it a poor training score. After removing what all grids share, the noise in the loss and the noise in AIC have correlation $-\frac12$. So AIC leans away from the grids that hindsight would
take. The cause is not the penalty: with the exact expected correction in its place the limit is the same $\frac12$ ([details](entries/regular.md#aic-and-cross-validation)).

**Theorem 6.2 (cross-validation)** (**Lean**, [`cross_cost`](lean/Survey/EqualBins.lean)). *Take the loss $\int(H_m-f)^2$ and leave-one-out cross-validation instead. Under the same conditions on $f$, now with zeros allowed, the same holds with $\frac12$ replaced by*
$$
\frac1{\sqrt{1+3u}},\qquad u=\frac{\int ff'^2}{\int f'^2\int f^2}.
$$

For $\frac12+x$ this is $0.52$.

*The first-order part is Burman's* ([1985](https://doi.org/10.1007/BF00532670)). Let $f$ be any bounded density on $[0,1]$ that is not itself a histogram with equal bins, and allow $m\le n^{2-\delta}$ for a small $\delta>0$. The paper proves that the least loss divided by the least expected loss tends to one in probability, and that cross-validation, in a form that differs from ours by factors $1+O(\frac1n)$,
has loss divided by the least loss tending to one (Corollary to Lemma 2.1 and Theorem 2.3, pp. 612–615). So it was known that hindsight over the number of equal bins gains nothing to first order. We add expected values, all $m\ge1$, and the second order.

**Second order is not small.** The gain $\Gamma$ is a share of order $\sqrt{\log n}\,/\,n^{1/6}$ of the loss, and $n^{1/6}$ is only 10 for a million observations. For $\frac12+x$ and likelihood loss
(**Simulation**, [table](entries/regular.md#aic-at-real-sample-sizes)):

| $n$ | Best fixed $m$ | Hindsight gains | AIC loses |
|--:|--:|--:|--:|
| 1,000 | 6 | 25% | 57% |
| 10,000 | 12 | 20% | 31% |
| 100,000 | 26 | 16% | 19% |

Both are in percent of $R^*$. The ratio of the two columns is still far from $\frac12$ at these sizes. And one can do better than AIC. For squared loss, fit a rough linear spline to the data first and take the number of bins whose
histogram is closest to it. Under the conditions of Theorem 6.2, this is *the same* number that hindsight picks, with probability tending to one (**Lean**, [`exact_choice_unit_rate`](lean/RegularSecond/Other/Recovery.lean), see [equal bins](entries/regular.md#rules-computed-from-the-sample)). The spline does not know the noise in the bins, so it does not lean the wrong way.

### A fixed number of fitted bins

Now fix the number of bins and let the data place the cuts, by least squares. Take two bins and $f=\frac12+x$. With endless data the cut is at $\frac12$, the heights are $\frac34$ and $\frac54$, and the loss is $\frac1{48}\approx0.021$.

With $n$ observations the heights have errors of order $n^{-1/2}$ if the cut is known. But the cut has an error of order $n^{-1/3}$, and the heights follow it. Around the best cut the true loss is a parabola, and the noise in the score is a Brownian motion. At distance $u$ they are of
size $u^2$ and $\sqrt{u/n}$, which balance at $u=n^{-1/3}$. That is of the order of one natural length.

So the fit loses order $n^{-2/3}$ from its cuts, and $\frac1n$ from its heights. It also flatters itself. Let $T_k$ be its training score $\int\hat g^2-\frac2n\sum_i\hat g(X_i)$, and let $\Delta_k=\mathbb E\bigl[L_k-\int f^2-T_k\bigr]$ be the expected gap between the loss and the score.

**Theorem 6.3 (factor four)** (**Lean**, [`gap_four`](lean/Survey/BinNumber.lean)). *Let $f$ be positive with a continuous derivative on $[0,1]$. Fix $k\ge2$ and a least width $w>0$. Suppose that among all histograms of $f$ itself with $k$ bins of width at least $w$ exactly one has the least loss $L_k^*$, that its bins are wider than $w$, and that
the second derivative of the loss in the cuts is positive definite there. Let $L_k$ be the loss of fits whose score is within $\tau_n$ of the best, $n^{2/3}\tau_n\to0$. Then for some $m>0$*
$$
n^{2/3}(\mathbb EL_k-L_k^*)\to m,\qquad n^{2/3}\Delta_k\to4m .
$$

For the same $f$ with fixed cuts the factor is exactly two, for every $n$ (**Lean**, [`gap_two`](lean/Survey/BinNumber.lean)). That is the two in AIC. *Idea of the four.* The fit gains $M$ in score by moving the cut. Because the noise grows like $\sqrt u$ and the loss like $u^2$, the loss
goes up by only $\frac13M$. The gap is $\frac43M$, four times as much.

In the example $m\approx0.42$ (**Simulation**). At $n=1000$ the leading terms are $0.0042$ for the extra loss and $0.0167$ for the correction that an honest score needs. AIC's correction is $0.0019$, too small by a factor of nine, and the factor grows like $n^{1/3}$. So a count
of parameters says little about the price of fitted cuts. What a corrected score can do is in the entry on [the number of bins](entries/bin-number.md).

Hindsight is no help either. With a fixed number of bins it gains at most the sum of the heights divided by $n$ (**Lean**, [`hindsight_cuts`](lean/FixedLink/Hindsight.lean)), here $\frac2n$. So the cuts are worth fixing in advance, if one can. The full limit law of cuts and heights,
and what happens when the best cut is not unique, are in the entry on [fixed bins](entries/fixed-bins.md).

## 7. What the best histogram looks like

**How many bins does the best histogram have, and how many observations are in each?** We are back with the truth of [section 3](#3-the-truth-picks), which knows $f$ and the sample. For $\frac12+x$ and $n=10^6$ the best number of equal bins is $55$. The best histogram of all has about $5000$ bins,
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

So the number of bins says little about the quality of a histogram. A rule with a pilot can have the same number and the same contents as the truth, to first order (**Lean**, [`one_rule`](lean/Survey/OneRule.lean)). Another reaches the same risk on a grid of at most $2\sqrt n$ cells (**Lean**, [`linear_time`](lean/Survey/Attainment.lean), [`square_bound`](lean/LinearTime/Work.lean)).

### How much the number varies

**Theorem 7.2 (normal limit)** (**Lean**, [`normal_limit`](lean/Survey/CountLimit.lean)). *Let $f$ be a normal, Cauchy, exponential or Gamma density, or a Beta density that is not uniform. On an unbounded interval the bins are bounded, lie in the interval and cover the sample, and the histogram is zero elsewhere. If $\int f^2=\infty$, which a pole can cause, the loss is $\int(H^2-2Hf)$. Let $m$ be the least number of occupied bins of partitions with loss arbitrarily close to the least, or the greatest. Then*
$$
\frac{m-\mathbb Em}{\sqrt n}\;\to\;N(0,v)\quad\text{in law},
$$
*with one $v>0$ for all these densities.*

Simulations give $v=0.375\pm0.015$ (**Simulation**), so the standard deviation is about $610$ at $n=10^6$.

*Idea.* In one natural length the number of bins has a size of order $\sqrt N$ and varies by as much, so its variance is of order $N$. Distant natural lengths are nearly independent, so the variances add up. But the sum of all $N$ is $n$, the whole sample. This is why $f$ drops out. Some other
smooth densities behave differently. There are some, constant on no interval, for which the variance divided by $n$ has two limit points, and so no limit (**Lean**, [`no_variance_limit`](lean/Survey/CountLimit.lean)).

### Flat pieces

Where $f$ is constant, the natural length is infinite and one bin is enough. But the empirical distribution function still crosses the line. A cut there adds no noise, and there is no bias to save. So there are ties. For the uniform density the least number of bins is $1$. The greatest
has mean about $\sqrt{\pi n/2}$ (**Lean**, [`uniform_oracle_mean_tendsto`](lean/StepCounts/Asymptotics.lean)), which is $40$ at $n=1000$. All these partitions give the same histogram, the flat one.

More generally, if $f$ is positive with two continuous derivatives on $[0,1]$, flat pieces allowed, then all best partitions give the same function, with probability at least $1-Ce^{-cn^{1/6}}$ for some $c,C>0$ that depend on $f$ (**Lean**, [`one_best`](lean/Survey/OneBest.lean)). Here an observation at an edge may count for the bin on either side, and then a best partition exists.

### Edges on a grid

Programs search a grid. Then the crossings are missed by a little, and the shortest bins no longer pay.

**Theorem 7.3 (grids)** (**Lean**, [`grid_order`](lean/Survey/GridBins.lean)). *Let $f\in H^1[0,1]$ be a positive density that is not uniform. Let $m_M$ be the least number of occupied bins of a best partition with edges at multiples of $1/M$. There are $c,C>0$ such that for all large $n$ and all $M\ge1$ at once $\mathbb Em_M$ is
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

Formula (1) needs a fixed density, a large sample and a cost that settles within a natural length. Here are six ways to leave this setting. After the first two the formula for the loss still holds, but other things break.

### Six limits

**Jumps.** At a jump there is no slope, and so no natural length. Someone who knows $f$ just cuts there.

**Theorem 8.1 (jumps)** (**Lean**, [`jumps`](lean/Survey/Domains.lean)). *For every density $f$ of bounded variation on $[0,1]$ the oracle has $n^{2/3}\,\mathbb EL_*\to CJ$, where $f'$ is the derivative almost everywhere. One rule, computed from the sample alone, has this limit for all of them.*

Simple pilots pay. With a Gaussian kernel pilot of one fixed width, reflected at the ends, the mean loss is at least of order $n^{-1/2}$ for every small width, if $f$ jumps inside $[0,1]$ and is in $H^1$ between its jumps
(**Lean**, [`jump_floor`](lean/PilotJump/Main.lean), [entry](entries/attainment.md#5-tails-and-jumps)).

**Tails.** The loss needs no condition on them. For densities of bounded variation on the whole line Theorem 8.1 still holds (**Lean**, [`unbounded`](lean/Survey/Domains.lean)). The number of bins does. On $[0,1]$ it is of order $n^{2/3}$ ([section 7](#7-what-the-best-histogram-looks-like)), but in a heavy tail the best histogram puts bins around
single observations.

**Theorem 8.2 (tails)** (**Lean**, [`no_sublinear_rate`](lean/RateLadder/Sublinear.lean)). *Let $r_n>0$ and $r_n/n\to0$. Some smooth, positive, symmetric density in $H^1(\mathbb R)$ decreases on $[0,\infty)$, and for it the least number of occupied bins of a best histogram, divided by $r_n$, tends to infinity in probability.*

So no rate below $n$ covers all tails ([entry](entries/best-partition.md#1-the-number-of-bins)).

**Weak trends.** Let the slope shrink until the whole interval is less than one natural length. This is the setting of [Theorem 4.4](#4-a-pilot-picks). To first order the loss of the oracle then depends on the slope and not on $n$, and formula (1) is far too large
([entry](entries/attainment.md#weak-trends)).

**Whole classes.** All limits are for one $f$ at a time. Over all densities with bounded slope no rule keeps up with the oracle ([Theorem 4.3](#4-a-pilot-picks)). Even near one good density $f$, no estimator stays at $CJ(f)$ uniformly.

**Theorem 8.3 (near one density)** (**Lean**, [`local_bound`](lean/Survey/TautString.lean)). *Let $f$ be a positive $C^1$ density on $[0,1]$, not uniform. There is $A$ such that for all large $n$ every estimator, histogram or not, has a density $g$ with $|g-f|\le An^{-1/3}$ everywhere, rising and falling where $f$ does, at which its mean
loss is at least $0.34\,n^{-2/3}J(f)$. This is more than $1.04\,CJ(f)n^{-2/3}$.*

The comparison is with the oracle at $f$. At $g$ the oracle may lose more than at $f$ too.

Such a $g$ bends unseen, within a few natural lengths ([entry](entries/taut-string.md#4-the-string-as-a-pilot)).

**Very small widths.** Fit by least squares with $k$ bins of width at least $w$. If $w$ is tiny, the fit finds the closest pairs of observations and puts a spike on them.

**Theorem 8.4 (close pairs)** (**Lean**, [`perfect_short`](lean/ShortBins/Main.lean)). *Let $f\in H^1[0,1]$ be a positive density, not uniform. Let $n^{\kappa}\le n^2w\le n^{3/5-\kappa}$ for some $\kappa>0$ and all large $n$, and let each fit be within $\tau$ of the best score, with $(n^2w)^{2/3}\tau\to0$. Let $L_k$ be the loss with $k$ bins, $k\le1/w$. Then*
$$
(n^2w)^{2/3}\,\mathbb E\min_kL_k\;\to\;3^{-1/3}\int_0^1|f'|^{2/3}.
$$

For $w=n^{-3/2}$ this is order $n^{-1/3}$ in place of $n^{-2/3}$, and $J$ is gone ([entry](entries/bin-number.md#5-when-is-hindsight-itself-poor)).

**Flat densities.** If $f$ is uniform, one bin has loss zero, and by chance [finer partitions](#flat-pieces) fit perfectly too.

**Theorem 8.5 (birthdays)** (**Lean**, [`bins_count_trees`](lean/StepCounts/TreeLaw.lean)). *Let $f$ be uniform on $[0,1]$ and $n\ge1$. Almost surely there is one finest best partition. It has $r$ occupied bins with probability $r\,n(n-1)\cdots(n-r+1)/n^{r+1}$, for $1\le r\le n$.*

That is the number of people one can ask before a birthday repeats, if a year has $n$ days ([entry](entries/best-partition.md#2-what-is-in-the-bins)).

### Eight open problems

1. **The price of not knowing the slope.** Let $f$ be increasing, positive and $C^1$. Take the worst mean loss of a histogram rule, in units of $n^{-2/3}J(f)$, over increasing densities within $Bn^{-1/3}$ of $f$, for large $n$ and then large $B$. What is the least value, and can one rule reach it and also have $CJ$ at every fixed $f$?
   Theorem 8.3 gives the lower bound $0.34$. In simulations no estimator gets below $0.73$, and the string has about [$0.885$](entries/taut-string.md#4-the-string-as-a-pilot). An answer would say how good the [taut string](entries/taut-string.md#open) is.
2. **Equal bins or fitted bins?** Let $f=3x^2$, where all natural lengths are equal and equal bins reach $C_{\rm fix}J$. Does the limit in [Theorem 5.1](#5-the-fit-picks) exceed this by a fixed amount, for all widths $c$ and prices? Simulations say yes, and there are [proofs for some widths and prices](entries/width-and-price.md#1-width-of-order-n-13).
   If so, choosing edges by their fit, with a least width and a price, does not pay when natural lengths are nearly equal. A pilot does not have this problem.
3. **CART with central cuts.** Let CART cut only in the middle half of each bin, start from one bin, go on to widths far below $n^{-1/3}$, and prune with $f$ known. Is its limiting loss above $C_{\rm fix}J$? Yes, for positive $C^1$ densities with $f'\ne0$, if it starts from given blocks, twice the best bin width, and cuts each once (**Lean**, [`middle_half_sample`](lean/MiddleCut/Sample.lean)).
   The proved excess is tiny, a thirtieth of a percent, and simulations say 8 to 11 percent. This would show a popular method losing to bins fixed in advance ([entry](entries/fitted-trees.md#5-cuts-in-the-middle-half-against-equal-bins)).
4. **Does greedy splitting have a constant?** Does $n^{2/3}$ times the loss in [Theorem 3.6](#3-the-truth-picks) converge, or does it wave for ever with $\log n$? Simulations see no wave. In the local model, a rule that cuts only at midpoints [has one](entries/greedy.md#2-the-constant) (**Lean**). So $0.29$ may not be one number.
5. **What is a choice of cuts worth?** Let trees cut each bin only at $q$ equally spaced fractions, and take the best tree for the sample, with $f$ known. How fast does its constant fall to $C$ as $q$ grows? The excess is at least of order $q^{-2}$ and at most of order $q^{-1/2}$, up to logarithms (**Lean**, [`equal_price`](lean/CountGap/Upper.lean)). Simulations suggest $q^{-1}$.
   This tells how many candidates a tree needs.
6. **Are equally spaced edges best?** In [Theorem 3.4](#3-the-truth-picks), zoom in on a line plus noise and allow $r$ edges per natural length. Is equal spacing best for every $r$? Is $\varphi$ decreasing? Equal spacing is best to first order for large $r$, and $\varphi(2r)<\varphi(r)$ (**Lean**,[entry](entries/oracle-loss.md#open)).
7. **How random is the number of bins?** Let $f\in H^1[0,1]$ be constant on no interval. Is the variance of the number of bins of the best histogram at most $C_fn$, and is the number, centred and divided by its standard deviation, asymptotically normal? Both hold for [well-behaved densities](entries/best-partition.md#3-how-random-the-number-is) (**Lean**). This says how much the picture varies between samples.
8. **How large must $n$ be?** At what rate does $n^{2/3}\,\mathbb EL_*$ approach $CJ$ in Theorem 3.1? No rate is proved. With one, the constants would say something about a given sample.
