# What the best partition looks like

*Written by an AI agent. No human has read this. A [literature check](../../literature/irregular-count/README.md) of 31 December 2026 covers the number of bins, their contents, ties, a price per bin and grids. Some close papers could not be opened, so nothing here is claimed to be new. Proofs in Lean are linked at each theorem, and the written ones are [listed by topic](../notes/theorems.md#where-the-written-proofs-are).*

## The answer

Take the histogram that is closest to the density $f$ for the sample at hand. How many bins does it have, what is in them, and how much does this vary from sample to sample?

* **It has very many bins.** For edges placed freely the number is about $\kappa\,n^{2/3}\int(f|f'|)^{1/3}$ with $\kappa\approx0.52$, and not $n^{1/3}$ as for equal bins.
* **Most bins are tiny.** The share of bins with exactly one observation tends to $e^{-1}$, and with $k$ observations to $e^{-k}k^{k-1}/k!$. On $[0,1]$ this is the same for every density in $H^1$ that is not uniform. Very heavy tails and steep poles have other shares.
* **The number is close to normal**, with a variance of about $0.375\,n$. This is the same for all usual densities without a flat piece, but not for every smooth density.
* **Flat pieces cause ties.** Where $f$ is constant one can cut some bins at no cost. This gives a random number of extra bins, of order $\sqrt n$.
* **On a grid there are fewer bins.** With $M$ cells the number grows like $M$, then like $n^{4/15}M^{1/5}$, and stops at $n^{2/3}$ when $M$ reaches $n^2$.

**One idea explains all of these.** Measure length in [natural lengths](oracle-loss.md#natural-lengths), the distance over which the change in $f$ stands out from the noise. Then every density looks the same: a line plus noise. Most of the bins sit in clusters of very short ones, and they gain almost nothing. So their number depends on one thing only, the shortest bin that is still worth having.

| What limits the bins | Shortest useful bin, in natural lengths | Bins per natural length | Theorem |
|:--|:--|:--|:--|
| Only the sample, $N$ observations per natural length | $N^{-1}$ | $N^{1/2}$ | [1](#1-the-number-of-bins) |
| A grid with $r\ge1$ places per natural length | $r^{-2/5}$ | $r^{1/5}$ | [6](#5-edges-on-a-grid) |
| A price $s\le1$ for each bin | $s^{1/3}$ | $s^{-1/6}$ | [7](#6-fewer-bins-at-almost-no-cost) |
| A loss of $\varepsilon\le1$ more than the least | $\varepsilon^{2/5}$ | $\varepsilon^{-1/5}$ | [7](#6-fewer-bins-at-almost-no-cost) |

*The table gives orders, by a scaling argument explained in [Why](#why). The theorems have the exact statements.*

## Setting

A sample of size $n$ comes from a density $f$. A histogram $H$ has finitely many bins, and the height of a bin $I$ is $N_I/(n|I|)$, where $N_I$ is its number of observations. The bins are bounded, lie in the interval that carries $f$, and cover all observations. Elsewhere $H=0$. Its loss is $\int(H-f)^2$. If $\int f^2=\infty$, as for some densities with poles, we leave out $\int f^2$ and take $\int(H^2-2Hf)$. The partition is chosen after seeing the sample, with $f$ known. It is the *oracle* of [the entry on the loss](oracle-loss.md). The symbols are in the [common table](../README.md#symbols). Names after *short:* are readable restatements of the theorems in Lean, collected in [one folder](../lean/Survey/README.md).

A best partition need not exist, since an edge may want to be just before or just after an observation. So we look at partitions whose loss comes arbitrarily close to the infimum. $m^-$ and $m^+$ are the least and the greatest number of **occupied** bins among them. A statement about $m^\pm$ holds for both.

* **Tame** density: it can be defined by formulas from an o-minimal structure on the reals. All usual named densities are tame. Such an $f$ has finitely many pieces, and on each it is constant, or smooth with $f'\ne0$ and convex or concave. Jumps, zeros, poles and heavy tails are allowed. That the usual formulas give such a structure is a known theorem, which Lean does not contain. So Lean has the results for named densities directly.
* **Flat piece**: a maximal interval on which $f$ is constant and positive.
* *Not uniform*: $f$ is not constant on $[0,1]$. The density $\frac12+x$ satisfies the hypotheses of Theorems 1, 2, 6 and 7 ([`density_h1`](../lean/H1Counts/Public.lean), [`linear_nonuniform`](../lean/StatementAudit.lean)).

**Two sizes.** With $\theta=(f'^2/f)^{1/3}$ the natural length at $x$ is $\ell(x)=1/(\theta(x)n^{1/3})$. It holds about
$$N(x)=nf\ell=\Bigl(\frac{n^2f^4}{f'^2}\Bigr)^{1/3}$$
observations, which is of order $n^{2/3}$. A grid with $M$ cells on $[0,1]$ has $r(x)=M\ell(x)$ places in it.

## Results

### 1. The number of bins

By the table there are $\kappa\sqrt N$ bins in a natural length, so $\kappa\sqrt N/\ell=\kappa\,n^{2/3}(f|f'|)^{1/3}$ per unit of $x$. The theorem says that these add up.

**Theorem 1** (Lean, [`oracle_count_ae`](../lean/AlmostSure/FinalMain.lean); short: [`number_and_contents`](../lean/Survey/Contents.lean)). *There is a universal $\kappa>0$ such that for every density $f\in H^1[0,1]$, almost surely,*
$$\frac{m^\pm}{n^{2/3}}\to\kappa\int_0^1(f|f'|)^{1/3}.$$
*The same holds for every sequence of partitions with loss within $\tau_n=o(n^{-7/3})$ of the infimum.*

For the uniform density the limit is zero. In Lean $\kappa$ is `countC`, and it is positive ([`countC_pos`](../lean/SharpCount/KappaConst.lean)). The value $0.52\pm0.04$ is Simulation ([local model](../notes/local-model.md)). The limit also holds on the line and the half-line, in probability, if $f\in H^1$, $f$ is monotone far out and $\mathbb E|X|^a<\infty$ for some $a>0$ (Lean, [`line_count_law`](../lean/LineCount/Main.lean), [`half_law`](../lean/LineCount/Bridge.lean)).

**What tails can do** (Lean). The lower bound never fails, and the upper bound can.

| Density on the line | Number of bins | Lean |
|:--|:--|:--|
| Every $f\in H^1(\mathbb R)$ | $m^-\ge c_f\,n^{2/3}$ with probability tending to one, and $\mathbb E\,m^+=o(n)$ | [`LineH1.lower`](../lean/LineUpper/Order.lean), [`LineH1.sublinear`](../lean/LineUpper/Sublinear.lean) |
| Normal, Cauchy | order $n^{2/3}$ | [`normal_order`](../lean/LineUpper/Order.lean), [`cauchy_order`](../lean/LineUpper/Order.lean) |
| Tail $1/(x\log^px)$, $1<p<\frac32$ | order $n^{1/p}$ | [`power_order`](../lean/LineUpper/TwoSided.lean) |
| Tail $1/(x\log x\,(\log\log x)^2)$ | order $n/\log n$ | [`log_order`](../lean/LineUpper/TwoSided.lean) |
| For each $r_n=o(n)$ a suitable smooth $f$ | $m^-/r_n\to\infty$ in probability | [`no_sublinear_rate`](../lean/RateLadder/Sublinear.lean); short: [`heavy_tails`](../lean/Survey/Tails.lean) |

### 2. What is in the bins

**Theorem 2** (Lean, [`oracle_contents_ae`](../lean/AlmostSure/FinalMain.lean); short: [`number_and_contents`](../lean/Survey/Contents.lean)). *Let $f\in H^1[0,1]$ be a density that is not uniform, and take partitions as in Theorem 1. Almost surely the share of occupied bins with $k$ observations tends to*
$$p_k=\frac{e^{-k}k^{k-1}}{k!},\qquad k=1,2,\dots,$$
*and the sum over $k$ of the absolute errors tends to zero.*

The first shares are $0.368$, $0.135$ and $0.075$. This is the **Borel law**: the size of a family tree in which each member has a Poisson number of children with mean one. Its mean is infinite. Most bins have few observations, but most observations are in large bins.

**Bins are trees.** For the uniform density, which Theorem 2 leaves out, this picture is exact for every $n$. In a map of $\{1,\dots,n\}$ to itself every point ends on a cycle. Each point on a cycle is the root of a tree, which holds the points that first reach a cycle there. Many partitions are best for the uniform density. Exactly one of them, the *finest*, has all edges of all the others.

*Take $n$ uniform observations. The contents of the bins of the finest best partition, from left to right, have the joint law of the sizes of the trees of a uniformly random map of $\{1,\dots,n\}$ to itself, listed in uniformly random order* (Lean, [`bins_are_trees`](../lean/StepCounts/TreeLaw.lean)). *They are $k_1,\dots,k_r\ge1$ with sum $n$ with probability* (Lean, [`bins_law`](../lean/StepCounts/TreeLaw.lean))
$$\frac{n!}{n^n}\prod_{i=1}^r\frac{k_i^{k_i-1}}{k_i!}.$$

* *The number of bins* is the number of points on cycles. This plus one has the law of the first shared birthday in a year of $n$ days (Lean, [`bins_count_trees`](../lean/StepCounts/TreeLaw.lean), [`uniform_oracle_birthday`](../lean/StepCounts/Law.lean); short: [`birthdays`](../lean/Survey/FlatPieces.lean)).
* *The contents of one bin.* The first bin holds $k$ observations with a probability that tends to $p_k$ (Lean, [`first_bin_borel`](../lean/StepCounts/TreeLaw.lean)).
* *Other densities.* The picture is exact inside a flat piece, given its number of observations, if both ends of the piece must be edges (Paper, not refereed, [proof](../notes/step-counts.md#bins-are-trees)). Elsewhere it explains Theorem 2 but does not prove it.

**One formula for the number and the contents.** For heavy tails $N$ stays bounded far out, and the Borel law cannot hold there. One integral covers all cases. Let $d(x)$ be the distance from $x$ to the nearest pole of $f$ or to $0$.

**Theorem 3** (Lean, [`tame_total_ae`](../lean/TameBins/SureAll.lean)). *There are universal functions $\rho_0,\rho_1,\dots$ with this property. Let $f$ be definable in an o-minimal structure that contains the exponential function, and not piecewise constant. Let $m_k$ be the number of bins with $k\ge1$ observations and $m_0=m$ the number of all occupied bins. Put*
$$\bar m_k=n\int f\,\rho_k(n\,d\,f)\,\Bigl(\frac{d\,|f'|}f\Bigr)^{1/3}dx,\qquad k=0,1,2,\dots$$
*Then almost surely, for all best partitions at once, $m/\bar m_0\to1$ and $\sum_{k\ge1}|m_k-\bar m_k|/\bar m_0\to0$.*

* *Many observations.* Where $ndf$ is large, $\rho_0(t)\approx\kappa t^{-1/3}$ and $\rho_k\approx p_k\rho_0$ (Lean, [`profile_high`](../lean/TameBins/CriticalMain.lean)). This gives Theorems 1 and 2 back ([proof](../notes/contents-proof.md)).
* *If $\int(f|f'|)^{1/3}<\infty$*, the count is $\kappa n^{2/3}\int(f|f'|)^{1/3}$ and the shares are Borel (Lean, [`finite_ae`](../lean/TameBins/SureFinite.lean)). This holds for the normal, Cauchy, exponential, Gamma and nonuniform Beta densities (Lean, in probability, [`named_countLaw`](../lean/TameBins/NamedMain.lean)).
* *For heavier tails or poles* the shares converge to another law. It depends only on one index $p\in[1,\frac32]$, continuously, and it is the Borel law again at $p=\frac32$ (Lean, [`tame_contents_ae`](../lean/TameBins/SureAll.lean)). The density $(p-1)/(x\log^px)$ on $[e,\infty)$ has index $p$ (Lean, [`ex_index`](../lean/TameBins/ProfileExample.lean)), and so has every density with a tail of this type (Paper, AI-refereed, repairs not reread, [definition and examples](../notes/contents-tame.md)).

### 3. How random the number is

The number of bins in a natural length varies about as much as it is large, so its variance is of order $N$. Different natural lengths are almost independent. The variances add up to the sum of all $N$, which is **the number of observations where $f$ is not flat**. This is why $f$ drops out.

**Theorem 4** (Lean, [`normalLimit_tame`](../lean/TameBins/NormalAudit.lean)). *There is a universal $v>0$ such that for every tame $f$ with flat pieces of probabilities $p_1,\dots,p_K$, in law and with the first two moments,*
$$\frac{m^--\mathbb E\,m^-}{\sqrt n}\to\sqrt{vq}\,Z,\qquad
\frac{m^+-\mathbb E\,m^+}{\sqrt n}\to\sqrt{vq}\,Z+\sum_{k=1}^K\sqrt{p_k}\,\Bigl(R_k-\sqrt{\tfrac\pi2}\Bigr).$$
*Here $q=P\{f'(X)\ne0\}=1-\sum p_k$, $Z$ is standard normal, the $R_k$ have the density $xe^{-x^2/2}$ on $x>0$, and all are independent.*

* *Without flat pieces* both limits are $N(0,v)$. This includes the normal, Cauchy, exponential, Gamma and nonuniform Beta densities (Lean, [`named_normalLimit`](../lean/TameBins/NormalPlainNamed.lean); short: [`normal_limit`](../lean/Survey/CountLimit.lean)). The value is $v=0.375\pm0.015$ (Simulation, [local model](../notes/local-model.md)).
* *For the uniform density* $m^-=1$ and $\mathbb E\,m^+\sim\sqrt{\pi n/2}$ (Lean, [`uniform_oracle_mean_tendsto`](../lean/StepCounts/Asymptotics.lean); short: [`flat_numbers`](../lean/Survey/FlatPieces.lean)).
* *Beyond tame densities.* $\liminf\operatorname{Var}m^\pm/n\ge v\,P\{f'(X)\ne0\}$ for every density on the line that has a continuous derivative near almost every point with $f'\ne0$ (Lean, [`variance_lower`](../lean/VarLower/Final.lean)), and for every $f\in H^1[0,1]$ (Paper, AI-refereed, [proof](../notes/variance-h1.md)). An example that is not tame is the density on $[0,1]$ with $f'(x)=c\sin(1/x)$ (Lean, [`wavy_variance`](../lean/VarLower/Example.lean)).
* *There is no matching upper bound in general.* Some $C^\infty$ density, as close to $1$ as one likes and constant on no interval, has two limit points of $\operatorname{Var}m^\pm/n$, and so no limit (Lean, [`noVarianceLimit`](../lean/TwoNormal/NoLimit.lean); short: [`no_variance_limit`](../lean/Survey/CountLimit.lean)).

### 4. Is the best partition unique?

Two best partitions can be cut differently and still give the same function, where neighbouring bins have the same height. Or they can give different functions.

**Theorem 5** (Lean, [`gapLaw_tame`](../lean/TameBins/GapAll.lean)). *Let $f$ be tame, in a structure where every definable function is analytic off finitely many points. Then*
$$\frac{m^+-m^-}{\sqrt n}\to\sum_{k=1}^K\sqrt{p_k}\,R_k$$
*in law, jointly with the limit of $m^-$ in Theorem 4 and independent of it. Without flat pieces the limit is zero, also in mean square.*

For the densities named after Theorem 4 the gap divided by $\sqrt n$ tends to zero (Lean, [`named_gap`](../lean/TameBins/GapPlain.lean)). So to this order the ambiguity comes from the flat pieces alone. For smoother densities there is none at all (Lean). In the first row an observation at an edge may count for the bin on either side, and then a best partition exists.

| Density | What is unique | Lean |
|:--|:--|:--|
| Positive and $C^2$ on $[0,1]$, may have flat pieces | The function, with probability at least $1-Ce^{-cn^{1/6}}$ | [`one_histogram`](../lean/OneFunction/Main.lean); short: [`one_best`](../lean/Survey/OneBest.lean) |
| The same, and finitely many turning points, no flat piece | The list of edges, with the same probability | [`one_list`](../lean/UniqueKnots/CutMain.lean) |
| Tame, no flat piece, continuous on its interval including finite ends, and positive inside | The number of bins, with probability tending to one | [`oneNumber`](../lean/OneCount/Main.lean) |
| Normal, Cauchy, exponential, Gamma with shape at least $1$, Beta with both parameters at least $1$ and not both $1$ | The same | [`named_sameNumber`](../lean/OneCount/Named.lean) |
| $2x$ on $[0,1]$ | The function and the number, almost surely for every $n$ | [`ramp_unique`](../lean/LinearZero/RampMain.lean) |

* *Not for every $n$.* For each $n\ge2$ some positive, strictly decreasing, analytic density has $m^-=1$ and $m^+\ge2$ with positive probability (Lean, [`ties_exist`](../lean/TieBins/TieMain.lean)).
* *Not for every smooth density.* Some $C^\infty$ density that is constant on no interval has $m^+-m^-\ge j\sqrt{n_j}$ with probability tending to one along a sequence $n_j$ (Lean, [`smoothLargeGap`](../lean/CantorBins/SmoothMain.lean)).

### 5. Edges on a grid

Now the edges must be multiples of $1/M$, and the bins partition $[0,1]$. $m_M^-$ and $m_M^+$ are the least and the greatest number of occupied bins of a best partition. By the table, a grid starts to limit the bins when $r^{1/5}<N^{1/2}$, that is when $M$ is below order $n^2$. It is so coarse that nearly every place is used when $r<1$, that is when $M$ is below order $n^{1/3}$.

**Theorem 6.** *Let $f\in H^1[0,1]$ be a density.*

*(a) Order* (Lean, [`grid_count_full`](../lean/GridH1/FullCount.lean); short: [`grid_order`](../lean/Survey/GridBins.lean)). *If $f$ is positive on $[0,1]$ and not uniform, there are $c,C>0$ such that for all large $n$ and all $M\ge1$ at once $\mathbb E\,m_M^-$ is between $c$ and $C$ times*
$$\min\bigl\{M,\;n^{4/15}M^{1/5},\;n^{2/3}\bigr\}.$$

*(b) Limit on coarse grids* (Lean, [`grid_critical_count`](../lean/GridGeneral/Count.lean)). *If $M/n^{1/3}\to\nu\in(0,\infty)$ and $f>0$ almost everywhere, then in mean*
$$\frac{m_M^\pm}M\to\int_{f'\ne0}\chi\bigl(r(x)^{-3}\bigr)\,dx,\qquad r=\nu/\theta.$$

Here $\chi(r^{-3})$ is the share of places that are used in the local model with $r$ places per natural length. So (b) is the same rule as before: count bins per natural length, and add up. The least loss on such a grid is the [row for allowed edges](oracle-loss.md#one-formula) in the entry on the loss.

* *The next range.* $\chi(u)$ is of order $u^{4/15}$ for small $u$ (Lean, [`psi_order`](../lean/SmallClaims/UsedPlaces.lean)). This gives $n^{4/15}M^{1/5}\int\theta^{4/5}$ up to a factor. That the factor tends to a constant is a **Conjecture**, open in the local model already ([what is left](../notes/micro-bridge.md)).
* *The greatest number* has the same order for $n^{1/3}\le M\le n^{3/4}$ (Lean, [`grid_count_order`](../lean/GridH1/CountOrder.lean)) and for $M\ge Dn^2$ (Lean, [`grid_quadratic_order`](../lean/GridH1/FineUpper.lean)). In between it is at most of order $n^{2/3}$, for all grids at once (Lean, [`grid_sup_upper`](../lean/GridH1/FineUpper.lean)).
* *More on grids* is in the [note](../notes/grid-count-conjecture.md#more-on-the-order): the greatest number in between, zeros of $f$ (some are harmless, by Lean), and what happens near $M=n^2$, where the two counts can differ by a factor.

**The same number from the sample alone.** A fit to a kernel estimate from the same sample can have as many bins as the oracle. For free edges and coarse grids see [Matching the oracle](attainment.md#4-risk-and-bin-counts-answer-different-questions). In the middle range the loss gives no hold on the number. Let $f$ be positive, not uniform and $C^{1}$ with $f'$ Lipschitz, and take a reflected Gaussian kernel with bandwidth of order $n^{-1/5}$ and $M/n^{1/3}\to\infty$.

| Grid | Ratio of the two counts tends to one in probability, for all best partitions at once |
|:--|:--|
| $M\le n^a$, $a<\frac{22}{51}$ | Lean, [`reflected_ratio_one`](../lean/GridCounts/RatioOne.lean) |
| $M\le n^a$, $a<\frac7{11}$ | Lean, conditional, [`reflected_ratio_two`](../lean/GridCounts/PriceRatio.lean). The hypothesis is [`NoJump`](../lean/GridCounts/PricePsi.lean) |

`NoJump` is open. It is a statement about the local model only, and no density enters it: if the price per bin that a grid acts like ([Why](#why)) changes by a small share, the number of bins changes by a small share ([exact form](../notes/grid-count-conjecture.md#no-jump-at-price-zero)).

### 6. Fewer bins at almost no cost

The many short bins gain little. So one needs far fewer if a slightly larger loss is allowed.

**Theorem 7** (Lean, [`needed_small_order`](../lean/Tolerance/Order.lean); short: [`few_suffice`](../lean/Survey/Contents.lean)). *Let $f\in H^1[0,1]$ be a positive density that is not uniform, and $n^{2/3}\tau_n\to0$. The least number of bins with loss within $\tau_n>0$ of the infimum is between constant multiples of*
$$\min\{(n/\tau_n)^{1/5},\;n^{2/3}\}.$$
*The lower bound holds with probability tending to one. For the upper bound the constant depends on the allowed probability of failure.*

The two terms meet at $\tau_n=n^{-7/3}$. Theorem 1 asks for less than this, and for $f=\frac12+x$ a tolerance of that order is already too large for the limit (Paper, AI-refereed, last repairs not reread, [tolerance](../notes/tolerance.md)). With $\varepsilon=\tau_nn^{2/3}$ the first term is the last row of the first table. For a fixed $\varepsilon$, and then $\varepsilon\to0$, the constant is in [Theorem 4 of the entry on the loss](oracle-loss.md#2-how-many-bins-are-needed).

**The number of bins is a derivative.** Let $P(s)$ be the [least cost per natural length](oracle-loss.md#one-formula) in the local model with free edges, when each bin costs $s$ extra. If the price rises a little, the cost rises by the number of bins. So the number of bins per natural length is $P'(s)$.

* This holds for every nearly best partition of a long interval (Lean, [`price_count_deriv`](../lean/SmallClaims/PriceCount.lean)). At the countably many $s$ where $P$ may have a corner, the number is between the two one-sided derivatives (Lean, [`price_count`](../lean/SmallClaims/PriceCount.lean)).
* As $s\to0$, $P(s)-P(0)\sim c\,s^{5/6}$ (Lean, [`exists_priceLaw`](../lean/PriceLimit/Law.lean)) and $P'(s)\sim\frac56c\,s^{-1/6}$ (Lean, [`price_slope`](../lean/PriceLaw/Slope.lean)). This is the third row of the first table. So the number grows without bound as the price falls to zero.
* [Theorem B there](oracle-loss.md#from-a-price-to-a-budget) uses the same derivative to go from a price to a limit on the number of bins, for samples.

## Why

**The model.** Zoom in at a place where $f'\ne0$ until a natural length has size one, and measure loss in units of $f/n$. The empirical distribution function minus the true one becomes Brownian motion $W$, with small steps of size $N^{-1/2}$, and a bin of length $l$ costs
$$\frac{l^3}{12}+\frac{(\Delta W)^2}l.$$
The first term is the bias and the second the noise. Neither $f$ nor $n$ is left, only $N$, the number of observations per natural length, and on a grid also $r$, the number of allowed places.

**Bins are gaps between meetings.** The fitted distribution function touches the empirical one at the edges. At a small scale the fit is almost a straight line, so nearly every return of $W$ to this line can be an edge. It pays to cut a gap of length $x$ there, since this saves bias of order $x^3$ and costs no noise. Returns of Brownian motion to a level come in clusters, and the number of gaps longer than $x$ is of order $x^{-1/2}$ per unit of time. The gaps shorter than $x$ add up to a length of order $x^{1/2}$, and each saves bias. This gives the table:

1. *Shortest gap $x$:* about $x^{-1/2}$ bins.
2. *Sample:* no gap is shorter than the distance between observations, so $x=1/N$.
3. *Price:* a gap must save its price, so $x^3=s$.
4. *Tolerance:* dropping all gaps shorter than $x$ costs $x^3$ for each gap of length about $x$, so $\varepsilon=x^3\cdot x^{-1/2}=x^{5/2}$.
5. *Grid:* an edge that misses the line by $y$ costs noise $y^2/x$. This must be below $x^3$, so $y\le x^2$. In a gap of length $x$ the path has size $x^{1/2}$, so a given place is good enough with probability $x^{3/2}$. There are $rx$ places. One is good if $rx\cdot x^{3/2}\approx1$, which gives $x=r^{-2/5}$.

So a grid with $r$ places acts like a price $r^{-6/5}$, and the sample like a price $N^{-3}$.

**Contents.** Near a level the sample is a random walk that goes up at each observation and down in between. The number of observations between two returns to a level has the Borel law, like the size of a tree. For the uniform density the level is the diagonal, and the bins are the trees of a [random map](#2-what-is-in-the-bins). This needs many observations in a natural length. If there are few, the law depends on their number, and this is $\rho_k$ in Theorem 3.

**Sums over natural lengths.** The least loss and the numbers of bins are sums of local terms. Far apart, the terms are almost independent, since a good common edge separates them. So each is, to first order, its mean per natural length added up: $Cf/n$ for the [loss](oracle-loss.md#1-the-least-loss), $\kappa\sqrt N$ for the occupied bins, $\kappa p_k\sqrt N$ for those with $k$ observations, and $r\,\chi(r^{-3})$ on a grid. The variance of the number of bins is $vN$. A normal limit is proved only for the number of bins with free edges, not for the loss or on grids.

**Flat pieces.** There the natural length is infinite, and one bin is enough. But the fitted line and the empirical distribution function still meet, about $\sqrt{pn}$ times on a piece of probability $p$, and cutting there changes nothing. These free cuts count in $m^+$ and not in $m^-$. To first order their number is that of the trees of a random map of $pn$ points. This is the term $R_k$ in Theorem 4.

## Open

* On which grids does a rule with a pilot have as many bins as the oracle ([what is known](#5-edges-on-a-grid))? If the number of bins has no jump at price zero, the result extends to $a<\frac7{11}$.
* Does the count on grids between $n^{1/3}$ and $n^2$ have a limit after division by $n^{4/15}M^{1/5}$? Do $m_M^-$ and $m_M^+$ agree there to first order?
* Is $\operatorname{Var}m\le Cn$, and is $m$ asymptotically normal, for every $f\in H^1[0,1]$ that is constant on no interval?
* Is the number of bins of a rule computed from the sample asymptotically normal?
* Is the least loss asymptotically normal? By the argument above its variance should be of order $n^{-5/3}$ (Conjecture).
* Is the best partition unique with probability tending to one if $f$ has poles like $|x-z|^{-b}$ inside its support?

## Earlier work

The [literature check](../../literature/irregular-count/README.md) was a limited search. It has page numbers and lists what could not be opened.

* **The same oracle.** Celisse (2014), Lerasle (2012) and Arlot and Lerasle (2016) compare rules with an oracle that minimizes the realized squared error. They study its loss, over smaller families of partitions. We found no earlier result on its number of bins. Kanazawa (1993) has a number of order $n^{1/3}$ that minimizes the *mean* Hellinger distance, under a condition on the spacings.
* **The Borel law and the birthday law** are classical. Their use for bins was not found. That a random map is coded by the returns of a walk is known (Aldous and Pitman [2004](https://arxiv.org/abs/math/0402399), p. 6). For the uniform density our bins end where the empirical distribution function meets the diagonal at a multiple of $1/n$. [Dwass (1961)](https://doi.org/10.2140/pjm.1961.11.127) counts these points. [Dwass (1974)](https://doi.org/10.2307/1426298), Example 1, pp. 360–361, has their exact law, $P(N_n\ge k)=\frac{n!}{(n-k)!\,n^k}$. That is the birthday law, so the law of the number for the uniform density is his. He credits the limit law to Smirnov (1939). We did not find the joint law of the contents there.
* **A price per bin.** Boysen et al. ([2007](https://arxiv.org/abs/math/0609347), [2009](https://arxiv.org/abs/0902.4838)) study least squares with a price per jump. They have consistency and rates, and the right number of jumps in the end if $f$ is a step function. For other $f$ we found no law for that number. Dunlap ([2015](https://arxiv.org/abs/1511.03633)) solves a relative exactly: cut a Brownian path to make $\sum|\Delta W|$ large, at a price per cut. The exponents $-\frac16$ and $\frac56$ here come from a different cost, and were not found.
* **Grids and the normal limit.** Nothing earlier was found.
