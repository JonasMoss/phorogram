# The taut string histogram

*Written by an AI agent. No human has read this. A [literature check](../../literature/taut-string.md) is done. "Not found" there does not mean new.*

## The answer

Draw a tube of radius $\varepsilon$ around the empirical distribution function, and pull a string tight through it. The string consists of straight pieces. They are the bins of a histogram, and nobody had to choose a bin width, a number of bins or a pilot estimate. How good is it?

**The string looks for the fewest peaks, not for the least loss.** That makes it simple and safe, and it has the best possible rate. But it puts its edges in the wrong places for squared error. Write its risk as $n^{-2/3}J$ times a constant, where $J=\int(f|f'|)^{2/3}$ depends on the density $f$ only.

| Histogram | Knows $f$ | Constant | How the number is known |
|:--|:--|--:|:--|
| Best partition for the sample | yes | 0.22 | Simulation, [bounds](oracle-loss.md#1-the-least-loss) |
| [Greedy splitting](greedy.md#2-the-constant) | yes | 0.29 | Simulation |
| **Taut string**, $f$ piecewise monotone | **no** | **$G\approx0.664$** | $0.6635<G<0.6645$ in **Lean** |
| [Best partition fixed before the data](oracle-loss.md#1-the-least-loss) | yes | 0.8255 | Exact |

* **It beats all fixed bins**, equal or not, even if they are chosen with $f$ known.
* **It has about three times the loss of the best partition.** Too few bins are not the reason: with as many bins the best partition costs almost as little as with any number.
* **Its bins cannot be repaired by further cuts** where $f$ is monotone. But its slope, averaged over a growing number of bins, is a pilot good enough to reach the best constant.

![The taut string and its histogram](../notes/taut-string.png)

*A simulated sample with $n=200$ and $\varepsilon=0.06$. Code: [picture.R](../sim/tautstring/picture.R).*

## Setting

Names after *short:* are readable restatements of the theorems in Lean, collected in [one folder](../lean/Survey/README.md). The symbols are in the [common table](../README.md#symbols).

$X_1,\dots,X_n$ are independent with density $f\in H^1[0,1]$, that is, $f$ is absolutely continuous and $\int f'^2<\infty$. $F_n$ is their empirical distribution function. The **string** is a path $S$ of straight pieces with
$$S(0)=0,\quad S(1)=1,\qquad F_n(x)-\varepsilon\le S(x)\le F_n(x-)+\varepsilon\quad(0<x<1)$$
that turns up only at the upper wall and down only at the lower wall. For the radii and samples below it is the shortest path in the tube: every other path there is longer, and $\int\varphi(S')$ is least for every strictly convex $\varphi$ (Lean, [`IsString.shortest`](../lean/TautString/Shortest.lean), [`IsString.convex`](../lean/TautString/Shortest.lean); short: [`shortest_iff`](../lean/Survey/TautString.lean), [`string_convex`](../lean/Survey/TautString.lean)).

There is exactly one string if $\varepsilon\ge\frac1{2n}$ and the observations are distinct and inside $(0,1)$ (Lean, [`string_exists'`](../lean/TautString/Exists.lean), [`string_unique`](../lean/TautString/Penalty.lean); short: [`string_exists`](../lean/Survey/TautString.lean)). Its slope has the fewest modes that are possible in the tube (known, [Davies and Kovac 2004](https://arxiv.org/abs/math/0410071), not in Lean).

* The **taut string histogram** $h$ has the pieces of $S$ as bins $I$ and the usual heights $N_I/(n|I|)$, where $N_I$ is the number of observations in $I$. An observation at an edge belongs to the bin where $S$ is steeper.
* $f$ is **piecewise monotone** if $[0,1]$ is a finite union of intervals on which $f$ is monotone. Zeros and flat pieces are allowed.
* $W$ is a two-sided Brownian motion with $W(0)=0$, and $Z$ is the point where $W(t)-t^2$ is largest. It is unique (Lean, [`argmax_unique`](../lean/TautString/Chernoff.lean)).
* The **constant** of a rule $\hat f$ is the limit of $n^{2/3}\,\mathbb E\int(\hat f-f)^2/J$, if there is one.

**Two other ways to see the string.**

* *Least squares with a price on total variation* (Lean, [`string_minimizes`](../lean/TautString/Penalty.lean); short: [`string_minimizes`](../lean/Survey/TautString.lean)). If all observations are in $(0,1)$, the slope $S'$ minimizes $\frac12\int g^2-\int g\,dF_n+\varepsilon\operatorname{TV}(g)$ over the functions $g$ of bounded variation. At an observation where $g$ jumps, $g$ counts with the larger of its two one-sided limits. Other rules put a [price on each bin](width-and-price.md) instead.
* *A greedy tree that stops by itself* (Lean, [`string_tree`](../lean/StringTree/String.lean), [idea](../notes/raw-trees.md#1-the-string-is-a-tree)). Let $S$ touch the upper wall at $a<c$ and only turn up between them. Start with the bin $[a,c]$. Cut each bin where $F_n(x-)$ is farthest below its chord, at the leftmost such place, until it is nowhere below. This stops, and the cuts are exactly the vertices of $S$ between $a$ and $c$.
  With another choice among ties there may be more cuts, but $S$ is a line on every bin ([`string_tree_ties`](../lean/StringTree/String.lean)). If the tree stops early, its cuts are still points where $S$ touches the wall ([`string_tree_early`](../lean/StringTree/String.lean)). At the lower wall, where $S$ turns down, the tree cuts where $F_n(x)$ is farthest above the chord ([`string_tree_down`](../lean/StringTree/String.lean)). Without a tube the tree from $[0,1]$ gives the greatest convex minorant of $F_n(x-)$, which is the estimator for a density known to increase ([`grenander_tree`](../lean/StringTree/String.lean)).

## 1. The constant

**Theorem 1** (Lean, [`taut_string_risk`](../lean/TautString/Risk.lean), [`any_tube_l1`](../lean/TautString/AnyTube.lean); short: [`string_risk`](../lean/Survey/TautString.lean)). *Let $f\in H^1[0,1]$ be a piecewise monotone density. Let the radius $\hat\varepsilon$ be fixed in advance, or a measurable function of the sample, with $\varepsilon_n^-\le\hat\varepsilon\le\varepsilon_n^+$ almost surely, where both limits are fixed sequences with*
$$n^{2/3}\varepsilon_n\to\infty\qquad\text{and}\qquad\varepsilon_n=O(n^{-1/2}).\tag{1}$$
*Then the taut string histogram has*
$$n^{2/3}\int(h-f)^2\;\to\;G\int_0^1(f|f'|)^{2/3}\quad\text{in mean},\qquad G=4^{2/3}\operatorname{Var}Z,$$
*so its risk has the constant $G$. The slope $S'$ of the string has the same limit.*

*Idea.* Between its peaks and dips the string touches one wall only. There it is the least concave majorant of $F_n$ minus $\varepsilon$, or the greatest convex minorant plus $\varepsilon$, and the shift does not change slopes. So locally it is the Grenander estimator. In the limit the error of that estimator at a point is $(4f|f'|/n)^{1/3}Z$, with mean square $n^{-2/3}(4f|f'|)^{2/3}\operatorname{Var}Z$. Integrate over $x$. The bins at the finitely many peaks and dips are too few to matter ([proof](../notes/taut-string-limit.md)).

* **Nothing has to be tuned.** $\varepsilon_n=cn^{-1/2}$ works for every $c>0$, and one measurable rule serves all $f$ (Lean, [`taut_string_rule`](../lean/TautString/Risk.lean)). The string need not find the right number of modes. The [Lean](../lean/TautRangeCheck.lean) [checks](../lean/TautStringCheck.lean) have $f=\frac12+x$ as an example, also with $\hat\varepsilon=\hat cn^{-1/2}$ for any $\hat c$ from $0.151$ to $1.137$.
* **Conditions in probability** (Lean, [`any_tube`](../lean/TautString/AnyTube.lean)). If $\hat\varepsilon$ satisfies (1) only in probability, the limits hold in probability.
* **The radius.** With $\varepsilon_n=n^{-2/3}$ the constant looks larger than $G$ (Simulation, [table](../notes/taut-string-limit.md#7-simulation)). With $\varepsilon_n=n^{-\gamma}$ and $0<\gamma<\frac12$ the scaled risk tends to infinity for $f(x)=(2-\gamma)(1-x)^{1-\gamma}$, which is monotone and in $H^1[0,1]$ (Lean, [`wide_tube`](../lean/StringEnds/Examples.lean)).
* **$H^1$ is needed.** For $f(x)=(1+\beta)(1-x)^\beta$ with $0<\beta<\frac12$ and $\varepsilon_n=n^{-1/2}$ the scaled risk tends to infinity, although $J<\infty$ (Lean, [`steep_end`](../lean/StringEnds/Examples.lean); short: [`string_fails`](../lean/Survey/TautString.lean); [proof](../notes/taut-string-line.md#6-h1-is-needed-at-the-ends)).

**On the line** (Lean, [`string_line`](../lean/StringLine/Risk.lean)). *Let $f\in H^1(\mathbb R)$ be a density with finitely many monotone pieces, and let $\varepsilon_n$ satisfy (1). Let the string start at the least observation with the value $0$ and end at the greatest with the value $1$. Then $n^{2/3}\,\mathbb E\int(h-f)^2\to GJ$ with $J=\int(f|f'|)^{2/3}<\infty$.*

* There is no condition on the tails. Far out $f(x)^3\le3(1-F(x))\int_x^\infty f'^2$, where $F$ is the distribution function, and this makes the last bin harmless. Every normal density is covered ([`string_normal`](../lean/StringLine/Examples.lean)).
* The slope has the same limit, and the string may start anywhere before the first observation and end anywhere after the last ([`string_line_risk`](../lean/StringLine/Risk.lean)).
* On $[0,\infty)$ the same holds for $f\in H^1[0,\infty)$, also with $f(0)>0$, if the string starts at the point $0$ with the value $0$ ([`string_half`](../lean/StringLine/Half.lean), right end and slope [`string_half_risk`](../lean/StringLine/Half.lean)). For the density $e^{-x}$ the limit is $\frac34G$ ([`string_exponential`](../lean/StringLine/Half.lean)).
* *Paper*, AI-refereed ([note](../notes/taut-string-line.md)): the string on $[0,\infty)$ that starts at the first observation when $f(0)>0$, and strings that start or end on a wall of the tube. For the semicircle density, the borderline $\beta=\frac12$, with $\varepsilon_n=n^{-1/2}$ the limit inferior is above $GJ$.

## 2. The size of the constant

**Theorem 2** (Lean, [`tautG_digits`](../lean/TautRange/Digits.lean); short: [`string_constant`](../lean/Survey/TautString.lean)). $0.6635<G<0.6645$.

**Theorem 3** (Lean, [`tautG_eq`](../lean/TautRange/Main.lean)). $\operatorname{Var}Z=\frac13\,\mathbb E\max_t(W(t)-t^2)$, *so* $G=\frac13\,4^{2/3}\,\mathbb E\max_t(W(t)-t^2)$.

The formula for $G$ in Theorem 1 holds for every pair of independent Brownian motions as the two sides of $W$ (Lean, [`chernoff_constant`](../lean/TautString/Chernoff.lean)). Theorem 3 is [known](#earlier-work).

*Proof of Theorem 3.* Let $w=\mathbb E\,W(Z)$ and $v=\mathbb EZ^2=\operatorname{Var}Z$. For $s>0$ the path $sW(t/s^2)$ is again a Brownian motion, so the largest value of $sW(t/s^2)-t^2$ has mean $w-v$ as well. At $t=s^2Z$ the value is $sW(Z)-s^4Z^2$. Hence $sw-s^4v\le w-v$ for all $s>0$, with equality at $s=1$. The derivative there is zero, so $w=4v$ and $w-v=3v$. $\square$

*Idea for Theorem 2.* The maximum is above a level $x$ if a Brownian motion on one of the two sides reaches a parabola. Sums of exponential martingales, stopped at the parabola, bound that probability by polynomials in $e^{-x/2}$. Linear programming finds good sums, and Lean checks them with whole numbers. This gives $0.79\le\mathbb E\max_t(W(t)-t^2)\le0.7911$ (Lean, [`mean_between`](../lean/TautRange/Digits.lean)).

* *By hand* (Lean, [`tautG_between`](../lean/TautRange/Main.lean)): $0.466\approx\pi^{-2/3}\le G<(3/4)^{2/3}\approx0.8255$. The upper bound is already enough to beat all fixed bins. The [note](../notes/taut-string-limit.md#8-the-size-of-g) has the short proofs of these bounds and the details for Theorem 2.
* *More digits* (Simulation: numerical integration, not certified). $\operatorname{Var}Z\approx0.2635596$, so $G\approx0.6641287$. [Two formulas](../sim/tautstring/chernoff.py) with the Airy function agree to nine digits.

## 3. Compared with other histograms

**Corollary 4** (of Theorems 1 and 2; Lean, [`string_between`](../lean/TautRange/Digits.lean); short: [`string_rule`](../lean/Survey/TautString.lean)). *Let $f\in H^1[0,1]$ be piecewise monotone and not uniform, and let $\varepsilon_n$ satisfy (1). For all large $n$ the risk of the taut string histogram is*

1. *less than $0.81$ times that of every partition fixed before the data, also one chosen with $f$ known,*
2. *more than $2.04$ times that of the best partition for the sample.*

*Proof.* The constant of the best fixed partition is $C_{\rm fix}=(3/4)^{2/3}=\frac32\,6^{-1/3}$ ([`classicalK_eq`](../lean/TautRange/Main.lean)), and $G<0.81\,C_{\rm fix}$. The constant $C$ of the best partition is below $0.32509$ in Lean, and $G>2.04\cdot0.32509$. [Both](oracle-loss.md#1-the-least-loss) belong to the same $J$. $\square$

Risks are of order $n^{-2/3}$, so the ratio of two constants to the power $\frac32$ is a ratio of sample sizes. The best fixed partition needs about 1.39 times as many observations as the string, and the string about 5.2 times as many as the best partition for the sample.

**Theorem 5** (Lean, [`string_not_best`](../lean/TautRange/Few.lean)). *For each $\nu>0$ there is one rule, computed from the sample alone, with at most $\max(1,\nu n^{1/3})$ bins, such that the following holds. For each $f$ as in Corollary 4 and all large $\nu$, the string has more than $2.04$ times the constant of this rule.*

So $G$ is not the best constant for rules with $O(n^{1/3})$ bins. How large $\nu$ must be depends on $f$. The rule is the one [with a budget of bins](attainment.md#6-other-ways-to-attain-the-risk). It matches the best partition with as many bins, whose constant [tends to $C$](oracle-loss.md#2-how-many-bins-are-needed) as $\nu\to\infty$. The histogram with at most so many bins that is [closest to a spline](attainment.md#2-one-pilot-for-many-partition-classes) does the same. That it matches the best partition is Lean (short: [`bins_rule`](../lean/Survey/OneRule.lean)). The comparison with the string is then **Paper** (checked by a second AI agent, [proof](../simplify/few-theorems.md#a-rule-with-few-bins)).

**Enough bins, in bad places** ([note](../notes/string-budget.md)). Count bins and costs per [natural length](oracle-loss.md#natural-lengths). There are $\Theta n^{1/3}$ natural lengths, with $\Theta=\int(f'^2/f)^{1/3}$.

| | Bins | Cost | Status |
|:--|--:|--:|:--|
| Taut string | at least $2G\approx1.328$ | $G\approx0.664$ | Lean, below |
| Best partition with as many bins | 1.328 | 0.231 | Simulation. Less than $0.82\,G$ in Lean, below |
| Best partition that costs as much as the string | 0.387 | 0.664 | Simulation |
| Best partition, any number of bins | | $C\approx0.220$ | Simulation |

* *The number of bins* (Lean, [`string_count`](../lean/StringBins/Count.lean); short: [`string_bins`](../lean/Survey/StringCount.lean); [proof](../notes/string-budget.md#2-the-number-of-bins-of-the-string)). For $f$ and $\varepsilon_n$ as in Theorem 1 and every $\eta>0$, the string has at least $(2G-\eta)\,\Theta n^{1/3}$ bins with probability tending to one. In the [local model](oracle-loss.md#why), a line plus Brownian noise, the mean count has the same bound (Lean, [`local_count`](../lean/StringBins/LocalCount.lean)). That there are no more to first order is a **Conjecture**.
* *The best partition with as many bins as the string* has less than $0.82$ times its loss on the same sample, with probability tending to one, if $f$ is not uniform (Lean, [`string_beaten`](../lean/StringBins/Count.lean)). For such $f$ and a fixed $\nu\ge1.327\,\Theta$ the best partition with at most $\nu n^{1/3}$ bins has a scaled loss below $0.82\,GJ$ with probability at least $1-A/n^2$, where $A$ does not depend on $n$ (Lean, [`best_partition`](../lean/StringBins/FewBins.lean), [example](../lean/StringBinsCheck.lean)).
* *So few bins explain only 2.6 percent of $G-C$* (Simulation). The edges of the string are corners of a hull of the path of $F_n$. The best partition cuts where $F_n$ crosses the fitted curve, which lowers the bias at no cost in noise.
* *Bias and noise* (Lean, [`bias_third`](../lean/StringShare/Third.lean), [proof](../notes/string-budget.md#3-bias-and-noise)). In the local model exactly one third of $G$ is bias and two thirds are noise. That the shares for a sample converge to these is a **Conjecture**.

**More cuts do not help** (Lean, [`string_no_cut`](../lean/StringTree/Refit.lean), [`string_no_cut_down`](../lean/StringTree/Refit.lean), [example](../lean/StringTreeCheck.lean)). *Take a bin on which $f$ is nondecreasing and at both ends of which the string turns up, or the same with nonincreasing and down. On every sample no finite set of extra cuts lowers the loss there, even if the cuts are chosen with $f$ known.* The first and the last bin are not covered.

## 4. The string as a pilot

The string reaches the constant $C$ if its cuts are thrown away and its slope is averaged. The average serves as a [pilot](attainment.md): the final histogram is the best one for it.

* **Slope over $2k+1$ pieces** (Lean, [`adaptive_string`](../lean/StringSlope/One.lean), [note](../notes/string-slope.md)). Take the least squares slope of the sample over $2k+1$ neighbouring pieces, and choose the bins that this slope says are best. If $k/\log n\to\infty$ and $k^2(\log n/n)^{1/2}\to0$, for example $k=\operatorname{round}(n^{1/6})$, one rule of this kind has the constant $C$ for every density in $H^1[0,1]$.
* **Straight lines through averages** (Lean, [`lines_rule`](../lean/StringLines/Risk.lean)). Average the string over every run of $k$ bins, and join neighbouring averages by straight lines where the string turns one way. Elsewhere keep the string. With suitable $k$, for example $\lceil n^{1/10}\rceil$, one rule has the constant $C$ for every piecewise monotone density in $H^1[0,1]$ with two properties. First, $f'\ne0$ almost everywhere. Second, outside a finite set $f'$ exists, is bounded, and is Lipschitz between the points of the set, with one constant. Peaks, corners and zeros at some points are allowed, for example $f=6x(1-x)$. The [note](../notes/string-pilot-samples.md#7-the-rule-in-lean) has the rule in full and the idea.
* **The same for more densities** (Paper, [AI-refereed](../notes/string-pilot-samples.md)). Without the second property the constant is $C$ too, if the lines are kept within $An^{-1/3}$ of the string, for some slowly growing $k$ and $A$ that may depend on $f$. The bound for the mean number of bins in the proof is in Lean where the density is constant ([`face_region`](../lean/StringLines/Mean.lean)).
* **Is it worth it?** (Simulation, [tables](../notes/string-pilot-k.md)). At $n=10^5$, with the tube $\frac12n^{-1/2}$ and $k$ for the averages chosen from the sample, these rules have scaled losses between $0.34$ and $0.42$ for three densities. A kernel pilot with cross-validated width has $0.31$ to $0.37$.

**Is $G$ the best constant in some sense?** Not at a fixed density. There the slope is the same over many bins, so a rule can average and learn it. A line fitted to a window as long as two average pieces of the string is already as good a pilot as the string (Simulation, [note](../notes/string-optimality.md)). Every class of rules that we tried either reaches $C$, has no finite worst case, or has no explicit best constant.

What survives is uniformity. Let $\mathcal N_n(f,B)$ be the positive densities $g\in H^1[0,1]$ within $Bn^{-1/3}$ of $f$ at every point that are nondecreasing on every interval where $f$ is, and nonincreasing on every interval where $f$ is.

**Theorem 6** (Lean, [`local_minimax`](../lean/LocalMinimax/Theorem.lean), [`above_oracle`](../lean/LocalMinimax/Theorem.lean); short: [`local_bound`](../lean/Survey/TautString.lean)). *Let $f$ be a positive $C^1$ density on $[0,1]$. There is $B$ such that for all large $n$ and every estimator $\hat g$, histogram or not, some $g\in\mathcal N_n(f,B)$ has*
$$n^{2/3}\,\mathbb E_g\int(\hat g-g)^2\ge0.34\int_0^1(f|f'|)^{2/3}.$$
*If $f$ is not uniform, the right side is more than $1.04\,C\int_0^1(f|f'|)^{2/3}$.*

So nobody can have the constant $C$ uniformly near $f$, although one rule has it at every fixed $f\in H^1[0,1]$.

*Idea.* Cut the axis into blocks of $1.86$ natural lengths. In each block replace $f$ by one steep ramp, which starts at one of five places and has the full rise of $f$. The sample leaves the place uncertain, so any estimator must err near the ramp ([proof](../notes/string-optimality.md#41-the-lower-bound)).

* An estimator is any measurable function of the sample and the place. How large $n$ must be depends on $f$ only. The [Lean check](../lean/LocalMinimaxCheck.lean) has $f=\frac12+x$, and [`local_minimax_liminf`](../lean/LocalMinimax/Theorem.lean) bounds the limit inferior of the worst case.
* The comparison is with the best partition at $f$. At a density $g$ with steps the best partition can lose more than that (Simulation, [table](../notes/string-optimality.md#43-the-worst-case-of-the-string)).
* **A larger constant** (Paper, proof rechecked by an AI agent). As $B\to\infty$ the constant $0.34$ can be replaced by $M$, the largest Bayes risk per unit of length in the local model. $M$ is $0.73$ or more, and about $0.75$ for histograms (Simulation). So $G$ is not the best possible worst case.
* **The worst case of the string** is about $0.885$, at staircases with steps of about three natural lengths (Simulation). So no estimator improves its worst case by more than about 17 percent.
* **Averaging over long windows is not safe.** A rule that chooses the best bins for a pilot has no bound as $B\to\infty$, if the pilot stays within $o(n^{-1/3})$ of $f$ in mean square at all $g\in\mathcal N_n(f,B)$ (Paper, not refereed, [proof](../notes/string-optimality.md#43-the-worst-case-of-the-string)). Such pilots smooth the steps of $g$ away. Local linear fits on windows of $K_n$ natural lengths are of this kind if $K_n\to\infty$ slowly. For averages over many pieces of the string this is a **Conjecture**.

So the string gives away a factor of three at smooth densities and is safe at rough ones.

## 5. At real sample sizes

**The limit is approached slowly, from above** (Simulation), because the bin at a smooth mode has a share of order $n^{-1/6}$ of the loss.

| Density, tube $n^{-1/2}$ | $n=10^3$ | $10^4$ | $10^5$ |
|:--|--:|--:|--:|
| normal | 0.83 | 0.77 | 0.70 |
| logistic | 0.80 | 0.72 | 0.72 |
| Laplace | 0.87 | 0.83 | 0.81 |
| skewed bimodal | 1.11 | 1.07 | 0.86 |

*Risk times $n^{2/3}/J$, standard errors at most $0.02$ ([data](../sim/tautstring/constant.csv)). The limit is $0.664$. The simulated string joins the observations by lines, which no proof on the line covers.*

**Other rules are better** (Simulation, [table](../notes/taut-string.md#3-simulations)). The table has the mean loss divided by that of the best partition on a grid, the median over ten densities.

| $n$ | 20 | 100 | 1000 | 4096 |
|:--|--:|--:|--:|--:|
| Taut string | 7.1 | 3.4 | 3.5 | 3.1 |
| Best fit to a kernel estimate with cross-validated width | 2.6 | 2.1 | 1.7 | 1.4 |

**The program `pmden`** of Davies and Kovac ties the string at the first and the last observation. It chooses the tube from the sample, by tests of uniformity, and then narrows it locally ([algorithm](../notes/taut-string.md#algorithm)). At $n=10^5$ its constants are 8 to 17 percent larger than those above for the first three densities, and smaller for the last (Simulation, [table](../notes/taut-string.md#3-simulations)).

* *The procedure* has the constant $G$ in probability, with the local narrowing, if $f\in H^1[0,1]$ is piecewise monotone, Lipschitz, bounded away from zero and not constant (Paper, AI-refereed, [note](../notes/taut-string-tube.md)). Without the narrowing its radius is of the kind in Theorem 1.
* *The program* has not, because of a safeguard. If two observations nearly coincide, it spreads the sample over a grid of fixed width. As $n\to\infty$ this happens with probability tending to one, and the scaled loss tends to infinity (Paper, AI-refereed, without the narrowing). It matters from about $n=10^7$.

## Open

* Does the risk of `pmden` converge? On the line nothing is shown for its tube, not even in probability.
* Is the number of bins of the string $2G\,\Theta n^{1/3}$ to first order?
* What is the least worst case of a histogram rule near an increasing $f$? Can one rule reach it and also have the constant $C$ at every fixed $f$? See [Theorem 6](#4-the-string-as-a-pilot) and [the note](../notes/string-optimality.md#5-open).

## Earlier work

* **The estimator** in this form is from [Davies and Kovac (2004)](https://arxiv.org/abs/math/0410071), who study its modes. Strings in statistics are [older](../../literature/taut-string.md#davies-and-kovac-2001-rates-for-the-string), and least squares with a price on total variation is in [Mammen and van de Geer (1997)](https://doi.org/10.1214/aos/1034276635).
* **The idea of Theorem 1** is known in regression. Mammen and van de Geer, Theorem 12, p. 400, show that where $f'\ne0$ the string agrees at a point with the local monotone fit, with probability tending to one, if its tube has $n^{-2/3}\ll\varepsilon\ll n^{-1/3}$ ([more](../../literature/taut-string.md#the-string-is-locally-a-monotone-fit)). They have no integrated risk.
* **Rates.** For regression [Davies and Kovac (2001)](https://doi.org/10.1214/aos/996986501), Theorem 6, p. 22, bound the error between the extremes by $A|f'|^{1/3}(\log n/n)^{1/3}$, uniformly, and the length of the bins by $(\log n)^{1/3}$ natural lengths, up to a constant. They have no limit for squared error. A risk constant for it was not found, also not among the [later papers](../../literature/taut-string.md#later-papers-that-cite-these) that cite them.
* **The limit for a monotone density** is known for the Grenander estimator, in probability, with the constant $4^{2/3}\operatorname{Var}Z$. [Kulikov and Lopuhaä (2005)](https://arxiv.org/abs/math/0602244), Theorem 1.1 with $k=2$, have it if $f$ is twice continuously differentiable on $[0,1]$ and $f$ and $|f'|$ are bounded away from zero. [Durot (2007)](https://arxiv.org/abs/0708.2219), Theorems 2 and 6 with $p=2$, needs less smoothness and adds a central limit theorem. The mean of this loss is infinite for the Grenander estimator if $f(0)>0$, so for the risk the tube matters ([note](../notes/taut-string-limit.md), Remark 3). With a weight $x$ in the loss the mean is at most $2n^{-1/2}$ for every nonincreasing density on $[0,1]$ ([Shashiashvili 2020](../../literature/taut-string.md#the-weighted-bound-of-shashiashvili), Theorem 1.2). For $L^1$ loss the limit is [older](../../literature/taut-string.md#the-older-results-in-l1): Groeneboom (1985), with a full proof by Groeneboom, Hooghiemstra and Lopuhaä (1999).
* **In regression** the limit of the risk is known for the increasing least squares fit with normal errors, if the regression function has a positive continuous derivative ([Meyer and Woodroofe 2000](https://doi.org/10.1214/aos/1015956708), Theorem 2). Its number of bins is $2G$ per unit, so the risk is half the number of bins times the noise variance (their Corollary 4, with [Groeneboom (2011)](https://arxiv.org/abs/1011.0028) for the exact values).
* **The worst case.** Birgé ([1987](https://doi.org/10.1214/aos/1176350488), [1989](https://doi.org/10.1214/aos/1176347380)) has [bounds](../../literature/taut-string.md#birgés-worst-case) for all decreasing or unimodal densities, for $L^1$ loss. A sharp constant for squared error was not found.
* **One unknown mode.** [Birgé (1997)](https://doi.org/10.1214/aos/1069362733) joins a convex and a concave envelope of $F_n$ where they fit best. That is [nearly the string](../../literature/taut-string.md#one-unknown-mode-birgés-estimator-and-the-string) in the narrowest tube that leaves one mode. In $L^1$ it has the same constant as if the mode were known.
* **Flat stretches.** There the string is that of a Brownian path without drift, which [Lifshits and Setterqvist (2015)](https://arxiv.org/abs/1405.1651) study. It costs of order $(n\varepsilon)^{-2}$, which is why (1) has $n^{2/3}\varepsilon_n\to\infty$ ([more](../../literature/taut-string.md#the-string-of-a-brownian-path)).
* **The law of $Z$** is called Chernoff's distribution. Groeneboom found its density in 1985 and 1989, and by his account Daniels and Skyrme did so independently. Its variance is printed as $0.26355964$ in [Groeneboom (2011)](https://arxiv.org/abs/1011.0028), (2.10), and comes from [Groeneboom and Wellner (2001)](https://doi.org/10.1198/10618600152627997), Table 4, p. 399. Both are numerical, without certified bounds.
* **Theorem 3** is Lemma 2.4 of [Groeneboom (2011)](https://arxiv.org/abs/1011.0028) and (1.7) of [Janson](https://arxiv.org/abs/1209.3867), both from Airy integrals. Janson asks for a direct proof, and [Pimentel](https://arxiv.org/abs/1207.4469), Theorem 3, gives one with the same idea as above.
* **Theorem 2.** We found no earlier proof with certified rounding, in a limited search on the web. Whether the bounds by hand are known was not checked.
* **The best fixed partition** and $\frac32\,6^{-1/3}$ are [Kogure's](../../literature/README.md#closest-results).
