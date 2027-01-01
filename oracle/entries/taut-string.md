# The taut string histogram

*Written by an AI agent. No human has read this. A [literature check](../../literature/taut-string.md) is done. "Not found" there does not mean new.*

## The answer

Draw a tube of radius $\varepsilon$ around the empirical distribution function, and pull a string tight through it. The string is piecewise
linear. Its pieces are the bins of a histogram, and nobody had to choose a bin width, a number of bins or a pilot estimate. How good is it?

* **It has the right rate and an exact constant.** For every piecewise monotone density $f\in H^1[0,1]$ the risk is
  $G\,n^{-2/3}\int(f|f'|)^{2/3}(1+o(1))$, with $G=4^{2/3}\operatorname{Var}\arg\max_t(W(t)-t^2)$. This is proved in Lean.
* **The value is $G\approx0.664$.** Lean has $0.6635<G<0.6645$.
* **It beats all fixed bins.** The best bins fixed before the data, chosen with $f$ known, have the constant $C_{\rm fix}\approx0.8255$. So the string, which knows nothing about $f$, has less than $0.81$ times the risk of
  every partition that does not look at the sample, for every nonuniform $f$ in the class and all large $n$ (Lean).
* **It is not the best histogram.** The best partition for the sample has $C\approx0.22$ in place of $G$. The string has about three times that loss, and in Lean more than 2.04 times.
* **Its bins cannot be repaired by cutting them further**, where $f$ is monotone. But its slope, averaged over a growing number of bins, is a pilot good enough to reach $C$.

![The taut string and its histogram](../notes/taut-string.png)

*A simulated sample with $n=200$ and $\varepsilon=0.06$. Code: [picture.R](../sim/tautstring/picture.R).*

## Setting

Names after *short:* are readable restatements of the theorems in Lean, collected in [one folder](../lean/Survey/README.md).

$X_1,\dots,X_n$ are independent with density $f\in H^1[0,1]$, that is $f$ is absolutely continuous and $\int f'^2<\infty$. $F_n$ is their empirical distribution function. The **string** $S$ is the shortest path with
$$S(0)=0,\quad S(1)=1,\qquad F_n(x)-\varepsilon\le S(x)\le F_n(x-)+\varepsilon\quad(0<x<1).$$
It is piecewise linear with vertices at observations. It turns up only at the upper wall and down only at the lower wall. The Lean files take this as the definition. The two definitions agree: a path in the tube is a shortest one if and only if it turns in this way, for the samples and radii below, and $\int\varphi(S')$ is least for every strictly convex $\varphi$ (**Lean**, [`IsString.shortest`](../lean/TautString/Shortest.lean), [`IsString.convex`](../lean/TautString/Shortest.lean); short: [`shortest_iff`](../lean/Survey/TautString.lean), [`string_convex`](../lean/Survey/TautString.lean)). For $\varepsilon\ge\frac1{2n}$ and a sample without ties inside $(0,1)$ there is exactly one such path (**Lean**, [`string_exists'`](../lean/TautString/Exists.lean), [`string_unique`](../lean/TautString/Penalty.lean); short: [`string_exists`](../lean/Survey/TautString.lean)).

* The **taut string histogram** has the pieces of $S$ as bins and the usual heights $N_I/(n|I|)$, where $N_I$ is the number of observations in $I$. An observation at an edge belongs to the bin where $S$ is steeper.
* $f$ is **piecewise monotone** if $[0,1]$ is a finite union of intervals on which $f$ is monotone. Zeros and flat pieces are allowed.
* The **constant** of a rule is the limit of $n^{2/3}\,\mathbb E\int(\hat f-f)^2$ divided by $J=\int_0^1(f|f'|)^{2/3}$, if there is one. The symbols are in the [common table](../README.md#symbols).
* $W$ is a two-sided Brownian motion with $W(0)=0$, and $Z$ is the point where $W(t)-t^2$ is largest. It is unique (**Lean**, [`argmax_unique`](../lean/TautString/Chernoff.lean)).

**It is a penalized fit** (**Lean**, [`string_minimizes`](../lean/TautString/Penalty.lean); short: [`string_minimizes`](../lean/Survey/TautString.lean)). The slope $s=S'$ minimizes $\frac12\int g^2-\int g\,dF_n+\varepsilon\operatorname{TV}(g)$ if all observations are in $(0,1)$. At an observation where $g$ jumps, $g$ counts with the larger of its two one-sided limits. The first two terms are the least squares criterion for a density. So the string is least
squares with a price $\varepsilon$ on total variation, where other rules put a [price on each bin](width-and-price.md).

**It is a tree** (**Lean**, [`string_tree`](../lean/StringTree/String.lean), [idea](../notes/raw-trees.md#1-the-string-is-a-tree)). Let $a<c$ be two points where $S$ touches the upper wall, and let $S$ only turn up between them. Start with the one bin $[a,c]$. Cut each bin where $F_n(x-)$ is farthest below its chord, at the leftmost such place, until it is nowhere below.
This stops, and the cuts are exactly the vertices of $S$ between $a$ and $c$. It is a greedy tree that needs no stopping rule.

* With another choice among ties there may be more cuts, but $S$ is a line on every bin ([`string_tree_ties`](../lean/StringTree/String.lean)). If the tree stops early, its cuts are still points where $S$ touches the wall ([`string_tree_early`](../lean/StringTree/String.lean)).
* Where $S$ touches the lower wall and turns down, the tree cuts where $F_n(x)$ is farthest above the chord ([`string_tree_down`](../lean/StringTree/String.lean)).
* Without a tube, for a density known to increase, the tree starts from $[0,1]$ and gives the greatest convex minorant of $F_n(x-)$ ([`grenander_tree`](../lean/StringTree/String.lean)).
* These are statements about every sample. That $S$ turns one way where $f$ is monotone is not part of them. It holds for large $n$ away from peaks and dips, see the idea of [Theorem 1](#1-the-constant).

## 1. The constant

**Theorem 1** (**Lean**, [`taut_string_risk`](../lean/TautString/Risk.lean); short: [`string_risk`](../lean/Survey/TautString.lean)). *Let $f\in H^1[0,1]$ be a piecewise monotone density. Suppose $n^{2/3}\varepsilon_n\to\infty$ and $\varepsilon_n=O(n^{-1/2})$. Then the taut string histogram $h$ has*
$$n^{2/3}\,\mathbb E\int(h-f)^2\;\to\;G\int_0^1(f|f'|)^{2/3},\qquad G=4^{2/3}\operatorname{Var}Z,$$
*and the slope $s$ of the string has the same limit.*

* **Nothing has to be tuned.** $\varepsilon_n=cn^{-1/2}$ works for every $c>0$. One measurable rule serves all $f$ (**Lean**, [`taut_string_rule`](../lean/TautString/Risk.lean)). The string need not find the right number of modes.
* **The formula for $G$** is [`chernoff_constant`](../lean/TautString/Chernoff.lean) (**Lean**), for every pair of independent Brownian motions as the two sides of $W$.
* $f(x)=\frac12+x$ is an example, see [the Lean check](../lean/TautRangeCheck.lean).

**Why.** Between its peaks and dips the string touches one wall only. There it is the least concave majorant of $F_n$ minus $\varepsilon$, or the greatest convex minorant plus $\varepsilon$, and the shift does not change slopes. So locally it is the Grenander estimator, whose
error at a point is $(4f|f'|/n)^{1/3}Z$ in the limit. Its square has mean $n^{-2/3}(4f|f'|)^{2/3}\operatorname{Var}Z$, and integrating over $x$ gives the theorem. The bins at the finitely many peaks and dips are too few to matter. The [written proof](../notes/taut-string-limit.md) has the details.

**The conditions on $\varepsilon_n$.** For $\varepsilon_n=n^{-2/3}$ the constant looks larger than $G$ (**Simulation**, [table](../notes/taut-string-limit.md#7-simulation)). A wider tube $n^{-\gamma}$ with $0<\gamma<\frac12$ is too wide. For $f(x)=(2-\gamma)(1-x)^{1-\gamma}$, which is monotone and in $H^1[0,1]$, the scaled risk tends to infinity (**Lean**, [`wide_tube`](../lean/StringEnds/Examples.lean), [proof](../notes/taut-string-line.md#6-h1-is-needed-at-the-ends)).

**$H^1$ is needed at the ends.** The limit $J$ may be finite and the theorem false. For $f(x)=(1+\beta)(1-x)^\beta$ with $0<\beta<\frac12$ and $\varepsilon_n=n^{-1/2}$ the scaled risk tends to infinity, although $J<\infty$ (**Lean**, [`steep_end`](../lean/StringEnds/Examples.lean); short: [`string_fails`](../lean/Survey/TautString.lean)).

**Theorem 1 on the line** (**Lean**, [`string_line`](../lean/StringLine/Risk.lean)). *Let $f$ be a density in $H^1(\mathbb R)$ with finitely many monotone pieces, and let $\varepsilon_n$ be as in Theorem 1. Let the string start at the least observation with the value $0$ and end at the greatest with the value $1$. Then*
$$n^{2/3}\,\mathbb E\int(h-f)^2\to GJ,\qquad J=\int(f|f'|)^{2/3}<\infty .$$

* **The normal density** is covered, with any mean and any positive variance (**Lean**, [`string_normal`](../lean/StringLine/Examples.lean)).
* **On $[0,\infty)$ the same holds** for $f\in H^1[0,\infty)$, if the string starts at the point $0$ with the value $0$ (**Lean**, [`string_half`](../lean/StringLine/Half.lean)). Here $f(0)$ may be positive. For the exponential density $e^{-x}$ the limit is $\frac34G$ (**Lean**, [`string_exponential`](../lean/StringLine/Half.lean)).
* **The slope has the same limit**, and the string may start anywhere before the first observation and end anywhere after the last (**Lean**, [`string_line_risk`](../lean/StringLine/Risk.lean)). On the half line this holds for the right end ([`string_half_risk`](../lean/StringLine/Half.lean)).
* **There is no condition on the tails.** Far out $f(x)^3\le3(1-F(x))\int_x^\infty f'^2$, which makes the last bin harmless.
* **On paper only** (**Paper**, AI-refereed, [note](../notes/taut-string-line.md)): the string on $[0,\infty)$ that starts at the first observation, when $f(0)>0$, and strings that start or end on the wall of the tube. For the semicircle density, the borderline $\beta=\frac12$, and $\varepsilon_n=n^{-1/2}$ the limit inferior is above $GJ$.

## 2. The size of the constant

**Theorem 2** (**Lean**, [`tautG_digits`](../lean/TautRange/Digits.lean); short: [`string_constant`](../lean/Survey/TautString.lean)).
$$0.6635\;<\;G\;<\;0.6645 .$$

**Theorem 3** (**Lean**, [`tautG_eq`](../lean/TautRange/Main.lean)). $\operatorname{Var}Z=\frac13\,\mathbb E\max_t(W(t)-t^2)$, *so $G=\frac13\,4^{2/3}\,\mathbb E\max_t(W(t)-t^2)$.*

Theorem 3 is known, see [earlier work](#earlier-work). It turns a variance into the mean of a maximum, and Theorem 2 comes from bounds for that mean, $0.79\le\mathbb E\max_t(W(t)-t^2)\le0.7911$ (**Lean**, [`mean_between`](../lean/TautRange/Digits.lean)).

*Proof of Theorem 3.* Let $x=\mathbb E\,W(Z)$ and $v=\mathbb E Z^2=\operatorname{Var}Z$. For $s>0$ the path $sW(t/s^2)$ is again a Brownian motion, so its largest value above $t^2$ has mean $x-v$ as well. At $t=s^2Z$ that value is at least $sW(Z)-s^4Z^2$. Hence
$sx-s^4v\le x-v$ for all $s>0$, with equality at $s=1$. The derivative there is zero, so $x=4v$, and $\mathbb E\max=x-v=3v$. $\square$

*Proof of Theorem 2.* Let $\psi(x)$ be the chance that a Brownian motion $B$ reaches $x+s^2$ for some $s\ge0$. The two halves of $W$ are independent, so $\mathbb E\max_t(W(t)-t^2)=\int_0^\infty(2\psi-\psi^2)$. For any numbers $c_1,\dots,c_N$
$$P(t,z)=\sum_{j\le N}c_j\,e^{-jz/2-j^2t/8},\qquad z=x-B(t),$$
is a martingale. Stop it when $B$ reaches the parabola, which is where $z=-t^2$, or at a fixed time $T$.

* If $P\le1$ on the parabola up to $T$ and $P\le0$ above it at time $T$, then $P(0,x)$ is at most the chance to reach the parabola before $T$, so $P(0,x)\le\psi(x)$ (**Lean**, [`hit_ge`](../lean/TautRange/Stop.lean)).
* If $P\ge1$ on the parabola up to $T$ and $P(T,z)\ge e^{-4T(z+T^2)}$ above it, then $\psi(x)\le P(0,x)$ (**Lean**, [`hit_le`](../lean/TautRange/Stop.lean)). The last function bounds the chance to reach the parabola after $T$. This is seen from one more exponential martingale.

With $q=e^{-x/2}$ the bound $P(0,x)=\sum c_jq^j$ is a polynomial, so the integral over a window of $q$ is a rational number. The $c_j$ were found by [linear programming](../sim/tautstring/digits.py): two lower bounds with $N=28$, $T=2$, and four upper bounds with $N=25$, $T=\frac32$. Lean does not trust the search. It tests the
inequalities on the parabola and at time $T$ [with whole numbers](../lean/TautRange/Check.lean), in the kernel and without `native_decide`, and the test is [proved to be right](../lean/TautRange/Sound.lean). $\square$

**Bounds by hand** (**Lean**, [`tautG_between`](../lean/TautRange/Main.lean)). $0.466\approx\pi^{-2/3}\le G<(3/4)^{2/3}\approx0.8255$. These are weaker than Theorem 2 but have short proofs, and the upper one is already enough to beat all fixed bins.

*Proof of the upper bound.* Let $b>0$. By the same identity $4v-2b\,\mathbb E|Z|=\mathbb E(W(Z)-2b|Z|)$. This is at most the mean of the larger of $\sup_{t\ge0}(W(t)-2bt)$ and $\sup_{t\ge0}(W(-t)-2bt)$, which are independent and exceed $a$ with probability $e^{-4ab}$. So
$$4v-2b\,\mathbb E|Z|\le\int_0^\infty\bigl(2e^{-4ab}-e^{-8ab}\bigr)\,da=\frac3{8b}.$$
$|Z|$ is not constant, so $\mathbb E|Z|<\sqrt v$. With $b^3=\frac3{16}$ this gives $(2\sqrt v+b)(\sqrt v-b)<0$, that is $v<b^2=(\frac3{16})^{2/3}$. $\square$

*Proof of the lower bound.* Stop at distance $a$. The maximum is at least $\max(S_1,S_2)-a^2$, where $S_1,S_2$ are the maxima of $W$ over $[0,a]$ and $[-a,0]$. By reflection they are distributed as $\sqrt a|x|$ and $\sqrt a|y|$ with $x,y$ independent standard normal. As $\max(|x|,|y|)=\frac12(|x+y|+|x-y|)$, the mean is $2/\sqrt\pi$.
So $3v\ge2\sqrt{a/\pi}-a^2$, and $a^3=\frac1{4\pi}$ gives $v\ge a^2$. $\square$

**More digits** (**Simulation**: numerical integration, not certified). $\operatorname{Var}Z\approx0.2635596$, so $G\approx0.6641287$. [Two formulas](../sim/tautstring/chernoff.py) with the Airy function, Janson's integral and Groeneboom's density, agree to nine digits. The variance is also in print, see [earlier work](#earlier-work).

## 3. Compared with other histograms

**Corollary 4** (of Theorems 1 and 2; **Lean**, [`string_between`](../lean/TautRange/Digits.lean); short: [`string_rule`](../lean/Survey/TautString.lean)). *Let $f$ and $\varepsilon_n$ be as in Theorem 1 and let $f$ not be uniform. For all large $n$ the taut string histogram has*

1. *less than $0.81$ times the risk of every partition fixed before the data, also one chosen with $f$ known,*
2. *more than $2.04$ times the risk of the best partition for the sample.*

*Proof.* The risk has the limit $GJ$ by Theorem 1. Part 1 is $G<0.81\,C_{\rm fix}$, where $C_{\rm fix}=(3/4)^{2/3}=\frac32 6^{-1/3}$ (**Lean**, [`classicalK_eq`](../lean/TautRange/Main.lean)) is the [constant of the best fixed partition](oracle-loss.md#1-the-least-loss). Part 2 is $G>2.04\cdot0.32509$, where $0.32509$ is the [bound for $C$ in Lean](oracle-loss.md#1-the-least-loss). Theorem 2 gives both. $\square$

| Rule | Knows $f$ | Constant | How the number is known |
|:--|:--|--:|:--|
| Best partition for the sample | yes | 0.22 | Simulation, [bounds](oracle-loss.md#1-the-least-loss) |
| Greedy splitting | yes | 0.29 | Simulation, [entry](greedy.md#2-the-constant) |
| **Taut string** | **no** | **0.664** | **Lean**, Theorem 2 |
| Best partition fixed before the data | yes | 0.8255 | Exact |

[Equal bins](oracle-loss.md#1-the-least-loss) of the best width are never better than the best fixed partition. As risks are of order $n^{-2/3}$, a ratio of constants to the power $\frac32$ is a ratio of sample sizes. The best fixed partition needs about 1.39 times as many
observations as the string, and the string about 5.2 times as many as hindsight.

**Theorem 5** (**Lean**, [`string_not_best`](../lean/TautRange/Few.lean)). *For each budget $\nu>0$ there is one rule, computed from the sample alone, with at most $\max(1,\nu n^{1/3})$ bins, such that the following holds. For each $f$ as in Corollary 4 and all large $\nu$, the string has more than $2.04$ times the constant of this rule.*

So $G$ is not the best constant for sample histograms with $O(n^{1/3})$ bins. How large $\nu$ must be depends on $f$. The rule is the one [with a cap on the number of bins](attainment.md#6-other-ways-to-attain-the-risk). It matches the best partition with as many bins, and [that loss](oracle-loss.md#2-how-many-bins-are-needed) tends to the constant $C$ as $\nu\to\infty$. A simpler rule does the same: among the histograms with at most $\max(1,\nu n^{1/3})$ bins and rational edges, take one that is nearest to a [pilot](attainment.md#1-how-accurate-must-the-pilot-be), up to $n^{-3}$ (**Paper**, checked by a second AI agent, [proof](../simplify/few-theorems.md#a-rule-with-few-bins)).

**It has enough bins, but in bad places** ([note](../notes/string-budget.md)). A unit below is one [natural length](oracle-loss.md#natural-lengths), and costs are per unit. There are $\Theta n^{1/3}$ units, with $\Theta=\int(f'^2/f)^{1/3}$.

* The string has at least $(2G-\eta)\,\Theta n^{1/3}$ bins with probability tending to one, for every $\eta>0$ and every $f$ and $\varepsilon_n$ as in Theorem 1 (**Lean**, [`string_count`](../lean/StringBins/Count.lean), [proof](../notes/string-budget.md#2-the-number-of-bins-of-the-string)). That is about $1.328$ per unit. In the local model the mean count has the same bound (**Lean**, [`local_count`](../lean/StringBins/LocalCount.lean)). That the string has no more to first order is a **Conjecture** for this class.
* Let $f$ not be uniform and $\nu\ge1.327\,\Theta$. The best partition with at most $\nu n^{1/3}$ bins has less than $0.82$ times the constant $GJ$ of the string, with probability at least $1-A/n^2$, where $A$ does not depend on $n$ (**Lean**, [`best_partition`](../lean/StringBins/FewBins.lean), with $f=\frac12+x$ as an [example](../lean/StringBinsCheck.lean)). Since $2G>1.327$, this covers as many bins as the string has: the best partition with at most that many bins has less than $0.82$ times the loss of the string histogram on the same sample, with probability tending to one (**Lean**, [`string_beaten`](../lean/StringBins/Count.lean)). By **Simulation** its cost is $0.231$ against $0.664$. Few bins explain only 2.6 percent of $G-C$.
* It takes $0.387$ bins per unit, $3.4$ times fewer than the string has, to match the string (**Simulation**).
* In the local model exactly one third of $G$ is bias and two thirds are noise (**Lean**, [`bias_third`](../lean/StringShare/Third.lean), [proof](../notes/string-budget.md#3-bias-and-noise)). That the shares for a sample converge to these is a **Conjecture**.

The edges are corners of the upper hull of the path. The best partition cuts where the path crosses the fitted curve, which lowers the bias at no cost in noise.

**It cannot be sharp with its own bins.** By [the threshold theorem](oracle-loss.md#2-how-many-bins-are-needed) order $n^{1/3}$ bins always lose a fixed share, though a small one here. Cutting the bins further does not help either. Take a bin on which $f$ is nondecreasing and where the string turns up at both ends.
No finite set of extra cuts lowers the loss there, on any sample, even if the cuts are chosen with $f$ known (**Lean**, [`string_no_cut`](../lean/StringTree/Refit.lean), and [`string_no_cut_down`](../lean/StringTree/Refit.lean) for nonincreasing $f$ and a string that turns down). The first and the last bin of the string are not covered. The [Lean check](../lean/StringTreeCheck.lean) has a sample and $f=\frac12+x$ as an example.

## 4. The string as a pilot

The oracle's constant can be reached from the string alone, by throwing its cuts away and keeping an average of its slope.

* **Slope over $2k+1$ pieces** (**Lean**, [`adaptive_string`](../lean/StringSlope/One.lean), [note](../notes/string-slope.md)). Take the least squares slope of the sample over $2k+1$ neighbouring pieces, and choose the bins that this slope says are best. If $k/\log n\to\infty$ and $k^2(\log n/n)^{1/2}\to0$, for example $k=\operatorname{round}(n^{1/6})$,
  there is one rule of this kind whose risk has the constant $C$ for every density in $H^1[0,1]$.
* **Straight lines through averages** (**Lean** for piecewise smooth densities, [`lines_rule`](../lean/StringLines/Risk.lean)). Average the string over every run of $k$ neighbouring bins and place the average at the midpoint of the run. Join two neighbouring averages by a straight line if the string turns the same way at all knots from two bins before to two bins after them, and if the $k+1$ bins are together at most $d_n$ long. Elsewhere keep the slope of the string. Cut the result to $[0,\sqrt n]$ and fit the best histogram to within $o(n^{-2/3})$. Let the tube have radius $r/\sqrt n$.
  Let $k/(\log n)^3\to\infty$, $k(\log n/n)^{1/3}/d_n\to0$ and $n^{2/3}d_n^3\to0$, for example $k=\lceil n^{1/10}\rceil$ and $d_n=(n+1)^{-9/40}$ ([`tenth_window`](../lean/StringLines/Zeros.lean)). Then one measurable rule of this kind has the constant $C$ for every piecewise monotone density in $H^1[0,1]$ that meets two conditions. Outside a finite set $f'$ exists, is bounded and is Lipschitz between the points of the set, with one constant. And $f'\ne0$ almost everywhere. So peaks, dips and corners are allowed, and the density may be zero at some points. If $f'$ has finitely many zeros, piecewise monotone and $f'\ne0$ almost everywhere follow ([`finite_zeros`](../lean/StringLines/Zeros.lean)). An [example](../lean/StringLinesCheck.lean) is $f=6x(1-x)$.
  The idea: near a point with $f'\ne0$ the string turns one way and its bins have length $O((\log n/n)^{1/3})$, so the lines are used there for large $n$ ([`block_near`](../lean/StringLines/Lines.lean)). All corners of such a stretch lie on one wall of the tube, and the radius cancels in the averages. A run of $k$ bins is unlikely where $f$ is nearly constant, and this makes the error of an average $o(n^{-1/3})$ ([`avg_err`](../lean/StringLines/Lines.lean)). The lines remove the first-order bias. At every other point the pilot is the string or has a small error, so its risk is at most that of the string plus a small term. The risk of the string converges, so Pratt's lemma gives the limit zero for the integrated risk times $n^{2/3}$.
* **The same for more densities** (**Paper**, [AI-refereed](../notes/string-pilot-samples.md)). Let $f$ be piecewise monotone in $H^1$ with $f'\ne0$ almost everywhere, and nothing more on $f'$. Keep the lines within $An^{-1/3}$ of the string. For some slowly growing $k$ and $A$ that may depend on $f$, the constant is $C$ too. The bound for the mean number of bins in the proof is in Lean where the density is constant ([`face_region`](../lean/StringLines/Mean.lean)).
* **Is it worth it?** (**Simulation**, [tables](../notes/string-pilot-k.md)). At $n=10^5$ these rules have scaled losses between $0.34$ and $0.42$ for three densities. A kernel pilot with cross-validated width has $0.31$ to $0.37$. So [ordinary pilots](attainment.md) do at least as well.

**Is $G$ the best constant in some sense?** ([note](../notes/string-optimality.md)) Not at a fixed density. Every class of rules that we tried either reaches $C$, has no finite worst case, or has no explicit best constant. At a fixed $f$ the slope is the same over many bins, so a rule can average and learn it. A line fitted to a window as long as two average pieces of the string is already as good a pilot as the string (**Simulation**).

What survives is uniformity. Let $\mathcal N_n(f,B)$ be the positive densities $g\in H^1[0,1]$ within $Bn^{-1/3}$ of $f$ that are nondecreasing on every interval where $f$ is, and nonincreasing on every interval where $f$ is.

**Theorem 6** (**Lean**, [`local_minimax`](../lean/LocalMinimax/Theorem.lean), [`above_oracle`](../lean/LocalMinimax/Theorem.lean); short: [`local_bound`](../lean/Survey/TautString.lean)). *Let $f$ be a positive $C^1$ density on $[0,1]$. There is $B$ such that for all large $n$ and every estimator $\hat g$, histogram or not, some $g\in\mathcal N_n(f,B)$ has*
$$n^{2/3}\,\mathbb E_g\int(\hat g-g)^2\ge0.34\int_0^1(f|f'|)^{2/3}.$$
*If $f$ is not uniform, the right side is more than $1.04\,C\int_0^1(f|f'|)^{2/3}$.*

So nobody can have the constant $C$ uniformly near $f$, although one rule has it at every fixed $f\in H^1[0,1]$.

* An estimator is any measurable function of the sample and the place. How large $n$ must be depends on $f$ only. The [Lean check](../lean/LocalMinimaxCheck.lean) has $f=\frac12+x$ as an example, and [`local_minimax_liminf`](../lean/LocalMinimax/Theorem.lean) states the bound for the limit inferior of the worst case.
* The comparison is with $C\int(f|f'|)^{2/3}$ at $f$. It is not with the best partition for $g$, whose loss at a density with steps can be larger than that (**Simulation**, [table](../notes/string-optimality.md#43-the-worst-case-of-the-string)).
* **Why.** Cut the axis into blocks of $1.86$ natural lengths. In each block replace $f$ by one steep ramp, which starts at one of five places and has the full rise of $f$. The sample leaves the place uncertain, so any estimator must err near the ramp. The error is bounded from below by completing one square, where only the integrals $\int\sqrt{g_1g_2}$ of pairs of densities enter ([proof](../notes/string-optimality.md#41-the-lower-bound)).
* **A larger constant** (**Paper**, proof rechecked by an AI agent). As $B\to\infty$ the constant $0.34$ can be replaced by $M$, the largest Bayes risk per unit of length in the local model. By **Simulation** $M$ is $0.73$ or more.
* For histograms the simulated bound is about $0.75$. So $G\approx0.664$ is not the best possible worst case.
* The worst case of the string is about $0.885$, at staircases with steps of about three natural lengths (**Simulation**). So no estimator of any kind, histogram or not, improves its worst case by more than about 17 percent.
* **Averaging over long windows is not safe.** A rule that chooses the best bins for a pilot has no bound as $B\to\infty$, if the pilot stays within $o(n^{-1/3})$ of $f$ in mean square at all $g\in\mathcal N_n(f,B)$ (**Paper**, not refereed, [proof](../notes/string-optimality.md#43-the-worst-case-of-the-string)). Such pilots smooth the steps of $g$ away. Local linear fits on windows of $K_n$ natural lengths are of this kind if $K_n\to\infty$ slowly. For averages over many pieces of the string this is a **Conjecture**.

So the string gives away a factor of three at smooth densities and is safe at rough ones.

## 5. At real sample sizes

*All of this is **Simulation**.* The limit is approached from above and slowly, because the bin at a smooth mode has a share of order $n^{-1/6}$ of the loss.

| Density, tube $n^{-1/2}$ | $n=10^3$ | $10^4$ | $10^5$ |
|:--|--:|--:|--:|
| normal | 0.83 | 0.77 | 0.70 |
| logistic | 0.80 | 0.72 | 0.72 |
| Laplace | 0.87 | 0.83 | 0.81 |
| skewed bimodal | 1.11 | 1.07 | 0.86 |

*Risk times $n^{2/3}/J$, standard errors at most $0.02$ ([data](../sim/tautstring/constant.csv)). The limit in Theorem 1 is $0.664$. These densities are on the line, where [the same limit](#1-the-constant) holds. The simulated string joins the observations by lines, which no proof covers.*

Over ten test densities the median ratio of the string's mean loss to that of the oracle on a grid is 7.1 at $n=20$, 3.4 at $n=100$, 3.5 at $n=1000$ and 3.1 at $n=4096$. A kernel estimate with cross-validated width followed by the best fit has 2.6, 2.1, 1.7 and 1.4 ([table](../notes/taut-string.md#3-simulations)).
The string is poor for small $n$ and stable for large $n$.

**The program `pmden`** of Davies and Kovac differs from the string above. It ties the string at the first and the last observation and chooses the tube from the sample, by tests of uniformity and local squeezing. In the simulation above at $n=10^5$ its constants are 8 to 17 percent larger for the first three densities and smaller for the last ([table](../notes/taut-string.md#3-simulations)). The [first note](../notes/taut-string.md#algorithm) has the algorithm.

*For its tube the constant is still $G$* ([note](../notes/taut-string-tube.md)).

* **Any tube chosen from the sample will do** (**Lean**, [`any_tube`](../lean/TautString/AnyTube.lean)). Let $f\in H^1[0,1]$ be a piecewise monotone density, and let the radius $\hat\varepsilon$ be a measurable function of the sample with $n^{2/3}\hat\varepsilon\to\infty$ and $\hat\varepsilon=O(n^{-1/2})$ in probability. Then $n^{2/3}\int(h-f)^2\to G\int(f|f'|)^{2/3}$ in probability, and the same holds for the slope.
* **Within fixed limits the mean converges too** (**Lean**, [`any_tube_l1`](../lean/TautString/AnyTube.lean)). If almost surely $\varepsilon_n^-\le\hat\varepsilon\le\varepsilon_n^+$ and both limits satisfy the conditions of Theorem 1, then $\mathbb E\,\bigl|n^{2/3}\int(h-f)^2-G\int(f|f'|)^{2/3}\bigr|\to0$. For a fixed radius this says that the loss itself, not only its mean, has the constant $G$. The [Lean check](../lean/TautStringCheck.lean) has $f=\frac12+x$ and $\hat\varepsilon=\hat c\,n^{-1/2}$ with any $\hat c$ from $0.151$ to $1.137$, the range of the global tube of `pmden`.
* **The procedure of `pmden`**, with local squeezing, has the same limit in probability if $f$ on $[0,1]$ is also Lipschitz, bounded away from zero and not constant (**Paper**, AI-refereed). Lean does not cover it, since its tube varies with $x$ and its string is tied at the first and the last observation.
* **The program itself does not**, because of a safeguard. If two observations nearly coincide, it spreads the sample over a grid of fixed width. As $n\to\infty$ this happens with probability tending to one, and the scaled loss tends to infinity (**Paper**, AI-refereed, without local squeezing). It matters from about $n=10^7$.

## Open

* The convergence of the risk for `pmden`. On the line nothing is shown for its tube, not even in probability: [the theorem there](#1-the-constant) is for a given radius.
* Is the number of bins of the string $2G\,\Theta n^{1/3}$ to first order? What is the least worst case of a histogram rule near $f$? Can one rule have the constant $C$ at every fixed $f$ and also a bounded worst case?

## Earlier work

* **The estimator** is due to [Davies and Kovac (2004)](https://arxiv.org/abs/math/0410071), who study its modes. A risk constant for it was not found, also not among the [later papers](../../literature/taut-string.md#later-papers-that-cite-these) that cite them.
* **The limit for a monotone density** is known for the Grenander estimator, in probability. [Kulikov and Lopuhaä](https://arxiv.org/abs/math/0602244), Theorem 1.1 with $k=2$, have it if $f$ is twice continuously differentiable on $[0,1]$ and $f$ and $|f'|$ are bounded away from zero.
  [Durot (2007)](https://arxiv.org/abs/0708.2219), Theorems 2 and 6 with $p=2$, needs less smoothness and adds a central limit theorem. $4^{2/3}\operatorname{Var}Z$ is their constant. The mean of this loss is infinite for the Grenander estimator if $f(0)>0$, so for the risk the tube matters ([note](../notes/taut-string-limit.md), Remark 3).
* **In regression** the limit of the risk is known. [Meyer and Woodroofe (2000)](https://doi.org/10.1214/aos/1015956708), Theorem 2, have it for the increasing least squares fit with normal errors, if the regression function has a positive continuous derivative.
* **The number of bins** is known for that fit too: $2G$ per unit, so the risk is half the number of bins times the noise variance (their Corollary 4, with [Groeneboom (2011)](https://arxiv.org/abs/1011.0028) for the exact values).
* **The worst case.** Birgé ([1987](https://doi.org/10.1214/aos/1176350488), [1989](https://doi.org/10.1214/aos/1176347380)) has bounds for all decreasing or unimodal densities, for $L^1$ loss. The [check](../../literature/taut-string.md#birgés-worst-case) has the numbers. A sharp constant for squared error was not found.
* **One unknown mode.** [Birgé (1997)](https://doi.org/10.1214/aos/1069362733) joins a convex and a concave envelope of $F_n$ where they fit best. That is nearly the string in the narrowest tube that leaves one mode. In $L^1$ it has the same constant as if the mode were known. The [check](../../literature/taut-string.md#one-unknown-mode-birgés-estimator-and-the-string) compares the two.
* **Flat stretches.** There the string is that of a Brownian path without drift, which [Lifshits and Setterqvist (2014)](https://arxiv.org/abs/1405.1651) study. It costs of order $(n\varepsilon)^{-2}$, which is why Theorem 1 needs $n^{2/3}\varepsilon_n\to\infty$ ([more](../../literature/taut-string.md#the-string-of-a-brownian-path)).
* **The law of $Z$** is called Chernoff's distribution. Groeneboom found its density in 1985 and 1989, and by his account Daniels and Skyrme did so independently. Its variance is printed as $0.26355964$ in [Groeneboom (2011)](https://arxiv.org/abs/1011.0028), (2.10), where the value is credited to Groeneboom and Wellner, *Computing Chernoff's distribution*, J. Comput. Graph. Statist. 10 (2001), 388–400 (not opened here).
* **Theorem 3** is known. It is Lemma 2.4 of [Groeneboom (2011)](https://arxiv.org/abs/1011.0028), and [Janson](https://arxiv.org/abs/1209.3867) has it as (1.7), both from Airy integrals. Janson asks for a direct proof, and [Pimentel](https://arxiv.org/abs/1207.4469) gives one, Theorem 3, from a quadratic perturbation and Brownian scaling. The proof above has the same idea.
* **Theorem 2.** The value was known numerically, see above. We found no earlier proof with certified rounding, in a limited search on the web. Whether the bounds by hand are known was not checked.
* **The best fixed partition** and $\frac32 6^{-1/3}$ are [Kogure's](../../literature/README.md#closest-results).
