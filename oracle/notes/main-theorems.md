# Main theorems, one page

*Draft by an AI agent. It proposes what the project is about. The theorems 1 to 5 and 8 are proved in Lean on $[0,1]$, and 1 to 3 on $[0,\infty)$ and $\mathbb R$ as well. The statements on tame densities in 1, 6 and 7 are proved in Lean too. The rest of 6 and 7 is in Lean, except where noted. The full list is in [COUNT-LEAN.md](../COUNT-LEAN.md).*

**Setting.** $X_1,\dots,X_n$ are independent with density $f\in H^1[0,1]$. $f$ may have zeros and flat pieces. A histogram has the height $N_I/(n|I|)$ on each bin $I$. Its loss is $L(H)=\int(H-f)^2$. The **oracle** knows $f$, sees the sample and may put the bin edges anywhere. $L_*$ is its loss, an infimum over all partitions. $C\approx0.22$ and $\kappa\approx0.52$ are universal constants (values from simulation).

## 1. The oracle

> **One sample gives the loss, the number and the contents of the bins.** Almost surely
> $$n^{2/3}L_*\to C\int(f|f'|)^{2/3},\qquad \frac m{n^{2/3}}\to\kappa\int(f|f'|)^{1/3},\qquad \frac{\#\{\text{bins with }k\text{ observations}\}}m\to\frac{e^{-k}k^{k-1}}{k!}.$$

$m$ counts the occupied bins of any histogram with loss within $o(n^{-7/3})$ of $L_*$. The third limit is for $f$ that is not uniform. It is the same law for all of them, and 37 percent of the bins hold one observation. (`oracle_loss_ae`, `oracle_count_ae`, `oracle_contents_ae`)

For tame densities nothing else is needed for the count and the contents. *Tame* means definable in an o-minimal expansion of the real field, as in 6. $f$ may live on the line and have poles, jumps, zeros and flat parts.

> **The contents have a limit law for every tame density, and one number decides which.** Let $f$ be tame and not a step density. Put $\ell(X)=\log^+|X|+\sum_z\log^+\frac1{|X-z|}$, where $z$ runs through the poles of $f$, and $p=1+\sup\{q\ge0:\mathbb E\,\ell(X)^q<\infty\}$. Almost surely the contents of the bins converge in total variation to a law $\pi^{(p)}$ that depends on $p$ only, for all best histograms at once.
>
> * If $p\ge\frac32$, it is the Borel law above.
> * If $p=1$, it is $q_1=\frac32e^{-1/2}$, $q_k=e^{-k/2}(k-1)^{k-1}/(2^kk!)$, and 91 percent of the bins hold one observation.
> * In between $\pi^{(p)}$ moves continuously from one to the other.
>
> If $I(f)=\int(f|f'|)^{1/3}<\infty$, then $m\sim\kappa I(f)n^{2/3}$ almost surely.

> **One formula for the number of bins, finite integral or not.** Let $d(x)$ be the distance to $0$ or to the nearest pole, and $\theta=d\,|f'|/f$. There are functions $\rho_1,\rho_2,\dots$ on $(0,\infty)$, the same for all densities, with sum $\rho$, such that for every tame density that is not a step density, almost surely,
> $$m\sim n\int f\,\rho\bigl(n\,d\,f\bigr)\,\theta^{1/3}\,dx,$$
> and the number $m_k$ of bins with $k$ observations is given by the same integral with $\rho_k$, with a total error over all $k$ of $o(m)$. Since $\rho_k(\lambda)\sim\kappa p_k\lambda^{-1/3}$ for large $\lambda$, with the Borel law $p$, this contains $m\sim\kappa I(f)n^{2/3}$. (In Lean, `tame_total_ae`, proof in [one-formula.md](one-formula.md) and [tame-almost-sure.md](tame-almost-sure.md).)

This finiteness holds for $p>\frac32$, so for every tame density with a moment of $\ell(X)$ of order above $\frac12$. If $I(f)=\infty$, the note has the first order of $m$ too. For $p=1$ it is $\frac{\sqrt e}2$ times the expected number of observations so far out that they are isolated. (In Lean: `tame_contents_ae`, `tame_total_ae`, `finite_ae`, with proofs in [contents-tame.md](contents-tame.md) and [tame-almost-sure.md](tame-almost-sure.md). Here tame means definable in an o-minimal structure with $\exp$. For the count and the Borel law with $I(f)<\infty$ any o-minimal structure will do. The condition on the moment is `rate_integrable_of_moment`. The normal, Cauchy, Gamma and Beta densities are in `named_countLaw`. The density $\frac{s-1}{x\log^sx}$ on $x>e$ has $p=s$, `ex_index`. For example $f(x)=1/(x\log x(\log\log x)^2)$ far out has about $\frac{\sqrt e}2n/\log n$ bins, `logLog_sparse`.)

## 2. The data can do the same

> **One rule computed from the sample has the same three limits, for every $f\in H^1[0,1]$.** It fits a histogram to a linear spline that is chosen by cross-validation on the same sample.

More generally, any first estimate with risk $o(n^{-2/3})$ gives the sharp risk. Another rule has the sharp risk in at most $161n$ steps, in a model where table look-ups count as one step. (`data_driven_ae`, `pilot_sharp_risk`, `linear_time_sharp`)

Jumps are the limit of this. If $f$ has a jump, a kernel first estimate with a fixed bandwidth gives order $n^{-1/2}$ at best, while the oracle keeps order $n^{-2/3}$ or better. [pilot-jumps.md](pilot-jumps.md) has the exact constant. That is a written and refereed proof, not in Lean.

> **With jumps the oracle's loss has the same limit, and a rule attains it.** For every density $f$ of bounded variation on $\mathbb R$, $n^{2/3}\,\mathbb EL_*\to C\int(f|f'|)^{2/3}<\infty$, where $f'$ is the derivative almost everywhere, so that jumps cost nothing. One rule computed from the sample has the same limit for all these $f$: fit a histogram to lines on dyadic trees, where parts of the sample choose the tree and the height.

There is no condition on the tails or the support. $[0,\infty)$ and $[0,1]$ are special cases. All in Lean (`lineOracleLimit`, `lineOneRule`, `halfOneRule`, `oneRule`): [bounded-variation.md](bounded-variation.md). The rules without a first estimate fail if $f$ has a jump. In a simulation with two jumps the tree rule is close to the oracle only for $n\ge10^7$.

The search uses $f$ through its slope only, and any consistent estimate $\hat s$ of $f'$ will do, however slow, if long bins are excluded: with bins of length at most $\beta_nn^{-1/3}$, $\beta_n\to\infty$ and $\beta_n^4\,\mathbb E\|\hat s-f'\|^2\to0$, the risk is sharp. The bound can be computed from the sample, in the same way for every $f$ and every $\hat s$. Without a bound on the bins the claim is false. (`slope_sharp_grow`, `data_cap`, `adaptive_sharp`, `cap_needed`)

The converse holds in this sense: a histogram with the oracle's constant is nearly the best one for the slope $f'$, and for no other slope that varies slowly compared with the bins, up to sets where $f'=0$. So a rule that fits to such a slope has the constant only if the slope is consistent on $\{f'\ne0\}$. For $f'\ne0$ almost everywhere and slopes that are tight in $L^2$, the fits with slowly growing bins are sharp *if and only if* the slope is consistent. And for every sharp rule, whatever it computes, the slope in a compact set for which its histogram is best tends to $f'$ on $\{f'\ne0\}$. (`slope_needed`, `needed_risk`, `slope_iff`, `hindsight`, for slopes that are tight in $L^2$. The version for all slowly varying slopes is on paper, refereed by an agent: [slope-necessary.md](slope-necessary.md).)

## 3. Far fewer bins are enough

> **The threshold is $n^{1/3}$.** Let $f$ not be uniform, and let $L_K$ be the least loss with at most $K$ bins. Then $L_{K_n}/L_*\to1$ in probability **if and only if** $K_n/n^{1/3}\to\infty$.

The oracle uses about $n^{2/3}$ bins, but nearly all of them buy next to nothing. To come within $\delta n^{-2/3}$ of $L_*$ takes about $\ell(\delta)n^{1/3}$ bins. If $f>0$ on $[0,1]$, then $\ell(\delta)$ grows like $\delta^{-1/5}$ as $\delta\to0$. (`threshold_iff`, `needed_sure`, `needed_limit`)

## 4. Edges fixed before the data

> **Where to put $\lambda n^{1/3}$ allowed edges.** Place them with density proportional to $f^{1/3}|f'|^{2/3}$, plus a small uniform share. The price of having only these edges is, as $n\to\infty$ and then $\lambda\to\infty$,
> $$n^{-2/3}\,\frac{c}{\sqrt\lambda}\Bigl(\int f^{1/3}|f'|^{2/3}\Bigr)^{3/2},\qquad c>0\text{ universal}.$$
> No other density does better, and every other fixed density is strictly worse.

The comparison is with other densities of edges, through the limit of the risk. For densities of edges that are not bounded below, that limit is a formula and not proved. Estimating the density of the edges from the same sample costs nothing to this order. For arbitrary sets of edges the price has at least the same order, with an unknown constant. (`menu_score_attains`, `menu_score_lower`, `menu_score_unique`, `menu_sample_sharp`, `menu_lower`)

## 5. How far this is uniform in $f$

> **A Hölder continuous slope is enough, a bounded slope is not.** Fix $L$, $\alpha>0$ and $\eta>0$, and take the densities with $\sup f\ge1+\eta$. If $|f'|\le L$ and $|f'(x)-f'(y)|\le L|x-y|^\alpha$, the rule in 2 is within a factor $1+\varepsilon$ of the oracle's risk for all of them at once, for large $n$. If only $|f'|\le L$ is known and $\eta$ is small, every rule loses a fixed percentage on some of them. The same happens in every ball in $H^1[0,1]$, however small and around any density: every rule loses a percentage that depends on the ball only.

So a rule can match the oracle's risk for each $f$, but not uniformly over an open set in $H^1$. (`uniform_holder`, `no_uniform_lipschitz`, `no_uniform_ball`)

## 6. How much the number of bins varies

> **The same normal limit for every tame density.** Let $f$ be definable in a fixed o-minimal expansion of the real field, on an interval, the half-line or the line. Let $p_1,\dots,p_K$ be the probabilities of the intervals on which $f$ is constant. Then
> $$\frac{m^--\mathbb Em^-}{\sqrt n}\Rightarrow\sigma G,\qquad\frac{m^+-\mathbb Em^+}{\sqrt n}\Rightarrow\sigma G+\sum_{k=1}^K\sqrt{p_k}\,\bigl(R_k-\sqrt{\pi/2}\bigr),\qquad\sigma^2=v\,P\{f'(X)\ne0\},$$
> with $G$ standard normal, $R_k$ standard Rayleigh, all independent, and one $v>0$ for all $f$.

There is no condition on tails, poles or zeros. $m^-\le m^+$ are the least and the greatest number of occupied bins of the best histograms. All densities in common use are tame. (In Lean: `normalLimit_tame` for all definable densities, and `normalLimit` for the larger class of densities with finitely many pieces and an order at every special point and at every end. Written proofs: [normal-limit.md](normal-limit.md), [unbounded-densities.md](unbounded-densities.md).) An older theorem for $[0,1]$:

> There is one $v>0$ such that for every analytic $f>0$ on $[0,1]$ that is not uniform,
> $$\frac{\operatorname{Var}m}n\to v,\qquad \frac{m-\mathbb Em}{\sqrt{vn}}\Rightarrow N(0,1).$$

Here $m$ is the least or the greatest number of occupied bins among histograms with loss arbitrarily close to $L_*$. The mean depends on $f$, the variance does not, to first order. (`count_clt_analytic`; `count_clt_peak` has a wider class)

## 7. How ambiguous the number of bins is

Several histograms can have the same least loss.

> **To first order only flat parts make the number ambiguous.** Let $f$ be tame. Let $p_1,\dots,p_K$ be the probabilities of the intervals on which $f$ is constant. Then
> $$\frac{m^+-m^-}{\sqrt n}\Rightarrow\sum_{k=1}^K\sqrt{p_k}\,R_k,\qquad R_k\text{ independent standard Rayleigh}.$$

*Tame* means a little more here: definable in an o-minimal structure whose functions of one variable are analytic off finitely many points, see [below](#what-tame-means-and-what-lean-assumes). (In Lean: `gapLaw_tame`. Another proof on paper: [count-gap.md](count-gap.md).)

Now let $f$ on $[0,1]$ have no flat parts. An edge is a *free cut* if the bins on its two sides are occupied and have equal height. Such an edge can be left out.

> **At most one free cut per turning point.** Let $f$ be continuous on $(0,1)$ with $r$ turning points. Almost surely every best histogram has at most $r$ free cuts, for every $n$.

So a monotone density has none, and a Beta density has at most one unless it is uniform. The reason is a balance: at a free cut $f$ has the same mean over the two bins, for every density $f$. (`at_most_one_free_cut_per_turning_point`, `beta_at_most_one_free_cut`, `balance`)

> **One function.** Let $f$ on $[0,1]$ be positive and $C^2$. With probability at least $1-Ce^{-cn^{1/6}}$ all best histograms are the same step function.

Nothing else is asked: $f$ may be constant on intervals. So for large $n$ all ambiguity in the number of bins comes from cuts between bins of equal height. (`one_histogram`)

> **A strictly monotone density has one best histogram.** Let $f$ on $[0,1]$ be positive, $C^2$ and strictly monotone. Then the best histogram is unique with probability at least $1-Ce^{-cn^{1/6}}$.

> **Ambiguity comes from peaks and valleys.** Let $f$ on $[0,1]$ be positive and $C^2$, with finitely many local extrema of finite order, and strictly monotone between them. Then $\mathbb E(m^+-m^-)\le n^{1/2-\varepsilon}$ for some $\varepsilon>0$ and all large $n$.

The last one covers every positive analytic density that is not uniform. The reason for all three: between two nearby edges that all best histograms share, a monotone piece of $f$ leaves only one choice. (`unique_best`, `small_gap`, `gap_of_analytic`, [gap-smooth.md](gap-smooth.md))

> **Without regularity there is no such bound.** If $f$ may change with $n$, $(m^-,m^+)$ can have exactly the law it has for the uniform density: take $f=1+\kappa\cos(2\pi nx)$, $0<\kappa<\frac12$. And one fixed density $f\le3$, equal to a positive constant on no interval, has $\mathbb E(m^+-m^-)\ge C\sqrt n$ for every $C$ and infinitely many $n$.

> **Without flat parts there is no gap for large $n$.** Let $f$ be tame, continuous on its support $D$, positive inside of $D$, and constant on no interval. $D$ may be an interval, a half-line or the line. Then $\Pr(m^-=m^+)\to1$. For example every normal, Cauchy and exponential density, every gamma density with a shape of at least $1$, and every Beta$(a,b)$ with $a,b\ge1$, not both $1$. (`oneNumber`, `named_sameNumber`, [unique-ends.md](unique-ends.md))

For positive $C^2$ densities on $[0,1]$ with finitely many turning points more is true: the best histogram is unique with probability at least $1-Ce^{-cn^{1/6}}$, also as a list of edges, so even $\mathbb E(m^+-m^-)\to0$ (`one_list`, [unique.md](unique.md)). For $f(x)=2x$ it is almost surely unique at every $n$ (`ramp_unique`).

The last statement in the box holds even for a density in $C^\infty[0,1]$ that is as close to $1$ as we like and constant on no interval (`smoothLargeGap`). So smooth is not enough, and analytic is.

(`wiggle_law_eq_uniform`, `exists_density_large_gap`, [free-cuts.md](free-cuts.md), [notched-density.md](notched-density.md))

## 8. Histograms from trees

> **Every finite menu of cuts costs a fixed percentage, and every new cut lowers it.** A tree histogram starts from $[0,1]$ and cuts recursively at fractions from a finite set $S$. Let the logarithms of the fractions and of their complements generate a dense group. Then the best tree for the sample has $n^{2/3}\,\mathbb EL\to C_S\int(f|f'|)^{2/3}$ with $C_S>C$, the same for all $f$. If $S\subsetneq T$, then $C_T<C_S$.

Cutting at the middle only is the exception: there the scaled risk goes up and down forever for every linear density that is not uniform. One cross-validated spline from the same sample has the risk of the tree oracle for every menu. (`pattern_limit`, `strict_constant`, `linear_no_limit`, `tree_rule`) One page with numbers: [tree-histograms.md](tree-histograms.md).

## The half-line and the line

Theorems 1 to 3 hold on $I=[0,\infty)$ and $I=\mathbb R$ too, with the same $C$ and $\kappa$, also in Lean:

* **Loss.** $n^{2/3}\,\mathbb EL_*\to C\int_I(f|f'|)^{2/3}$ for **every** density in $H^1(I)$. (`line_sharp_risk`, `half_sharp_risk`)
* **A rule computed from the sample** has the same limit for **every** density in $H^1(I)$. It fits the histogram to a kernel estimate with a cross-validated width. (`line_cv_rule`, `half_cv_rule`)
* **Number and contents of the bins.** The other two limits in 1 hold in probability if $f$ is monotone far out and $\mathbb E|X|^\delta<\infty$ for some $\delta>0$. (`line_count_law`, `half_law`)
* **Threshold.** Theorem 3 holds if $f$ is monotone far out. (`line_threshold_iff`, `half_threshold_iff`)

Weaker than on $[0,1]$: convergence in mean or in probability. For tame densities the number and the contents converge almost surely here too, see 1. The count is proved for the oracle only, not for the rule. Details are in [three-intervals.md](three-intervals.md).

## What tame means, and what Lean assumes

A family of subsets of $\mathbb R,\mathbb R^2,\dots$ that contains the graphs of $+$, $\times$ and the order, and is closed under "and", "or", "not" and "there is", is *o-minimal* if each of its sets in $\mathbb R$ is a finite union of points and intervals. $f$ is *definable* if its graph is in the family.

| Statement for tame $f$ | Asked of the o-minimal structure |
|---|---|
| Count and Borel law if $I(f)<\infty$, normal limit | nothing more |
| Law $\pi^{(p)}$ of the contents, one formula for the count | $\exp$ is definable |
| The gap $m^+-m^-$ | definable functions of one variable are analytic off finitely many points |

**Three layers in Lean.**

1. *The limit theorems* are about explicit classes: finitely many pieces on which $f$ is zero, constant, or positive, strictly monotone and convex or concave, and a few limits at the ends and poles (`Shape`, `LogShape`, `GapEnds`). No logic occurs in them.
2. *Definable densities are in these classes* (`tame_shape`, `tame_logShape`, `tame_gapEnds`). This is proved for every first-order structure on $\mathbb R$ in the sense of Mathlib that satisfies the definition `OMinimal`.
3. *That a given structure is o-minimal* is **not** proved in Lean. It is a hypothesis of every `tame_` theorem, and so are the extra conditions in the table.

So Lean alone does not show that layer 2 is about anything. That is classical, and here it is only cited: the real field (Tarski), with $\exp$ (Wilkie), with $\exp$ and restricted analytic functions (van den Dries and Miller), and its Pfaffian closure, which contains antiderivatives ([Speissegger](https://arxiv.org/abs/math/9710220)). For the last two the condition on analytic functions is analytic cell decomposition (van den Dries and Miller, Lion and Speissegger). Not all of these papers were opened, see [this report](../reviews/count-gap-tame-referee.md), section 4.6 and its sources.

**The named densities do not need any of this.** The normal, Cauchy, exponential, Gamma, Beta, uniform and two-step densities and the ones with tails or poles like $1/(x\log^sx)$ are shown to be in the classes directly (`normal_inClass`, `cauchy_inClass`, `gamma_inClass`, `beta_inClass` and others).

*One structure at a time.* Two densities can be tame in different structures while no structure contains both. The constants are the same for all structures, but the theorems do not cover a mixture of two such densities. *Not all o-minimal structures have analytic functions* in the sense of the last row (Rolin, Speissegger and Wilkie). There the gap theorem still holds if $\sqrt{|f'|}$ is integrable at each end and pole.

## Where the theorems stop

What goes wrong if $f$ is not tame. Each density here is constant on no interval, except where $f=0$ in the third row.

| Theorem | Density | What happens | Status |
|---|---|---|---|
| Normal limit, with variance $v\,P\{f'(X)\ne0\}$ | strictly increasing, $C^1$ on $[0,1]$, close to $1$, with $f'=0$ on a **fat Cantor set** of probability $p$ as close to $1$ as we like | $\operatorname{Var}m/n$ tends to $v$ along one sequence of $n$, and to $(1-p)v+p(2-\frac\pi2)$ along another. The theorem would say $(1-p)v$, and neither is | Lean, `slow_slope` and `two_limits`: [cantor-lean.md](cantor-lean.md) |
| Gap $o(\sqrt n)$ without flat parts | $C^\infty$ on $[0,1]$, close to $1$, and $f=1$ on a **fat Cantor set** | $m^+-m^-\ge k\sqrt{n_k}$ with probability tending to one along some $n_k$ | Lean, `smoothLargeGap`: [smooth-gap-lean.md](smooth-gap-lean.md) |
| the same | $f\le3$ on $[0,1]$, $f=1$ outside countably many small notches | $\mathbb E(m^+-m^-)\ge C\sqrt n$ for every $C$ and infinitely many $n$ | Lean, `exists_density_large_gap` |
| Some rate for the count | smooth, symmetric and decreasing on $\mathbb R$, chosen after a given sequence $r_n=o(n)$ | $m^-/r_n\to\infty$ in probability | Lean, `no_sublinear_rate` |

* **In the first row the limit is still normal.** Only the constant is wrong. If $v\ne2-\frac\pi2\approx0.429$, the variance has no limit at all. This is likely, since simulations give $v\approx0.38$, but not proved. There is a $C^1$ density, not monotone, with two normal limits whose variances differ, whatever $v$ is (on paper, partly refereed: [variance-constant.md](variance-constant.md)). Whether some $f\in H^1[0,1]$ that is constant on no interval has a limit that is not normal, is open.
* **Theorems 1 to 3 on $[0,1]$ have no such counterexample.** They hold for every density in $H^1[0,1]$, Cantor sets or not. The mean is of order $n^{2/3}$, and what a Cantor set does to the count is of smaller order.

## What is missing

* **2:** the rule with few steps and the rule with the oracle's count are different. Two rules that do not fit the histogram to a first estimate have the oracle's constant too, for every $f\in H^1[0,1]$: the [penalized rule](penalized-sharp.md) (`penalized_sharp`), and the [residual rule](../INTRINSIC-LEAN.md#the-rule-without-a-budget), which compares each histogram with its own lines (`residual_sharp`).
* **4:** the sharp constant for arbitrary sets of edges, and more than order $n^{1/3}$ of them.
* **6:** general $f\in H^1[0,1]$.
* **7:** two *different* histograms can tie with positive probability, even for an analytic, strictly monotone $f$. For each $n\ge2$ there is such an $f$ with $m^-=1<2\le m^+$ with positive probability. For generic $f$ this does not happen: the best histogram is almost surely unique for every $n$. (The first is `ties_exist` in Lean, the second on paper, refereed: [ties.md](ties.md).) For a positive $C^2$ density on $[0,1]$ with finitely many turning points and no flat part, $\Pr(m^+\ne m^-)\to0$ ([unique.md](unique.md), `one_list` in Lean). The same holds for all continuous tame densities without flat parts, with any zeros at the ends and any tails (`oneNumber` in Lean). On paper also with jumps and zeros inside and with poles at the ends, so for every Beta density except the uniform one and every Gamma density ([unique-poles.md](unique-poles.md)). Open: poles $|x-z|^{-b}$ inside, and poles of order one.
* **Jumps:** a rule with the oracle's constant exists ([bounded-variation.md](bounded-variation.md), in Lean), but it is poor for $n\le10^6$. Open: a rule that is good at practical sizes, and one without a first estimate.
* The numbers $C$, $\kappa$, $c$ and $v$ are not proved. See [issue 5](https://github.com/JonasMoss/phorogram/issues/5).

## What the paper is about

* **Core:** theorems 1 to 3 on all three kinds of interval, with the Borel law as part of theorem 1.
* **Practice:** estimators without a first estimate, the rule in linear time, the choice of grid, and what greedy and look-ahead searches do.
* **Role not decided:** theorem 4 on edges fixed before the data. Theorems 5 to 7 are shorter sections or supplements. Theorem 8 could be a paper of its own.
