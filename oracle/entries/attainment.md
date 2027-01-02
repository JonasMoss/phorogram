# Matching the oracle from the sample

*Written by an AI agent. No human has read this. The [literature check](../../literature/trees-and-hindsight.md) was a limited search, so nothing here is claimed to be new.*

## The answer

The [oracle](oracle-loss.md) chooses the bins of a histogram after seeing both the sample and the density $f$. Its loss is about a quarter of that of the best bins fixed before the data (Simulation). Can a rule that sees only the sample do as well?

**Yes. Use the sample twice.** First estimate the density. This estimate, the *pilot*, need not be a histogram. Then take the histogram that is closest to the pilot. Its heights are the usual ones, computed from the counts of the same sample.

**One comparison carries most of this entry.** In root squared error, the histogram closest to a pilot is worse than the oracle by at most twice the error of the pilot. The oracle's loss is of order $n^{-2/3}$. So every pilot with a loss of smaller order gives the oracle's risk to first order. What remains is to find such pilots.

| Densities | A pilot that is good enough | Lean |
|:--|:--|:--|
| $H^1[0,1]$ | [Linear spline](#2-one-pilot-for-many-partition-classes), number of pieces by cross-validation | [`cvSpline_risk`](../lean/GeneralPilot/Spline.lean) |
| $H^1$ on the line or the half-line | [Gaussian kernel](#5-tails-and-jumps), bandwidth by cross-validation | [`gauss_cv_rule`](../lean/KernelCv/Kernels.lean), [`half_cv_rule`](../lean/HalfRisk/Rule.lean) |
| Bounded variation, so jumps are allowed, on $[0,1]$ or the line | [Lines on a dyadic tree](#5-tails-and-jumps), one tree or an [average of trees](#6-other-ways-to-attain-the-risk) | [`lineOnePilot`](../lean/JumpRisk/LineTree/Main.lean), [`average_pilot_line`](../lean/JumpRisk/AverageMain.lean) |

* **Any class of partitions.** The same spline serves if the partitions are limited in advance, for example to trees or to few bins. The rule then matches the oracle with the same limits.
* **It is fast.** One version takes linear time. At a million observations it considers all mergers of just 448 consecutive cells.
* **The risk says little about the number of bins.** The fast rule has far fewer bins than the oracle. A fit with free edges and a small tolerance has as many.
* **There are limits.** No rule matches the oracle uniformly over all densities with bounded slope. For a trend too weak to detect, the best worst-case ratio of the risks tends to five. At jumps the good risk comes late.

## Setting

Names after *short:* are readable restatements of the theorems in Lean, collected in [one folder](../lean/Survey/README.md). The symbols are in the [common table](../README.md#symbols).

$X_1,\dots,X_n$ are independent with density $f$. Unless we say otherwise $f\in H^1[0,1]$: it is absolutely continuous on $[0,1]$ with $\int f'^2<\infty$. A partition $P$ cuts $[0,1)$ into finitely many half-open bins $I$. Its histogram $H_P$ has the height $N_I/(n|I|)$ on $I$, where $N_I$ is the number of observations in $I$. We write
$$\|g\|^2=\int g^2,\qquad L(H)=\|H-f\|^2,\qquad L_*=\inf_PL(H_P),\qquad J=\int(f|f'|)^{2/3}.$$
$L_*$ is the loss of the oracle. *Risk* means mean loss. By the [limit for the oracle](oracle-loss.md#1-the-least-loss) $n^{2/3}\,\mathbb EL_*\to CJ$ with $C\approx0.220$. A rule $\widehat H$ **attains** the oracle risk if
$$n^{2/3}\,\mathbb E[L(\widehat H)-L_*]\to0,\qquad\text{that is}\qquad n^{2/3}\,\mathbb EL(\widehat H)\to CJ.$$
If $f$ is not uniform, the ratio of the two risks then tends to one. The uniform density has $L_*=0$ almost surely, so there we use the difference. In all limits $f$ is fixed, except in [section 7](#7-can-one-sample-size-work-for-a-whole-class).

## 1. How accurate must the pilot be?

**The comparison** (Lean, [`PilotNear.attain`](../lean/GeneralPilot/Compact.lean); short: [`use_twice`](../lean/Survey/Attainment.lean)). *Let $f,g\in L^2[0,1]$ and $\tau\ge0$, and let $\widehat H$ be a histogram of the sample with $\|\widehat H-g\|^2\le\|H_P-g\|^2+\tau$ for every partition $P$. Then*
$$\sqrt{L_*}\le\|\widehat H-f\|\le\sqrt{L_*}+2\|g-f\|+\sqrt\tau.$$

*Proof.* Let $P$ be any partition. Then $\|\widehat H-f\|\le\|\widehat H-g\|+\|g-f\|\le\|H_P-g\|+\sqrt\tau+\|g-f\|\le\|H_P-f\|+\sqrt\tau+2\|g-f\|$. Take the infimum over $P$. $\square$ Nothing in this is random, so the pilot may use the same sample as the heights.

**Good pilots** (Lean, [`compact_excess`](../lean/GeneralPilot/Excess.lean); short: [`attain`](../lean/Survey/Attainment.lean)). *Let $g_n$ be a function of the sample and the place, jointly measurable, and in $L^2[0,1]$ for every sample. Choose $\widehat H$ within $\tau_n\ge0$ of the closest histogram, almost surely, with $\tau_n$ not random and $L(\widehat H)$ measurable. If*
$$\mathbb E\|g_n-f\|^2=o(n^{-2/3})\qquad\text{and}\qquad\tau_n=o(n^{-2/3}),\tag{1}$$
*then $\widehat H$ attains the oracle risk.*

* *Which estimates satisfy (1)?* Never a histogram, if $f$ is not uniform, since its loss is at least $L_*$. But an estimate that follows the slope of $f$, and averages over many [natural lengths](oracle-loss.md#natural-lengths), does.
* *(1) is not necessary.* The pilot only ranks partitions. Every histogram integrates to one, so adding a constant to a pilot in $L^2$ changes no comparison (Lean, [`near_shift`](../lean/SmallClaims/Shift.lean); short: [`same_choice`](../lean/Survey/Shift.lean)). The pilot $f+c$ gives the oracle loss for every $c$ (Lean, [`shift_exact`](../lean/SmallClaims/Shift.lean); short: [`shifted_pilot`](../lean/Survey/Shift.lean)).
  In an example with ten observations and two possible cuts the choice depends on the slope of a linear pilot alone (Lean, [`second_cut_iff`](../lean/AttainmentExample.lean), [example](../notes/general-pilots.md#an-example-with-ten-observations)). See also [ranking two pilots](../notes/pilot-ranking.md) and [averaging](../notes/pilot-averaging.md).

## 2. One pilot for many partition classes

**The spline.** Let $M$ be the largest power of two with $M^3\le n$. For $q=1,2,4,\dots,M$ let $g_q$ be the projection of the sample onto the continuous functions that are linear on each of $q$ equal intervals. In terms of the kernel $K_q$ of the projection, $g_q(x)=\frac1n\sum_iK_q(x,X_i)$. Choose the $q$ that minimizes the cross-validation score
$$\int g_q^2-\frac2{n(n-1)}\sum_{i\ne j}K_q(X_i,X_j)$$
in a measurable way, and $q=1$ if $n=1$.

**The spline is a good pilot** (Lean, [`cvSpline_risk`](../lean/GeneralPilot/Spline.lean), [`data_driven_histogram`](../lean/GeneralPilot/Spline.lean); short: [`spline_pilot`](../lean/Survey/Attainment.lean)). *It satisfies the condition on the pilot in (1) for every density in $H^1[0,1]$. A measurable fit with free edges and $\tau_n=n^{-3}$ exists, and attains the oracle risk.*

*Idea.* The squared bias of the spline is $o(q^{-2})$ for a fixed $f$, because its slope on each interval can be the mean of $f'$ there, and these means converge to $f'$ in $L^2$. The noise is $O(q/n)$. With $q$ a small multiple of $n^{1/3}$ both are small against $n^{-2/3}$. Cross-validation costs at most a factor of four and a term $O(\frac{\log n}n)$ ([`cv_risk`](../lean/GeneralPilot/CV.lean)).

**The spline serves every class** (Lean, [`class_data_driven`](../lean/ClassRule/Trees.lean), [`exists_near`](../lean/ClassRule/Basic.lean); short: [`every_class`](../lean/Survey/Attainment.lean)). *Let $\mathcal P_n$ be a nonempty countable set of partitions, fixed before the data. It may change with $n$. Let $L_{\mathcal P_n}$ be the least loss in $\mathcal P_n$. Choose in $\mathcal P_n$, measurably, a histogram whose squared distance to the spline is within $n^{-3}$ of the least. Such a choice exists, and*
$$0\le\sqrt{\mathbb EL(\widehat H)}-\sqrt{\mathbb EL_{\mathcal P_n}}=o(n^{-1/3}).$$
*The bound is the same for all classes. If $f$ is not uniform, the ratio of the two risks tends to one.*

*Idea.* The comparison of section 1 holds within any class, and $L_{\mathcal P_n}\ge L_*$ bounds the ratio.

| Class | What the rule matches |
|:--|:--|
| All partitions | The oracle, $CJ$ |
| At most $\max(1,\lfloor\nu n^{1/3}\rfloor)$ bins | The [least loss with as many bins](oracle-loss.md#2-how-many-bins-are-needed) (Lean, short: [`bins_rule`](../lean/Survey/OneRule.lean)) |
| [Runs](freedom.md#2-runs) of equal bins, [lists of partitions](freedom.md#1-nats) | Their oracles, see [the sample is enough](freedom.md#the-sample-is-enough) |
| Trees with a finite nonempty set of [allowed cuts](freedom.md#3-cuts-at-a-few-fractions) | The best tree (Lean, [`tree_rule`](../lean/ClassRule/Trees.lean)) |
| Edges on a regular grid | The best grid histogram, in [linear time](#3-a-linear-time-fit) |

The classes of all partitions, of few bins and of runs are not countable. There Lean uses countable classes that come as close.

**In samples of moderate size** the rule is worse, the more so for large classes (Simulation, [data](../sim/haar_adaptive/scaling.csv), rows `Truth` and `SplineWide`). The table has the mean loss of the rule divided by that of the oracle of the same class. It is an average over six densities with 1,000 samples each, and cuts are rounded to a grid of $64(n/500)^{1/3}$ cells.

| $n$ | Halving | Cuts at 30, 50 or 70 percent | All cuts on the grid |
|--:|--:|--:|--:|
| 125 | 1.64 | 2.20 | 2.65 |
| 500 | 1.26 | 1.63 | 1.84 |
| 2000 | 1.14 | 1.37 | 1.46 |

**Monotone histograms** (Lean, [`monotone_rule`](../lean/Survey/Monotone.lean). No human has read this). *One rule, computed from the sample alone, always gives a histogram that increases on $[0,1]$ or one that decreases. For every density in $H^1[0,1]$ that is monotone, $n^{2/3}L(\widehat H)\to CJ$ in mean and almost surely.* The rule takes, among the monotone histograms, the one closest to the spline, up to $n^{-3}$.

*Idea.* The comparison of section 1 holds for the class of monotone histograms too, although it depends on the sample. And for a monotone density this class [contains the best histograms](oracle-loss.md#1-the-least-loss). The Grenander estimator, the usual choice here, has [three times this loss](taut-string.md#1-the-constant).

**Several families of pilots** (Lean, [`MenuOK.finite`](../lean/SharpRisk/PooledFinite.lean), [statement](../notes/pooled-pilot-sharp.md#what-the-selection-costs)). Cross-validation can also choose the family. Take $N_n=o(n^{1/3})$ linear estimates, fixed before the data, under mild bounds on their kernels. The root risk of the chosen one is at most that of the best estimate *for each sample*, plus a multiple of $\sqrt{N_n/n}$. So a list that contains the splines is as good as they are. There is a rule with [five families](../lean/SharpRisk/FivePilots.lean) ([`five_sharp`](../lean/SharpRisk/FivePilots.lean)), and a note on [longer lists](../notes/large-pilot-class.md).

## 3. A linear-time fit

**A coarse grid is enough** (Lean, [`grid_pilot_sharp`](../lean/SharpRisk/FewBins.lean)). *Let the edges lie on a regular grid of $m\ge1$ cells, fixed before the data, with $m/n^{1/3}\to\infty$. The histogram on the grid that is exactly closest to a pilot as in (1) attains the risk of the **free** oracle, if its loss is measurable.* The reason is that a grid this fine costs the [oracle](oracle-loss.md#4-allowed-edges-chosen-from-the-data) nothing to first order.

**Linear time** (Lean, [`linear_time_sharp`](../lean/LinearTime/Theorem.lean), [`square_bound`](../lean/LinearTime/Work.lean); short: [`linear_time`](../lean/Survey/Attainment.lean)). *Take the spline of section 2 with $M=2^k$, and the grid with $m=(k+1)M$ cells. For $n\ge1$ the [algorithm](../notes/linear-time-sharp.md) finds the closest grid histogram in at most $161n$ steps. It attains the free oracle risk for every density in $H^1[0,1]$.* A step is an update, a table entry, a kernel query or a comparison, with unit-cost arithmetic.

1. Count the observations in the grid cells. On each cell of the finest spline store the sums of $1,x,x^2$. They suffice for all scores, because the kernels are linear in each argument on each cell.
2. The cost of a bin $I$ is $\int_Ig^2+(p^2-2pu)/|I|$ with $p=N_I/n$ and $u=\int_Ig$. It comes from cumulative sums.
3. Find the best partition of the first $j$ cells for $j=1,\dots,m$, each from the earlier ones. There are $m(m+1)/2$ possible last bins, and $m^2\le4n$.

**Many histograms attain the risk** (Lean, [`many_sharp_fits`](../lean/ManyFits/Final.lean)). *Let $\log p_n=o(n^{1/3})$ with integers $p_n\ge1$, and take a regular grid of $m$ cells with $m/n^{1/3}\to\infty$ and $m=o(n^{2/3})$. One rule gives, from the sample, a finite set $\mathcal A_n$ of partitions with edges on the grid. For every density in $H^1[0,1]$, $n^{2/3}\,\mathbb E\max_{P\in\mathcal A_n}L(H_P)\to CJ$. With probability tending to one, $\mathcal A_n$ has at least $p_n$ histograms that differ in $L^2[0,1]$.*

* *Counts alone suffice.* $\mathcal A_n$ can be a function of the counts in the $m$ cells (Lean, [`many_count_fits`](../lean/CountFits/Final.lean)). For one such rule $m/n^{1/3}\to\infty$ is enough (Lean, [`count_rule`](../lean/CountFits/Final.lean)).
* *Idea.* Change one good fit in a few short windows of small total length ([proofs](../notes/two-theorems.md#the-shorter-proof)).

## 4. Risk and bin counts answer different questions

The best partition has [about $\kappa n^{2/3}$ bins](best-partition.md#1-the-number-of-bins) up to a factor that depends on $f$. The rule of section 3 has at most $2\sqrt n$, and yet its risk is the same to first order. So the risk does not determine the number of bins. A rule needs free edges and a small tolerance to get both right.

**One rule for risk, number and contents** (Lean, [`uniform_rule`](../lean/Uniform/Rule.lean), [`FittedRule`](../lean/SharpCount/ContentsRules.lean); short: [`one_rule`](../lean/Survey/OneRule.lean)). *A histogram with free edges, within $n^{-3}$ of the closest one to the spline of section 2, can be chosen such that for every density in $H^1[0,1]$, almost surely,*
$$n^{2/3}L(\widehat H)\to CJ,\qquad\frac{k(\widehat H)}{n^{2/3}}\to\kappa\int_0^1(f|f'|)^{1/3},$$
*where $k$ is the number of bins with at least one observation. If $f$ is not uniform, the shares of these bins with $j=1,2,\dots$ observations converge in total variation to the Borel law $e^{-j}j^{j-1}/j!$.* These are the limits [for the oracle](best-partition.md#1-the-number-of-bins).

**With any good pilot** (Lean, [`projected_pilot`](../lean/GeneralPilot/Pilot.lean), [`sharp_count_mean`](../lean/SharpCount/SharpMean.lean)). *Project a pilot that satisfies (1) onto the continuous linear splines on $\lceil n^{1/3}\rceil$ equal intervals. The result satisfies (1) too. Let $0\le\tau_n=o(n^{-7/3})$. Then the error in the limit for $k$ above, for all histograms within $\tau_n$ of the closest to the projection at once, is at most a random variable whose mean tends to zero.* Only the pilot uses these intervals, the edges are free.

*Idea.* The fitted distribution function meets the empirical one at the edges, and the proof counts these meetings. The projection controls the slope of the pilot on short stretches, which decides how many meetings there are ([count argument](../notes/attainment.md), [guide to the Lean proof](../lean/SharpCount.lean)).

If the oracle and the rule use the same grid, a kernel pilot can match the number too, see [edges on a grid](best-partition.md#5-edges-on-a-grid).

## 5. Tails and jumps

On $\mathbb R$ and $[0,\infty)$ a histogram has finitely many disjoint bounded bins that lie in the domain and cover all observations. It is zero elsewhere. $L_*$ and $J$ refer to that domain.

**Tails** (Lean, [`gauss_cv_rule`](../lean/KernelCv/Kernels.lean), [`half_cv_rule`](../lean/HalfRisk/Rule.lean)). *Let $f\in H^1(\mathbb R)$ or $f\in H^1[0,\infty)$. Take a Gaussian kernel estimate, reflected at zero on the half-line, whose bandwidth $2^{-j}$ with $0\le j\le\lfloor\log_2n\rfloor$ is chosen by least-squares cross-validation. For every $\tau_n>0$ that is not random and $o(n^{-2/3})$, one rule that fits this estimate to within $\tau_n$ attains the oracle risk for all such $f$.*

*Idea.* The kernel is symmetric, so the squared bias at bandwidth $b$ is $o(b^2)$, and the variance is $O(\frac1{nb})$. See also [another selector](../notes/sj-cusp.md) and [computing](../notes/linear-time-line.md).

**Jumps** (Lean, [`oneRule`](../lean/JumpRisk/Main.lean), [`halfOneRule`](../lean/JumpRisk/LineMain.lean), [`lineOneRule`](../lean/JumpRisk/LineMain.lean); short: [`jumps`](../lean/Survey/Domains.lean), [`unbounded`](../lean/Survey/Domains.lean)). *On each of $[0,1]$, $[0,\infty)$ and $\mathbb R$ one rule has $n^{2/3}\,\mathbb EL(\widehat H)\to CJ$ for every density of bounded variation.* Here $f'$ is the derivative almost everywhere. No moments are needed. For a step density $J=0$, so the risk is $o(n^{-2/3})$.

*Idea.* One third of the sample gives least squares lines, cut off at a height, on dyadic trees. The second chooses the tree, and the third the height. The histogram uses all observations, with $\tau_n=\frac1{n+1}$. Where $f$ has a derivative a line fits well, and small pieces take care of the jumps. The total variation bounds their number ([proof](../notes/bounded-variation.md)).

**A kernel pilot fails at jumps** (Lean, [`jump_order`](../lean/PilotJump/Main.lean), [`jump_floor`](../lean/PilotJump/Main.lean)). *Let $f$ be $H^1$ on each of finitely many pieces of $[0,1]$, with at least one jump inside. Take the reflected Gaussian kernel estimate with a bandwidth $b$ that is not random, and fit it with free edges to within $K/n$, with $K\ge0$ fixed and measurable loss. There are $b_0,a,A>0$, depending on $f$ and $K$, such that for all $n\ge1$ and $0<b\le b_0$*
$$a\Bigl(\frac1{nb}+b\Bigr)\le\mathbb EL(\widehat H)\le A\Bigl(\frac1{nb}+b\Bigr).$$

* So no $b\le b_0$ gives a better rate than $n^{-1/2}$. [One example](../lean/PilotJump/Main.lean) (`half_rule`) is $\frac32$ on $[0,\frac12)$ and $\frac12$ on $[\frac12,1]$.
* *Idea.* The pilot turns a jump into a ramp of width $b$. One bin across the ramp is closer to the pilot than the jump is. And bins longer than $b$ average more observations than the pilot does, so they are closer to it than $f$ is.
* *The constant* (Paper, AI-refereed subject to the quoted local estimates, last repairs not reread, [note](../notes/pilot-jumps.md)). Let $b\to0$ with $b\ge n^{-1+\varepsilon}$ for a fixed $\varepsilon>0$. The mean loss of an exact fit is $(1+o(1))\bigl(\frac{c_1}{nb}+c_2b\sum_j\Delta_j^2\bigr)$, where $\Delta_j$ are the jumps, $c_1$ depends on the kernel only and $c_2=\frac12\Phi^{-1}(\frac34)$. An observation at an edge may go to either side.

## 6. Other ways to attain the risk

**Average trees instead of choosing one.** Both pilots below satisfy the condition in (1) for every density of bounded variation on $[0,1]$. So the histogram of the same sample nearest to the pilot, up to $\frac1{n+1}$, attains the risk.

* *With squares* (Lean, [`average_pilot`](../lean/JumpRisk/AverageMain.lean), [`average_rule`](../lean/JumpRisk/AverageMain.lean)). One third of the sample gives lines on the pieces of every dyadic tree. The second third weights the trees by their least squares score and number of pieces, and the last third chooses a cap for the height ([definition](../notes/practical-first-estimate.md#weights-from-squares)). The pilot is as good on $\mathbb R$ ([`average_pilot_line`](../lean/JumpRisk/AverageMain.lean)).
  *Idea.* The averaged score is at most the score of any one tree plus a price per piece ([`gibbs`](../lean/JumpRisk/Tree/Average.lean)), and the loss of a mean is at most the mean loss. So the bound for the best tree carries over ([`avg_risk`](../lean/JumpRisk/Tree/Average.lean)).
* *With likelihoods* (Lean, [`lik_pilot`](../lean/JumpRisk/Weights/Main.lean), [`lik_rule`](../lean/JumpRisk/Weights/Main.lean)). Put a prior on densities that are constant or linear on the pieces of a random dyadic tree, and weight them by a power $0<\alpha<1$ of their likelihood. First mix a share $0<\omega<1$ of the uniform density into the sample, and remove it afterwards ([definition](../notes/practical-first-estimate.md#the-rule-in-lean)).
  With $\omega=0$ the condition on the pilot holds if $f$ is also bounded away from zero.
* *As in the simulation* (Paper, [proof](../notes/practical-first-estimate.md), [AI review](../reviews/practical-first-estimate-referee.md)). The same holds for the version that we ran, which counts the sample in cells and shifts the tree differently.

**Without a pilot for the density.** The following rules minimize a criterion of their own. All attain the risk for every density in $H^1[0,1]$.

* *Estimate the slope* (Lean, [`histLoss_slope`](../lean/SlopeRule/Basic.lean), [`slope_sharp_grow`](../lean/SlopeRule/Main.lean)). Let $F_n$ be the empirical distribution function and $E_H(x)=F_n(x)-\int_0^xH$. Integration by parts gives, almost surely,
$$L(H)=K_{f'}(H)+\int f^2-\frac2n\sum_if(X_i),\qquad K_s(H)=\int H^2-2\int E_Hs.$$
  So the loss depends on $H$ through $f'$ only. Let $s_n\in L^2$ be computed from the sample, with an integrable squared error, and let $\beta_n\to\infty$, not random, with $\beta_n^4\,\mathbb E\|s_n-f'\|^2\to0$. Every rule with measurable loss that minimizes $K_{s_n}$ to within $o(n^{-2/3})$, over bins of length at most $\beta_nn^{-1/3}$, attains the risk.
  Without the limit on the length even a consistent slope can fail, for $f=2x$ (Lean, [`cap_needed`](../lean/SlopeRule/CapNeeded.lean)). 
  *A consistent slope is also needed* (Lean, [`slope_needed`](../lean/SlopeNeeded/Compact.lean), [`slope_iff`](../lean/SlopeNeeded/Iff.lean), [`hindsight`](../lean/SlopeNeeded/Rules.lean), for slopes that are tight in $L^2$). If $f'\ne0$ almost everywhere, the fits with slowly growing bins attain the risk if and only if $s_n\to f'$ in $L^2$, in probability. And the slope can be read off any histogram that attains the risk: take the slope in a fixed compact set for which this histogram is best. It tends to $f'$ where $f'\ne0$. For all slowly varying slopes this is a [paper proof](../notes/slope-necessary.md), AI-refereed.
  See also [slope fits](../notes/knot-density-slope.md), [series estimates](../notes/slope-series.md) and [bin budgets](../notes/slope-budget.md).
* *Penalize what is not smooth* (Lean, [`penalized_sharp`](../lean/FrequencyRule/Rule.lean)). Choose a number $m$ of cosine frequencies by cross-validation over the powers of two up to $n^{1/3}$, and put $a=n^{1/3}/m$. Let $P_m$ project onto the constant and the first $m$ cosines. For every $\tau_n>0$ that is not random and $o(n^{-2/3})$ there is a rule that attains the risk by minimizing
$$\int H^2-\frac2n\sum_iH(X_i)+4a\|H-P_mH\|^2$$
  to within $\tau_n$, over bins of length at most $a^{1/4}n^{-1/3}$. The [penalty](../notes/penalized-sharp.md) charges what the histogram's own smooth part misses. Compare a [price per bin](width-and-price.md).
* *A budget of bins* (Lean, [`attainment`](../lean/IntrinsicBudget/Sharp.lean)). Fix $\nu>0$ and let $L_K$ be the [least loss with at most $K=\max(1,\lfloor\nu n^{1/3}\rfloor)$ bins](oracle-loss.md#2-how-many-bins-are-needed), empty ones included. One rule, computed from counts, has at most $K$ bins and $n^{2/3}\,\mathbb E[L(\widehat H)-L_K]\to0$ for every density in $H^1[0,1]$. It minimizes the distance from the histogram to [its own lines on blocks](../notes/intrinsic-histogram.md), with some prescribed cuts ([construction](../INTRINSIC-LEAN.md#pilot-free-budget-theorem)). The [spline](#2-one-pilot-for-many-partition-classes) does the same.

The [taut string](taut-string.md#4-the-string-as-a-pilot) gives further pilots.

## 7. Can one sample size work for a whole class?

So far the density was fixed. A rule attains *uniformly* over a set of densities if the ratio of its risk to the oracle risk tends to one uniformly. The set must not contain the uniform density, where the oracle risk is zero.

**Yes on compact sets** (Lean, [`uniform_rule`](../lean/Uniform/Rule.lean); short: [`one_rule`](../lean/Survey/OneRule.lean)). *The rule of section 4 can be chosen to attain uniformly on every set of densities that is compact in $H^1[0,1]$ and does not contain the uniform density. The same rule does so for all $\alpha,A,\eta>0$ on the differentiable densities with*
$$|f'|\le A,\qquad|f'(x)-f'(y)|\le A|x-y|^\alpha,\qquad\max f\ge1+\eta.$$
On such sets splines approximate uniformly well, and the scaled oracle risk stays away from zero.

**No over all bounded slopes** (Lean, [`no_uniform_mean`](../lean/NoUniform/Main.lean), [`no_uniform_ball_mean`](../lean/NoUniform/BallMain.lean); short: [`no_uniform`](../lean/Survey/OneRule.lean)).

* *There is $a>0$ such that for every $A>0$ some $\eta>0$ has this property: for all large $n$, every histogram rule with measurable loss has at least $1+a$ times the oracle risk, which is positive, at some $A$-Lipschitz density with $f\ge\frac12$ and $\max f\ge1+\eta$.*
* *For every density $f_0\in H^1[0,1]$ there is $a(f_0)>0$ such that for every $\rho>0$ and all large $n$ the factor is at least $1+a(f_0)\min(\rho^2,1)$ at some density within $\rho$ of $f_0$ in $H^1[0,1]$.*

*Idea.* Small local waves are hard to learn from the data, but their signs decide where the best edges are ([note](../notes/uniformity.md)).

### Weak trends

**The factor five** (Lean, [`ratio_five`](../lean/WeakTrend/Main.lean), [`ratio_lower`](../lean/WeakTrend/Main.lean), [`oracle_limit`](../lean/WeakTrend/Main.lean); short: [`factor_five`](../lean/Survey/TwoSlopes.lean)). *Take the two densities $1\pm b_n(x-\frac12)$ with $b_n\ne0$ and $\sqrt n\,b_n\to0$. Consider the worst ratio, over the two, of the risk to that of the free oracle. Its least value over all estimators tends to five.* An estimator is any jointly measurable function of the sample and the place, with or without a random seed. The histogram with one bin attains the limit.

*Idea.* The data cannot tell the two signs apart, so nobody beats the loss $b_n^2/12$ of one bin. The oracle knows the sign, and its risk is $(\frac1{60}+o(1))b_n^2$. It cuts where the empirical and the true distribution function agree, which costs no noise and lowers the bias. The mean sum of the cubed lengths of these bins tends to $\frac15$.

**Other shapes** (Lean, [`shape_limit`](../lean/WeakTrend/ShapeLimit.lean), [`shape_ratio`](../lean/WeakTrend/ShapeRatio.lean)). *Let $h\ne0$ be Lipschitz on $[0,1]$ with $\int h=0$, and $b_n$ as above. For $1\pm b_nh$ the risk of the oracle is $(D(h)+o(1))b_n^2$ and the least worst ratio tends to $\int h^2/D(h)$, with a number $D(h)>0$.*

* *What is $D(h)$?* The squared error that remains if $h$ is averaged between neighbouring zeros of a Brownian bridge, in mean (Lean, [`bridge_loss`](../lean/WeakTrend/BridgeMean.lean)). The [note](../notes/weak-trends.md#in-lean) has a formula and what else Lean proves about the cuts.
* *On a coarse grid the oracle gains nothing* (Lean, [`grid_one`](../lean/WeakTrend/Grid.lean), [`grid_risk`](../lean/WeakTrend/Grid.lean)). Let the cuts be multiples of $\frac1m$, let $n$ divide $m$, and let $h$ have Lipschitz constant $A$. If $|b_n|Am\le4$, then for every sample inside $(0,1)$ no histogram on the grid is closer to $1+b_nh$ than one bin.
* *More* (Paper, [note](../notes/weak-trends.md), two AI reviews). The loss of the oracle divided by $b_n^2$ converges in law. The limits also hold for continuous $h$, and for grids with $b_nm\to\infty$. For the line and $n\mid m$ the bound $4$ is sharp: if $b_nm\to c$ with $4<c<\infty$, the ratio tends to a number above $1$.

## Finite samples and open questions

* **More pieces can matter more than more data** (Simulation, [spline benchmark](../notes/linear-time-benchmarks.md), 200 paired samples for each density). For $1+0.7\cos(8\pi x)$ the mean loss at $n=500$ fell from $0.24920$ to $0.05016$ when the finest spline had eight pieces in place of four, on the same grid of 32 cells. Twelve more observations then gave $0.04952$. The wave has one full period on each quarter, so it is orthogonal to all splines with four pieces (Lean, [`waves_blind`](../lean/LinearStudy/Waves.lean)).
* **Jumps are expensive** (Simulation, [note](../notes/practical-first-estimate.md#4-simulation)). For a line with two jumps the average of trees by likelihood has about 7.9 times the best loss on a fine grid at $n=10^3$, and 4.3 times at $10^6$. The last number is from eight samples. The program integrates numerically and uses a restricted grid.
* **The comparison of section 1 alone promises little** (**Paper**, simple calculation). Suppose we know that $f=\frac12+x$ is a line, and fit one by least squares. The integral is one, so only the slope is estimated, with variance $\frac{11}n$. This pilot has mean squared error $\frac{11}{12n}$. Take $0.22\,n^{-2/3}J$ for the loss of the oracle (Simulation).
  Then the mean loss of the rule is at most about $5.3$ times that of the oracle at $n=10^3$, $2.0$ times at $10^6$ and $1.3$ times at $10^9$.

Open:

* Is there a rule with the guarantee for bounded variation that is clearly better at jumps for these $n$?
* What is the best uniform excess on small $H^1$ balls of radius $\rho$, as $\rho\to0$? It is at least of order $\rho^2$ (Lean) and at most of order $\rho^{1/3}$ (Paper), see [the note](../notes/uniformity.md).
* How fast can one compute the best tree from a set of fractions other than halving? Nodes of different trees rarely coincide. If cuts are rounded to $M$ cells there are at most $M^2$ nodes, but the limit theorem with rounded cuts is not proved.
* On which finer grids a kernel pilot matches the oracle's number of bins is an [open question on the best partition](best-partition.md#open).

## Earlier work

* **Cross-validation** by least squares goes back to Rudemo (1982) and [Bowman (1984)](https://doi.org/10.1093/biomet/71.2.353), see the [bibliography](../note/histograms.bib). Here the score chooses the pilot, not the bins. For least squares splines on $q$ equal cells and bounded $f$, Burman ([1985](https://doi.org/10.1007/BF00532670), Theorem 2.3 and section 3d, p. 618) proves that the loss at the chosen $q\le n^{2-\delta}$ is $1+o(1)$ times the least, in probability, if $f$ is not itself such a spline. For linear splines and $f\in H^1[0,1]$ the least is $o(n^{-2/3})$.
  So in probability our spline pilot is good by that theorem, up to small changes in the score and the list of $q$ (**Paper**, this remark). The paper does not use it to choose bins. Other pilots are discussed in the [notes](../notes/general-pilots.md).
* **Estimate first, then approximate.** [Kon and Plaskota (2005)](https://doi.org/10.1016/j.jco.2004.11.001) study this plan for a random function with a known prior, where the answer must lie in a given nonlinear family. The best approximation of the posterior centre has at most 4 times the least error that is possible from the same data (Corollary 1, p. 218). For a Gaussian prior and mean squared error in a Hilbert norm nothing does better (Remark 3, pp. 218–219). So the plan is known.
  Three things differ here: $f$ is fixed and unknown, the heights are the counts of the same sample, and the comparison is with the best histogram for that sample, with factor one. That was [not found](../../literature/trees-and-hindsight.md).
