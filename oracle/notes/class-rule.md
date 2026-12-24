# One estimate, every class of partitions

*By an AI agent. Everything in sections 1 and 2 is in Lean ([ClassRule](../lean/ClassRule.lean)). Section 3 reads off an older simulation. No human has checked the note.*

## 1. Results

$X_1,\dots,X_n$ are independent with density $f\in H^1[0,1]$. Let $\mathcal P$ be any countable set of finite partitions of $[0,1]$. For $P\in\mathcal P$ let $H_P$ be the histogram with empirical heights. The oracle of the class knows $f$ and the sample and has the loss $L_{\mathcal P}=\inf_{P\in\mathcal P}\|H_P-f\|^2$, with the norm of $L^2[0,1]$.

**The rule.** Let $g$ be an estimate of $f$, computed from the same sample. Take $\hat P\in\mathcal P$ with $\|H_{\hat P}-g\|^2\le\|H_P-g\|^2+\tau$ for all $P\in\mathcal P$.

**Theorem 1 (one inequality for all classes).** For every $n\ge1$, every class and every measurable choice of $\hat P$
$$\sqrt{\mathbb EL_{\mathcal P}}\ \le\ \sqrt{\mathbb E\|H_{\hat P}-f\|^2}\ \le\ \sqrt{\mathbb EL_{\mathcal P}}+2\sqrt{2\,\mathbb E\|g-f\|^2+\tfrac\tau2}.$$

The error on the right does not depend on the class. (`class_risk`)

**Theorem 2 (one estimate serves every class).** There is one estimate $g$, a linear spline chosen by cross-validation, such that for every $f\in H^1[0,1]$ that is not uniform and all classes $\mathcal P_n$, which may change with $n$ in any way,
$$\frac{\mathbb E\|H_{\hat P_n}-f\|^2}{\mathbb EL_{\mathcal P_n}}\to1,\qquad \tau_n=n^{-3}.$$
The convergence is uniform over the classes, since the difference of the root risks is at most a sequence $o(n^{-1/3})$ that depends on $f$ only. That bound holds for the uniform density too. (`class_data_driven`)

No rule with values in $\mathcal P_n$ has a smaller risk than the oracle of $\mathcal P_n$. So to first order the oracle's risk is what a rule can achieve in the class, whatever the class is: equal bins, partitions with few bins, partitions on a grid, or recursive partitions.

**Corollary 3 (tree histograms).** Let $\mathcal S$ be a finite menu of [patterns](split-patterns.md), and let the class be all finite trees with cuts from $\mathcal S$. There is one rule, computed from the sample, with
$$n^{2/3}\bigl(\mathbb E\|H_{\hat T}-f\|^2-\mathbb EL_n^*\bigr)\to0\qquad\text{for every }f\in H^1[0,1].$$
If the pieces are not all powers of one number, its scaled risk converges to $C_{\mathcal S}\int(f|f'|)^{2/3}$, with the constant of the tree oracle. (`tree_rule`, `tree_rule_limit`)

So the constants in [split-constants.md](split-constants.md) are also the best constants that tree histograms computed from the sample can have, in the limit for each fixed $f$. One rule has them for all $f$. This is not uniform in $f$.

## 2. Proof

Fix a sample. For every $P\in\mathcal P$, by the triangle inequality twice,
$$\|H_{\hat P}-f\|\le\|H_{\hat P}-g\|+\|g-f\|\le\|H_P-g\|+\sqrt\tau+\|g-f\|\le\|H_P-f\|+2\|g-f\|+\sqrt\tau .$$
Take the infimum over $P$. Then $0\le\|H_{\hat P}-f\|-\sqrt{L_{\mathcal P}}\le2\|g-f\|+\sqrt\tau$. Theorem 1 follows from the triangle inequality in $L^2$ of the sample, and $2\|g-f\|+\sqrt\tau\le2\sqrt{2\|g-f\|^2+\tau/2}$.

For Theorem 2, the spline has $n^{2/3}\,\mathbb E\|g-f\|^2\to0$ for every $f\in H^1[0,1]$ (`cvSpline_risk`). $L_{\mathcal P}$ is at least the loss of the free oracle, and $n^{2/3}$ times the mean of that has a positive limit if $f$ is not uniform (`oracle_tendsto`). Corollary 3 uses that the scaled risk of the tree oracle is bounded. $\hat P$ can be chosen measurably, as the first near minimizer in an enumeration of $\mathcal P$ (`exists_near`). $\square$

Countability is used only for measurability. The inequality for a fixed sample holds for every class, also one chosen from the sample.

The idea is old: compare with the best member of the class through an accurate first estimate. What it adds here is that the limits for tree oracles become limits for estimators.

## 3. At real sample sizes

The error in Theorem 1 has order $\sqrt{\mathbb E\|g-f\|^2}$, which is only a little smaller than $n^{-1/3}$. So the oracle's risk is reached slowly. The older [benchmark](recursive-haar.md) has the numbers. The table gives the mean loss of the rule divided by that of the oracle of the same class, averaged over six densities, with 1,000 samples each and a cross-validated spline with up to 32 cells. The cuts are rounded to a grid with $64(n/500)^{1/3}$ cells, so the classes are not quite those of Corollary 3.

| $n$ | halving | 30–50–70 | all cuts on the grid |
|--:|--:|--:|--:|
| 125 | 1.64 | 2.20 | 2.65 |
| 500 | 1.26 | 1.63 | 1.84 |
| 2000 | 1.14 | 1.37 | 1.46 |

* The larger the class, the further the rule is from its oracle. A small class has less to gain and less to lose.
* The rule with 30–50–70 loses only 1 to 3 percent more than the rule with all cuts on the grid, in the average over the densities. In the limit the exact cuts 30–50–70 cost 66 percent more than free edges. The two statements do not conflict, since the grid here has a few cells per bin ([split-constants.md](split-constants.md), end of section 4).

The numbers are computed from [scaling.csv](../sim/haar_adaptive/scaling.csv), rows `Truth` and `SplineWide`.

## 4. Open

* **Computation.** For halving the number of nodes down to length $\delta$ is about $2/\delta$, and dynamic programming finds $\hat T$ among trees with such nodes. For other menus the nodes rarely coincide and there are more of them. With cuts rounded to a grid of $M$ cells there are at most $M^2$ nodes, but the limit theorem with rounded cuts is not proved.
* **Rules without a first estimate**, such as a penalty per bin. CART is of this kind and is not covered.
