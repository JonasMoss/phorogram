# Theorems on the oracle bin count, in detail

The inventory of statements with their conditions and status. For a readable account see the entry [What the best partition looks like](../entries/best-partition.md). Proofs are in the linked notes. The results on the loss and on rules are in the [survey](../survey.md).

**Status words.** *Lean*: checked by Lean. *Refereed*: written proof, checked by a separate agent.
*Written*: a proof exists, nobody else has checked it. *Target*: not yet proved in this form.

## Setting

$X_1,\dots,X_n$ are iid with density $f$ on $\mathbb R$. $H$ is a histogram with empirical bin masses, chosen after seeing the
data to minimize $\int(H-f)^2$. $m$ counts occupied bins, and $m^-\le m^+$ are its extreme values over fits whose loss tends to the
infimum at fixed sample. Write
$$
I(f)=\int(f|f'|)^{1/3}\,dx .
$$

## Main theorems: $H^1$

$\kappa>0$ is one universal constant, about $0.52\pm0.04$ by [simulation](local-model.md).

**Theorem 1 (typically $n^{2/3}$).** Let $f$ be a density of one of these kinds:

* $f\in H^1[0,1]$, not uniform, or
* $f\in H^1(\mathbb R)$, monotone for large $|x|$ on each side, with $\mathbb E|X|^\delta<\infty$ for **some** $\delta>0$.

Then $0<I(f)<\infty$ and, almost surely (the first limit also in every $L^p$, $p<\infty$),
$$
\frac{m^\pm}{n^{2/3}}\longrightarrow\kappa\,I(f),\qquad
\frac{\#\{\text{occupied bins with }k\text{ observations}\}}{m}\longrightarrow\frac{e^{-k}k^{k-1}}{k!}\quad(k\ge1),
$$
the second uniformly over fits whose loss tends to the infimum at fixed sample, with $m$ the count of that fit. $f$ may have zeros. For the uniform density on $[0,1]$, $m^-=1$.

**Theorem 2 (never fewer, sometimes more).** For **every** density $f\in H^1(\mathbb R)$, $I(f)\in(0,\infty]$ and almost surely
$$
\liminf_n\frac{m^-}{n^{2/3}}\ge\kappa\,I(f),
$$
while $\mathbb E\,m^+=o(n)$. The exponent is sharp by Theorem 1. The $o(n)$ is sharp too: for every positive sequence $r_n=o(n)$ some smooth $f\in H^1(\mathbb R)$ has $\mathbb E\,m^-/r_n\to\infty$. The densities in this table are smooth, positive and symmetric with decreasing tails:

| Tail of $f$ | Order of $\mathbb E\,m^\pm$ |
|---|---|
| $\lvert x\rvert^{-1-\alpha}$, any $\alpha>0$ (Theorem 1) | $n^{2/3}$ |
| $1/(x\log^px)$, $p>\frac32$ | $n^{2/3}$ |
| $1/(x\log^{3/2}x)$ | $n^{2/3}\log n$ |
| $1/(x\log^px)$, $1<p<\frac32$ | $n^{1/p}$ |
| $1/(x\log x\,(\log\log x)^2)$ | $n/\log n$ |
| $1/(x\,\log x\,\log_2x\cdots\log_{k-1}x\,(\log_kx)^2)$, $k\ge3$ | $n/\log_{k-1}n$ |

Here $\log_k$ is the $k$-fold logarithm, and $x$ stands for $\sqrt{A^2+x^2}$ with $A$ so large that all logarithms are at least 1. So **every** exponent in $[\frac23,1)$ occurs: for $\beta\in(\frac23,1)$ take $p=1/\beta$, which gives order $n^\beta$ for $\mathbb E\,m^-$ and $\mathbb E\,m^+$. After that come $n/\log n$, $n/\log\log n$, and so on.

**Remark (when exactly).** Let $f\in H^1(\mathbb R)$ be monotone for large $|x|$ with $|xf'|\ge cf$ there, $c>0$. Then almost surely $m^\pm/n^{2/3}\to\kappa I(f)\in(0,\infty]$, so the order is $n^{2/3}$ if and only if $I(f)<\infty$.
Without the slope condition $I(f)<\infty$ is necessary but not sufficient (staircase tails, section E).

*Proofs from the general results below.*

* *$I(f)>0$.* If $f'=0$ almost everywhere then $f$ is constant, by absolute continuity. Only the uniform density on $[0,1]$ is. Otherwise $f'\ne0$ on a set of positive measure, and $f>0$ almost everywhere on it.
* *Theorem 1.* It suffices to check (T). A bounded interval is one piece, since $H^1$ functions have bounded variation there. If $f$ decreases on $[r,\infty)$, take $S_j=[2^jr,2^{j+1}r]$. Then $w_j=2^jr\,f(2^jr)\le2P(S_{j-1})\le C2^{-\delta j}$ for $j\ge1$. Use Theorems A and B.
* *Theorem 2.* The lower half of the proof of Theorem A is local. Take $[-R,R]$ as the only piece, where $f$ is bounded and of bounded variation, so $I_{[-R,R]}(f)<\infty$. Choose good sets $G_j\subset(-R,R)$ with $I_{G_j}(f)\uparrow I_{[-R,R]}(f)$. Then $\liminf m^-/n^{2/3}\ge\kappa I_{G_j}(f)$ almost surely, for all $j$ and integers $R$ at once. Let $j\to\infty$, then $R\to\infty$. See [limit-theorem.md](limit-theorem.md), section 10. The bound $\mathbb E m^+=o(n)$ and the table up to $n/\log n$ are in [heavy-tail-counts.md](heavy-tail-counts.md). Its section 5 has the sharpness with "unbounded". For the limit take $L_k=n_{k+1}^2$ there, see [the report](../reviews/main-referee.md), issue 5.
* *Last row of the table.* Theorem 1 of [tail-criterion.md](tail-criterion.md) gives the order $\int\min\{nf,(nf)^{2/3}x^{-1/3}\}dx$, up to constant factors and $O(n^{2/3})$. Strict monotonicity gives it for $m^-$ too. With $y=\log x$ and $f=1/(xL(y))$ the two terms meet where $yL_0(y)\asymp n$, $L=yL_0$, at $y=Y$. Beyond it there are $n\Pr(\log X>Y)\asymp n/\log_{k-1}Y\asymp n/\log_{k-1}n$ observations. Below it the integral is $O(Y)=o(n/\log_{k-1}n)$. The report has a second proof, which repeats the argument for $n/\log n$.
* *Remark.* $\int_r^{2r}(f|f'|)^{1/3}\ge c^{1/3}\int_r^{2r}f^{2/3}x^{-1/3}dx\ge c'(rf(2r))^{2/3}$. So $I(f)<\infty$ gives $\sum_jw_j^{2/3}<\infty$, which is (T). If $I(f)=\infty$ use Theorem 2.

*Status.* [**Refereed**](../reviews/main-referee.md): Theorems 1 and 2, the table and the remark are correct, given the refereed results they use. The wording follows its repairs. In [Lean](../lean/H1Counts/Final.lean): for **every** non-uniform $f\in H^1[0,1]$, zeros allowed, there are $c,C>0$ with $cn^{2/3}\le\mathbb Em^-\le\mathbb Em^+\le Cn^{2/3}$ for large $n$ and $\Pr(m^-\ge cn^{2/3})\to1$. The constants depend on $f$. The sharp constant $\kappa I(f)$ is in [Lean](../lean/SharpCount/SharpCountMain.lean) too (`oracle_sharp_count`). The upper bound holds for every $n$ and for the uniform density too. Both limits of Theorem 1, the count and the contents, are in Lean almost surely for every nonuniform $f\in H^1[0,1]$ ([AlmostSure](../lean/AlmostSure/FinalMain.lean): `oracle_count_ae`, `oracle_contents_ae`), and in probability on $\mathbb R$ and $[0,\infty)$ under the conditions of the theorem ([LineCount](../lean/LineCount.lean): `line_count_law`, `half_law`).
Also in [Lean](../lean/TailCounts/Examples.lean): for $f\propto1/(s\log^ps)$, $p>1$, some $c>0$ gives $\Pr(m^-\ge cn^{1/p})\to1$, and the same with $n/\log n$ for $f\propto1/(s\log s(\log\log s)^2)$. So every exponent in $(\frac23,1)$ occurs as a **lower** bound, on the whole line and with unrestricted knots. [No universal rate](../lean/RateLadder/Sublinear.lean) is in Lean too: for every $r_n>0$ with $r_n/n\to0$ one $f$, smooth, symmetric, decreasing on $x>0$ and in $H^1(\mathbb R)$, has $\Pr(m^-\ge Mr_n)\to1$ for every $M$ and $\mathbb Em^-/r_n\to\infty$. So is the [ladder](../lean/RateLadder/Ladder.lean): for every $k\ge1$ an explicit density of the same kind with at least $cn/\log_kn$ bins, $\log_k$ the $k$-fold logarithm. The **matching upper bounds** are in [Lean](../lean/LineUpper/TwoSided.lean) as well: $n^{1/p}$ for $1<p<\frac32$, $n/\log n$ and $n/\log_kn$ are the exact orders of $m^-$ and $m^+$. So is [$\mathbb Em^+=o(n)$](../lean/LineUpper/Sublinear.lean) for every $f\in H^1(\mathbb R)$. The row $p=\frac32$ is not in Lean.
Order $n^{2/3}$ on the line in [Lean](../lean/LineUpper/Order.lean): the lower bound for **every** $f\in H^1(\mathbb R)$. The upper bound for bounded support, for the normal, the Cauchy and $1/(s\log^ps)$ with $p>\frac32$, and whenever $\mathbb E|X|^\delta<\infty$ and $|f'|\le L|x|^{a-1}f$ in the tails with $0\le a<2\delta$. With monotone tails and a moment alone, as in Theorem 1, the sharp count and the Borel law are in [Lean](../lean/LineCount/Main.lean) too, on $\mathbb R$ and on $[0,\infty)$, in probability (`line_count_law`, `half_law`). Measurability of the counts on the line is not proved, so upper bounds there are for upper integrals and lower bounds for lower integrals. For every $f\in H^1(\mathbb R)$, $\liminf\operatorname{Var}m^\pm/n\ge v\,P\{f'(X)\ne0\}$, refereed. The matching upper bound and the normal limit (section C) need more than $H^1$ in the present proof.

**Remark (half-line).** Theorems 1 and 2 hold for $f\in H^1[0,\infty)$ too, with the tail conditions at $+\infty$ only and $f(0)>0$ allowed. In Theorem 1 the pieces are $[0,r]$ and $[2^jr,2^{j+1}r]$, so (T) follows as before. The two arguments for Theorem 2 use bounded intervals inside $\{f>0\}$ only.
For the exponential density $I(f)=\frac32$, whatever the scale. A known end point changes the count by a bounded number of bins. It does matter for pilots (reflect at 0) and for grids (0 must be a knot if $f(0)>0$). *Written*, not refereed.

**Remark (jumps and histogram-like densities).** Let $f$ be a density on a bounded interval, absolutely continuous on each of $k$ closed pieces, with jumps allowed between them. Use partitions **of that interval**. Then either

* $f$ is constant on each piece, and $m^-\le2k-1$ for every sample and every $n$, while $m^+$ has order $\sqrt n$, or
* $m^\pm/n^{2/3}\to\kappa I(f)\in(0,\infty)$ almost surely.

So $m^-$ is either bounded or of order $n^{2/3}$. With partitions of the whole line the bound becomes $m^-\le2k+1$, and $2k-1$ can fail: an end bin may stretch far beyond the interval and drop outlying observations at no cost (example with $k=2$, $n=12$, $m^-=4$ in [the report](../reviews/main-referee.md), issue 1, recomputed separately). Both are in [Lean](../lean/LineSteps/Count.lean): the bound $2k+1$ for every sample in the support, and a [smaller example](../lean/LineSteps/Example.lean) with $k=2$, $n=4$, $m^-=4$. Whether $2k+1$ or $2k$ is sharp is open. For step densities see section D.

## General densities: the condition (T)

**The condition (T).** $\mathbb R$ splits, up to a null set for $f$, into countably many bounded intervals $S_k$ with
$$
\sum_k w_k^{2/3}<\infty,\qquad w_k=|S_k|\max\Bigl(\sup_{S_k}f,\ \operatorname{Var}_{S_k}f\Bigr).\tag{T}
$$
It is scale-free. It holds for every density of bounded variation on a bounded interval (one piece), and for the normal, logistic,
exponential, Cauchy, Student, Pareto, lognormal, and all Beta and Gamma densities. It implies $I(f)<\infty$ and that $f'$ exists almost everywhere.

## A. The count

**Theorem A.** There is a universal constant $\kappa>0$ such that under (T)
$$
\frac{m^\pm}{n^{2/3}}\longrightarrow\kappa\,I(f)\qquad\text{in }L^1\text{ and almost surely.}
$$
So the order is $n^{2/3}$ exactly when $f'\ne0$ on a set of positive measure.

**Lower bound without conditions.** For every density $f$ on $\mathbb R$ and every $M<\infty$, with $I(f)$ taken over the points where $f$ is differentiable,
$$
\Pr\bigl\{m^-\ge c_*\min(I(f),M)\,n^{2/3}\bigr\}\longrightarrow1 .
$$
So (T) is needed only for the upper bound and the limit. In particular $I(f)=\infty$ forces $m^-/n^{2/3}\to\infty$ in probability.

| Part | Extra condition now | Status | Source |
|---|---|---|---|
| Order $n^{2/3}$, $f=1/2+x$ | | Lean | [COUNT-LEAN.md](../COUNT-LEAN.md) |
| Order $n^{2/3}$, every non-uniform $f\in H^1[0,1]$ | none | Lean | [H1Counts](../lean/H1Counts/Final.lean) |
| Upper bound $C_*I(f)$ | none | Refereed | [general-densities.md](general-densities.md) |
| Lower bound $c_*I(f)$ | $f$ strictly monotone near almost every point with $f\lvert f'\rvert>0$ | Refereed | same |
| Lower bound $c_*I(f)$ | bounded variation on a bounded interval | [Refereed](../reviews/compact-h1-referee.md) | [compact-h1-counts.md](compact-h1-counts.md) |
| Lower bound $c_*I(f)$ | **none, every density on $\mathbb R$** | Refereed | [lower-bound-referee.md](../reviews/lower-bound-referee.md) |
| Limit in $L^1$ | bounded interval, piecewise $C^1$, $\inf f>0$ | Refereed, repairs reread | [mean-constant.md](mean-constant.md) |
| Limit in $L^1$ | $C^1$ near almost every point with $f\lvert f'\rvert>0$ | Refereed, given the line above | general-densities.md, section 9 |
| Limit almost surely and in $L^1$ | $H^1$ on a bounded interval | [Refereed](../reviews/almost-sure-referee.md) | [count-almost-sure.md](count-almost-sure.md) |
| Limit almost surely | $H^1[0,1]$ | Lean | [AlmostSure](../lean/AlmostSure/FinalMain.lean) |
| Limit in probability | $H^1(\mathbb R)$ or $H^1[0,\infty)$, monotone far out, $\mathbb E\lvert X\rvert^\delta<\infty$ | Lean | [LineCount](../lean/LineCount.lean) |
| **Theorem A as stated**, in every $L^p$ | none | [**Refereed**](../reviews/limit-referee-a.md), repairs reread | [limit-theorem.md](limit-theorem.md) |

## B. Bin contents

**Theorem B.** Under (T) with $I(f)>0$, the share of occupied bins holding exactly $k$ observations tends to
$e^{-k}k^{k-1}/k!$, in total variation and almost surely, uniformly over the minimizers.

| Part | Extra condition now | Status | Source |
|---|---|---|---|
| Linear density | | **Lean** | [BorelCounts](../lean/BorelCounts/TotalVariation.lean), [written proof](borel-law.md) |
| Every nonuniform $f\in H^1[0,1]$, almost surely | none | **Lean** | [AlmostSure](../lean/AlmostSure/FinalMain.lean) |
| $H^1(\mathbb R)$ or $H^1[0,\infty)$, in probability | monotone far out, $\mathbb E\lvert X\rvert^\delta<\infty$ | **Lean** | [LineCount](../lean/LineCount.lean) |
| General | strict monotonicity as above | Refereed | general-densities.md, section 8 |
| Every tame density with $I(f)<\infty$ that is not a step density, in probability, with the count $m\sim\kappa I(f)n^{2/3}$ | none | **Lean** | [CountMain](../lean/TameBins/CountMain.lean) |
| Tame in a structure with $\exp$, $\mathbb E\,\ell(X)^q=\infty$ for every $q>0$, in probability: the law $q_k$ of the greedy rule, with the count | none | **Lean** | [SparseMain](../lean/TameBins/SparseMain.lean), [proof](sparse-lean.md) |
| Every tame density that is not a step density, almost surely (**Lean**, [`tame_contents_ae`](../lean/TameBins/SureAll.lean)). Borel(1) if $\mathbb E\log^q(1+\lvert X\rvert)<\infty$ for some $q>\frac12$ and the same at poles, other laws for heavier tails | none | [Refereed](../reviews/contents-tame-referee.md), repairs not reread | [contents-tame.md](contents-tame.md) |
| **Theorem B as stated**, and almost surely | none | [**Refereed**](../reviews/limit-referee-b.md), repairs reread | [limit-theorem.md](limit-theorem.md) |

## Attainment: rules that use only the data

Let $H_g$ minimize $\int(H-g)^2$ for a pilot $g\in L^2$ computed from the same sample. It need not be a density. Minimize over a fine finite grid, or take limits along near-minimizers.

**Theorem D (one rule, no tuning).** Let $g$ be the Gaussian kernel estimate with the bandwidth of least squares cross-validation over powers of two, reflected at the ends on $[0,1]$. Let all real knots be allowed.

* For **every** nonuniform $f\in H^1[0,1]$ the rule has the oracle's risk, $L(H_g)/L_*\to1$ almost surely and in the ratio of means, its count $\kappa I(f)n^{2/3}$ and its Borel contents.
* For **every** $f\in H^1(\mathbb R)$ it has the oracle's risk. With eventually monotone tails and $\int\sqrt f<\infty$ also the count and the contents.
* If only $\int f^{2/3}|x|^{-1/3}<\infty$, for example $\mathbb E\log(1+|X|)<\infty$, and the tails are monotone, cap the fitted region at $\pm\hat M$, chosen from the data. Then all three hold.

**Theorem E ($\int\sqrt f$ is exact).** Let $f\in H^1(\mathbb R)$ have eventually monotone tails.

* If $\int\sqrt f<\infty$, **every** deterministic $b\to0$ with $nb^3\to\infty$ gives the oracle's count and contents almost surely.
* If $\int\sqrt f=\infty$, some such $b$, with $nb^3\to\infty$ as slowly as one likes, gives $m^-/n^{2/3}\to\infty$ in probability.
* At $b=(K/n)^{1/3}$, $K\ge1$ fixed, the order is at most $n^{2/3}$ if $\int\sqrt f<\infty$, and larger if $\int\sqrt f=\infty$.

*Status.* **Refereed** ([A](../reviews/one-rule-referee-a.md), [B](../reviews/one-rule-referee-b.md)), repairs reread: [one-rule.md](one-rule.md). In Lean: the risk in mean for every $f\in H^1(\mathbb R)$ (`line_cv_rule` in [KernelCv](../lean/KernelCv.lean)). The rest is not in Lean for this pilot. For the histogram fitted to the cross-validated linear spline all three limits are in Lean, almost surely, for every nonuniform $f\in H^1[0,1]$ (`data_driven_ae` in [SplineSure](../lean/SplineSure.lean)). No rate: for rough $f$ the approach is very slow. The bullets below give more detail for fixed bandwidths.


**Theorem F (one formula for the bin count of the pilot fit).** Let $I$ be $[0,1]$, $[0,\infty)$ or $\mathbb R$, and $f\in H^1(I)$ a density, eventually monotone at each infinite end. Let $g_b$ be the Gaussian kernel estimate, reflected at the finite ends of $I$, with deterministic $b\to0$, $b\ge n^{-1+\delta}$ for some $\delta>0$ (and $b\le n^{-\delta}$ if $f$ is uniform). Let $m$ be the number of occupied bins of any fit on a partition of $I$ whose loss $\int_I(H-g_b)^2$ is within $o(n^{-7/3})$ of the infimum, all real knots allowed. (For the uniform density: within $o(\min\{n^{-7/3},(nb)^{-7/2}\})$.)

* If $\int_I\sqrt f<\infty$, which always holds on $[0,1]$, then
$$
m\sim\sqrt{\frac nb}\int_I\sqrt f\;\Phi\Bigl(\frac{nb^3f'^2}f\Bigr)dx
$$
in probability, uniformly over the fits, and the contents converge to Borel(1) in total variation. Both hold almost surely if $nb^3$ is bounded, if $nb^3\to\infty$, or if $f$ is uniform. $\Phi:[0,\infty)\to(0,\infty)$ is continuous and independent of $I$, $f$ and $b$, with $\Phi(s)\sim\kappa s^{1/6}$ as $s\to\infty$.
* If $\int_I\sqrt f=\infty$ and $nb^3$ is bounded, then $m\sqrt{b/n}\to\infty$ almost surely, also without monotone tails.

For bounded $nb^3$, and for the uniform density, two things are known beyond this. The usual boundary corrections (pointwise renormalization, boundary kernels, the linear form of the local linear estimate) do not change the law. Another symmetric kernel with compact support and Lipschitz derivative changes only $\Phi$. Kernels whose width depends on the place change the weights: beta and gamma kernels are in [asymmetric-kernels.md](asymmetric-kernels.md) (read by one referee, repairs not reread).

*Status.* **Refereed**: [limit-law.md](limit-law.md), reports [C](../reviews/limit-law-referee-C.md), [D](../reviews/limit-law-referee-D.md), [F](../reviews/limit-law-referee-F.md) for $[0,1]$ and $nb^3\to K$, [E](../reviews/limit-law-referee-E.md), [G](../reviews/limit-law-referee-G.md) for the rest. Repairs are made. The half-line (section 11) and the collected statement were read in report [I](../reviews/limit-law-referee-I.md). Its repairs are made and were not reread. Not in Lean. The two scales in the tube lemmas are treated in [tube-scaling.md](tube-scaling.md).

* **Risk.** For every sample $\sqrt{L(H_g)}\le\sqrt{L_*}+2\|g-f\|_2$. So $\mathbb E\|g-f\|_2^2=o(n^{-2/3})$ gives the sharp constant of the oracle risk. For $f\in H^s(\mathbb R)$, $s>1$, a Gaussian kernel estimate with bandwidth $n^{-1/3}\log(en)$ does this. On $[0,1]$ it must be reflected at both ends, otherwise a nonzero end value ruins the rate.
  [**Refereed**](../reviews/main-referee.md): correct ([paper draft](../note/histograms.tex), [compact](note-pilot.md), [whole line](whole-line-pilot.md)). No moments are needed. The step from pilot to oracle is in [Lean](../lean/TailCounts/Attain.lean). The rate of the Gaussian pilot is in [Lean](../lean/KernelPilot/Bandwidth.lean) as well, for $f'\in L^2$ with $\|f'(\cdot+h)-f'\|_2\le A|h|^a$, $0<a\le1$. This contains $H^{1+a}$, [in Lean](../lean/KernelPilot/Fourier.lean) with the condition $\int|\xi|^{2a}|\widehat{f'}|^2<\infty$. So for one rule that uses only the data, and every density in $H^s(\mathbb R)$, $1<s\le2$, the sharp constant is in Lean (`gauss_pilot_sharp` in [PilotRule](../lean/LineRisk/PilotRule.lean)). By the report (issue 9, one reader so far) the bandwidth may also be data-driven, if it is kept in a slowly growing range around $n^{-1/3}\log(en)$.
* **Count and contents on $[0,1]$.** Let $f\in H^1[0,1]$, not uniform, and let $g$ be the Gaussian kernel estimate, reflected at both ends, with deterministic bandwidth $b\to0$, $nb^3\to\infty$. Then almost surely $m^\pm(H_g)/n^{2/3}\to\kappa I(f)$ and the contents follow the Borel law. No $s>1$ is needed. What counts is that $g'$ is close to $f'$ in $L^2$.
  **Refereed** ([A](../reviews/attainment-referee-a.md) for the general theorem, [B](../reviews/attainment-referee-b.md) for kernels): correct, repairs reread ([attainment.md](attainment.md)).
* **All at once.** For $f\in H^s[0,1]$, $s>1$, not uniform, and $b=n^{-1/3}\log(en)$ the rule has the risk constant, the count and the contents of the oracle. **Refereed**, same reports.
* **The bandwidth matters for the risk.** Let $f\in H^2[0,1]$ with $f'(0)\ne0$ or $f'(1)\ne0$, and $nb^3\to\infty$, $b\to0$. The count and contents are always those of the oracle. The risk constant is that of the oracle if and only if $n^{2/9}b\to0$. So $b=cn^{-1/5}$ fails: the reflected estimate is flat near the end, over a length of order $b$. **Refereed**, repairs reread.
* **On the line.** The lower half always holds, refereed. The upper half fails for the unrestricted rule with $b=n^{-1/3}\log(en)$ and tails $\asymp|x|^{-1-\alpha}$, $\alpha<1$, refereed. For the Cauchy it fails too, by a factor of at least order $\sqrt{\log n}$ (Theorem 5 of attainment.md, refereed). For the normal it holds, by Theorem E. For the Cauchy and $b=n^{-1/3}\log^a(en)$ it holds exactly for $a>2$, and at $a=1$ the order is $n^{2/3}\sqrt{\log n}$ ([pilot-tail-upper.md](pilot-tail-upper.md), [refereed](../reviews/pilot-tail-referee.md)).
  With fixed cells in the tails and a core that grows slowly (Theorem D has one that does not depend on $f$), all three parts hold for $f\in H^s(\mathbb R)$, $s>1$, with monotone tails **and** $\mathbb E|X|^\delta<\infty$ for some $\delta>0$. Without the moment condition the count can fail for these cells. One last cell on each side that depends on the data repairs it. **Refereed**.
* **The two need different grids.** A grid with slightly more than $n^{1/3}$ cells per unit length is enough for the risk constant. The count needs at least order $n^2$ cells (section F, linear density). So a fast rule can have the oracle's risk without having its number of bins.

## C. Fluctuations

**Theorem C.** There is a universal constant $v>0$ (about $0.375\pm0.015$ by [simulation](local-model.md)) such that, if $f'\ne0$ almost everywhere on $\{f>0\}$ and a condition no stronger than (T) holds,
$$
\operatorname{Var}m\sim v\,n,\qquad \frac{m-\mathbb Em}{\sqrt n}\Rightarrow N(0,v).
$$
The density does not enter. The centering is $\mathbb Em$, not $\kappa I(f)n^{2/3}$.

| Part | Condition now | Status | Source |
|---|---|---|---|
| $cn\le\operatorname{Var}m\le Cn$ and CLT with its own standard deviation | linear | Refereed ([A](../reviews/variance-referee-a.md), [B](../reviews/variance-referee-b.md)), repairs reread | [variance-clt.md](variance-clt.md) |
| The limit $v$ | linear, uses mean-constant.md | Refereed, repairs reread | same |
| $v$, CLT and variance for general $f$, also with flat pieces | (C) of [variance-general.md](variance-general.md), covers all named densities above | Refereed ([A](../reviews/variance-general-referee-a.md), [B](../reviews/variance-general-referee-b.md)), repairs reread | same |
| The same, with regular heavy tails | (C) except in tails or one-sided poles with $a\le\lvert xf'\rvert/f\le b$, where no summability is needed | Refereed ([A](../reviews/variance-tails-referee-a.md), [B](../reviews/variance-tails-referee-b.md)), repairs reread | [variance-tails.md](variance-tails.md) |
| Lower half: $\liminf\operatorname{Var}m^\pm/n\ge v\,P\{f'\ne0\}$ | $f$ differentiable almost everywhere on $\{f>0\}$, for example every $f\in H^1(\mathbb R)$ or $H^1[0,1]$. No tail condition | Lean if $f$ is $C^2$ near almost every point with $f'\ne0$, [`variance_lower`](../lean/VarLower/Final.lean). Otherwise paper, [refereed](../reviews/variance-h1-referee.md), repairs reread | [variance-h1.md](variance-h1.md), Theorem 1 |
| Theorem C in $H^1[0,1]$ | $f'\ne0$ a.e. and condition (R) there, for example $f'$ Lipschitz with $\lvert\{\lvert f'\rvert\le s\}\rvert=O(s^a)$, $a>\frac12$ | [Refereed](../reviews/variance-h1-referee.md), repairs reread | [variance-h1.md](variance-h1.md) |
| Theorem C on $[0,1]$ | $f>0$ analytic and not uniform, or $f>0$ twice differentiable with $f''\ne0$ where $f'=0$ | Lean, `count_clt_analytic`, `count_clt_smooth` | [clt-lean.md](clt-lean.md) |
| Theorem C on $[0,1]$ | bounded, finitely many convex or concave pieces, constant on no interval | [Refereed](../reviews/variance-all-referee.md) | [variance-all.md](variance-all.md) |
| Every tame density on an interval, a half-line or the line. Poles and flat pieces allowed | definable in an o-minimal expansion of the real field. $P\{f'(X)\ne0\}$ scales $v$, and each flat piece adds a Rayleigh term to $m^+$ | **Lean**, [`normalLimit_tame`](../lean/TameBins/NormalAudit.lean). Written proofs refereed: [bounded $f$](../reviews/normal-limit-referee.md), repairs reread, [unbounded $f$](../reviews/unbounded-densities-referee.md) | [normal-limit.md](normal-limit.md), [unbounded-densities.md](unbounded-densities.md) |
| Theorem C in $H^1[0,1]$ | $f'\ne0$ almost everywhere, nothing else | **Open**, expected true | obstacle in section 9 there |
| Theorem C for every density under (T) | | **Open**, already for smooth staircases | |

## D. Remark: step densities

Here partitions are of the interval that carries $f$, with knots at its ends. If $f$ is a step density with $k$ pieces, then $m^-\le2k-1$ always, and $m^+$ has order $\sqrt n$. For the uniform density $m^+$ has the birthday law,
with $\mathbb Em^+\sim\sqrt{\pi n/2}$ and $\operatorname{Var}m^+\sim(2-\pi/2)n$.

Status: the bound, the law and both asymptotic formulas are in Lean, the moments for $k\ge2$ are written ([step-counts.md](step-counts.md)).

### The gap $m^+-m^-$

| Density | Result | Status | Source |
|---|---|---|---|
| Tame in the standard sense | $(m^+-m^-)/\sqrt n\Rightarrow\sum_k\sqrt{p_k}R_k$, one Rayleigh term for each flat piece of probability $p_k$ | Refereed: [light tails](../reviews/count-gap-referee.md), repairs not reread, [very heavy tails](../reviews/count-gap-tame-referee.md), [poles](../reviews/unbounded-gap-referee.md) | [count-gap.md](count-gap.md) |
| Positive, $C^2$ and strictly monotone on $[0,1]$ | the best histogram is unique with probability at least $1-Ce^{-cn^{1/6}}$ | Lean | [gap-smooth.md](gap-smooth.md) |
| Positive and $C^2$ on $[0,1]$, finitely many local extrema of finite order, strictly monotone between them | $\mathbb E(m^+-m^-)\le n^{1/2-\varepsilon}$ for some $\varepsilon>0$ and all large $n$ | Lean | same |
| Continuous on $(0,1)$ with $r$ turning points | at most $r$ free cuts, almost surely for every $n$ | Lean | [free-cuts.md](free-cuts.md) |
| $1+\kappa\cos(2\pi nx)$, $0<\kappa<\frac12$ | $(m^-,m^+)$ has the law of the uniform density | Lean | same |
| One $f\le3$ that equals a positive constant on no interval | $\mathbb E(m^+-m^-)\ge C\sqrt n$ for every $C$ and infinitely many $n$ | Lean | [notched-density.md](notched-density.md) |
| One $f\in C^\infty[0,1]$, close to $1$, constant on no interval | $(m^+-m^-)/\sqrt n\to\infty$ in probability along a sequence of $n$ | [Written](../reviews/free-cuts-theorem8.md), read once more | [free-cuts.md](free-cuts.md), Theorem 8 |

## E. Why a tail condition is needed

* $I(f)<\infty$ does not suffice, even for a smooth decreasing density. *Refereed* (general-densities.md, Proposition 4).
* Tails like $1/[x(\log x)^p]$ with $1<p<3/2$ give order $n^{1/p}$, and $p=3/2$ gives $n^{2/3}\log n$. *[Refereed](../reviews/heavy-tail-referee.md)* ([heavy-tail-counts.md](heavy-tail-counts.md)).
* For $f\in H^1(\mathbb R)$ the count is $o(n)$ in mean, with no universal rate. *Refereed*, same note.
* For everywhere positive $f\in H^1(\mathbb R)$ with strictly monotone tails, the exact order of $m^\pm$ for every $n$, and with it a necessary and sufficient
  condition for order $n^{2/3}$. *[Refereed](../reviews/tail-order-referee.md)* ([tail-order-criterion.md](tail-order-criterion.md)). For $m^+$ the unimodal result below also allows flat stretches.
* Under the simpler slope condition $|xf'(x)|\ge cf(x)$ in eventually monotone tails, order $n^{2/3}$ holds if and only if $I(f)<\infty$. *Refereed*, section 7 there.

**Unimodal densities, mode $x_0$.** *[Refereed](../reviews/tail-criterion-referee.md), repairs reread* ([tail-criterion.md](tail-criterion.md)). Jumps, flat pieces, poles at the mode and bounded support are allowed.

* (T) holds if and only if $\int f^{2/3}|x-x_0|^{-1/3}dx<\infty$. It suffices that $\mathbb E\bigl|\log|X-x_0|\bigr|^q<\infty$ for some $q>1/2$.
* If each tail, and each side of a pole, is convex or satisfies $|(x-x_0)f'|\ge cf$, then $I(f)<\infty$, (T), order $n^{2/3}$ and the limit $\kappa I(f)$ are all equivalent.
* Log-concave densities always satisfy (T), and $\mathbb Em^+\le Cn^{2/3}$ with one constant for all of them.
* The exact condition for the limit is weaker than (T), and the one for the order is weaker still. A smooth staircase with step masses $j^{-3/2}$ has order $n^{2/3}$,
  but almost surely $m^-/n^{2/3}\ge\kappa I(f)+c$ for all large $n$, for some $c>0$.
* For every unimodal $f$, $\liminf m^-/n^{2/3}\ge\kappa I(f)$ almost surely, also when $I(f)=\infty$.

## F. How exact must the minimizer be?

For $f=1/2+x$ let $m^\pm(\tau)$ be the extreme counts over fits with loss at most $L_*+\tau$. [*Refereed*](../reviews/tolerance-referee-a.md), repairs reread ([tolerance.md](tolerance.md)). The grid statement is [refereed](../reviews/tolerance-referee-b.md) too, repairs reread.

| Tolerance $\tau$ | $m^-(\tau)$ | $m^+(\tau)$ |
|---|---|---|
| $\le n^{-7/3}$ | $n^{2/3}$ | $n^{2/3}$ |
| $n^{-7/3}$ to $n^{-2/3}$ | $(n/\tau)^{1/5}$ | $n^{2/3}$ |
| $n^{-2/3}$ to $1$ | $\tau^{-1/2}$ | $n\sqrt\tau$ |

* The limit $\kappa I(f)$ holds uniformly for fits within $o(n^{-7/3})$ of the infimum, and fails at $cn^{-7/3}$ for every $c>0$.
* **General densities.** Under (T), let $P\{f(X)\le t\}=O(t^\beta)$ as $t\downarrow0$, $0<\beta<1$. Then the count limit and the Borel law hold uniformly for fits within $o(n^{-b})$ of the infimum, $b=\max\{\frac73,\frac13(1+\frac1\beta)\}$.
  So $o(n^{-7/3})$ suffices on bounded support and for the normal and the Cauchy. For tails $\asymp|x|^{-1-\alpha}$ the exponent is $\max\{\frac73,\frac13(2+\frac1\alpha)\}$, and for $\alpha<\frac15$ the second term is needed.
  [*Refereed*](../reviews/tolerance-extension-referee.md): correct, with minor wording repairs not yet made ([tolerance-extension.md](tolerance-extension.md)).
* **Contents follow from the count.** On bounded support, fits with excess loss $o(n^{-2/3})$ and $m/n^{2/3}\to\kappa I(f)>0$ have Borel contents. On the line this fails under (T) alone, for example for the Cauchy, because bins can move into the tails. The proof is in the referee's report (issues 1 and 2) and has not been read by a second person.
* On a uniform grid of $G$ cells the count has order $n^{4/15}G^{1/5}$ for $n^{1/3}\le G\le Cn^{3/4}$. If $G=o(n^2)$ the smallest count is $o(n^{2/3})$. The upper bound $Cn^{4/15}G^{1/5}$ holds for the smallest count up to $G=n^2$. The matching lower bound is in Lean on every grid, for every positive nonuniform $f\in H^1[0,1]$ ([`grid_count_full`](../lean/GridH1/FullCount.lean)). Also in [Lean](../lean/GridCounts/GridOrder.lean): $c\,n^{4/15}G^{1/5}\le\mathbb Em_G^-\le\mathbb Em_G^+\le C\,n^{4/15}G^{1/5}$ for large $n$, uniformly over $n^{1/3}\le G\le n^{3/4}$, and order $n^{7/20}$ for $G$ of order $n^{5/12}$. Also in Lean: for each $\delta>0$ some $c_\delta>0$ gives $\Pr\{m_G^-\ge c_\delta n^{4/15}G^{1/5}\}\ge1-\delta$ for large $n$. One $c$ with probability tending to one is refereed, not in Lean.
* **Grids, general densities.** Let $f\in H^1[0,1]$, not uniform, and a uniform grid with $G$ cells. [*Refereed*](../reviews/grid-law-referee.md): correct, repairs reread ([grid-law.md](grid-law.md)). For the normal density this includes the exact grid of the [paper draft](../note/histograms.tex), for the oracle and not for a pilot.
  * *Limit.* If $G/n^{1/3}\to\lambda\in(0,\infty)$ and $f>0$ almost everywhere, then almost surely $m_G^\pm/n^{1/3}\to\lambda\int\psi\bigl(\frac{f'^2}{\lambda^3f}\bigr)dx$, with one universal function $\psi$.
  * *Order.* If $\inf f>0$, then $m_G^\pm\asymp n^{4/15}G^{1/5}$ for $n^{1/3}\le G\le Cn^{3/4}$. The constant is of order $\int(f'^2/f)^{4/15}dx$ for $n^{1/3}\ll G\ll n^{3/4}$. With $G$ of order $n^{5/12}$ this is $n^{7/20}$, also for the normal density on a slowly growing interval.
  * *Zeros matter.* The lower bound always holds. If $f$ touches zero infinitely often, the count can be much larger, at least of order $n^{5/12}/\log n$ at $G\sim n^{5/12}$ in an example.
  * *Open.* For $n^{1/3}\ll G\le Cn^{3/4}$: $m_G^\pm/(n^{4/15}G^{1/5})\to c_*\int(f'^2/f)^{4/15}dx$ with $c_*$ universal, about 1. A single fitted curve predicts exact minimizers within about 5% ([data](../sim/gridlaw/pred.txt)).
* If $f$ is replaced by an estimate $g$ in the criterion, possibly data-dependent:
  * $g$ absolutely continuous with $\operatorname{ess\,sup}|g'-f'|\to0$ in probability gives the same limit for $m^\pm$. A jump of fixed size in $g$, however small, lowers the constant.
  * If only $\|g-f\|_2\to0$ is known, the **smallest** count can be $o(n^{2/3})$ for any rate slower than $1/n$. The **largest** count keeps the limit $\kappa I(f)$ as soon as $\|g-f\|_2=o_P(n^{-1/3})$.
  * $\|g-f\|_2=o_P(n^{-7/6})$ is enough for both. Between $n^{-7/6}$ and $1/n$ the smallest count is open.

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

* **In the first row the limit is still normal.** Only the constant is wrong. If $v\ne2-\frac\pi2\approx0.429$, the variance has no limit at all. This is likely, since simulations give $v\approx0.38$, but not proved. There is a $C^\infty$ density, not monotone, with two normal limits whose variances differ, whatever $v$ is (`twoVariances`, proved in Lean: [variance-constant.md](variance-constant.md)). Whether some $f\in H^1[0,1]$ that is constant on no interval has a limit that is not normal, is open.
* **The loss, the count, the contents and the threshold $n^{1/3}$ on $[0,1]$ have no such counterexample.** They hold for every density in $H^1[0,1]$, Cantor sets or not. The mean is of order $n^{2/3}$, and what a Cantor set does to the count is of smaller order.

## Where the written proofs are

| Topic | Notes |
|:--|:--|
| Count and contents, one condition for all tails | [limit theorem](limit-theorem.md), [mean](mean-constant.md), [Borel law](borel-law.md), [in the form used by Lean](sharp-count-lean.md), [almost surely](almost-sure-lean.md) |
| Orders under tails | [general densities](general-densities.md), [heavy tails](heavy-tail-counts.md), [when the order is $n^{2/3}$](tail-criterion.md) |
| Tame densities | [one formula](one-formula.md), [contents](contents-tame.md), [almost surely](tame-almost-sure.md) |
| Normal limit | [linear densities](variance-clt.md), [smooth](clt-lean.md), [tame](normal-limit.md), [poles](unbounded-densities.md), [no limit](variance-constant.md) |
| Ties | [gap](count-gap.md), [free cuts](free-cuts.md), [uniqueness](unique.md), [ties](ties.md), [poles](unique-poles.md) |
| Grids | [grid law](grid-law.md), [all grids](count-upper-gap.md), [ratio one](ratio-one-general.md), [index of the rest](grid-count-conjecture.md) |
