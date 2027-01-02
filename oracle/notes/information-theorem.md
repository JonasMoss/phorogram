# The information threshold for empirical histograms

Source for the entry on [how much freedom hindsight needs](../entries/freedom.md#1-nats), from [issue 8](https://github.com/JonasMoss/phorogram/issues/8). [Lean verifies Theorem 1 and the budget equivalence](information-lean.md) using moments for the converse and partial grid search for achievability. See [the Lean geometry results](haar-risk-lean.md) for the tree proposition and exact scope of verification. The grid and unrestricted risk limits are inputs from the project. The constants below are pointwise, with no uniformity over a Sobolev ball.

## 1. The theorem

Fix a nonconstant density $f\in H^1[0,1]$, let $X=X_1^n$ be iid from f and put
$$
m=n^{1/3},\quad J=\int_0^1(f|f'|)^{2/3},\quad
K=3/(2\sqrt[3]6),\quad H=K E|Z|^{4/3},\quad Z\sim N(0,1).
$$
Here $J>0$ by absolute continuity applied to $f^2$. For a finite interval partition P with positive lengths, use half-open bins (include 1 in the last bin), heights $P_n(I)/|I|$ and loss $L=\|\widehat H_P-f\|_2^2$. Selection is measurable and may use the truth and independent randomness. Information is in nats and only the partition is charged, not the empirical heights.

**Theorem 1 (partition information).** Define the asymptotic risk under an information budget by
$$
D_f(r)=\inf_{\{\widehat P_n\}}
\left\{\limsup_n m^2 E_f L:
\limsup_n I_f(X;\widehat P_n)/m\le r\right\}.
$$
The infimum is over sequences, with f fixed. Let $D_f^{\rm menu}(r)$ use instead deterministic menus $\mathcal P_n$ with $\limsup m^{-1}\log|\mathcal P_n|\le r$ and arbitrary selection within each menu. Then

* **Zero rate.** $D_f(0)=D_f^{\rm menu}(0)=KJ$. In fact for every $\epsilon>0$, $I_f(X;\widehat P_n)=o(m)$ implies $P_f(m^2L<KJ-\epsilon)\to0$.
* **Any positive rate.** For every $r>0$,
  $$CJ<D_f(r)\le D_f^{\rm menu}(r)<KJ.$$
* **Endpoints.** Both functions are nonincreasing, right-continuous at zero and tend to $CJ$ as $r\to\infty$, where C is the unrestricted samplewise Brownian constant. For every $\omega_n\to\infty$ one can attain $CJ$ with $\log|\mathcal P_n|\le m\omega_n$ eventually.

In particular, for any nonnegative budget sequence $b_n$, a fixed strict improvement in **limsup expected scaled loss** under $I_f(X;\widehat P_n)\le b_n$ eventually is possible **if and only if** $\liminf b_n/m>0$. The same holds for a log menu budget. A positive rate need only give a small improvement. The [finite-rate theorem](finite-rate-gap.md) proves $D_f(r)-CJ\ge c_f/(1+r)^5$ with $c_f>0$. For small rates the gain is much larger than the construction below gives: [in Lean](small-rate.md), $KJ-D_f(r)\sim\sqrt{\frac89KJ_1r}$ with $J_1=\int f^{5/3}|f'|^{2/3}$, for both curves. Attaining $CJ$ is possible **if and only if** $b_n/m\to\infty$ for either budget.

The menu condition implies the information condition by entropy. The converse is not assumed. For a deterministic discrete selector mutual information equals output entropy. With randomization it can be smaller. An exact continuous knot can carry infinite information. The theorem is about statistical dependence under f, not runtime, floating-point storage or how many real parameters appear. For the uniform law the one-bin fit has zero loss at every n and there is no strict improvement.

## 2. Common proof principle

**Lemma (information cost of selection).** Suppose $m^2 L\ge S_n(X,Y)$ almost surely, with bounded measurable S. For every fixed y suppose changing one observation changes S by at most $c/m^2$. Write $a_n=\inf_y E_X S_n(X,y)$. Then
$$
m^2 E L\ge a_n-c\sqrt{I(X;Y)/(2m)},\qquad
P(m^2 L\le a_n-u)\le
\frac{c^2(I(X;Y)+\log 2)}{2m u^2}\quad(u>0).
$$
The first inequality is known ([Xu and Raginsky 2017](https://arxiv.org/abs/1705.07809), Lemma 1, after [Russo and Zou](https://arxiv.org/abs/1511.05219)). It follows from the bounded differences exponential moment and the variational entropy inequality as detailed in [the proof notes](geometry-information.md#information-inequality). For the second, consider the event $S_n\le a_n-u$. Under the product of the marginals its probability q is at most $\exp(-2mu^2/c^2)$ by McDiarmid. If p is its joint probability, binary data processing gives $I\ge p\log(1/q)-\log 2$. This argument also works conditionally on independent side information with uniform constants and a common lower bound, averaging the resulting inequalities.

Two applications differ in the object Y and the score. In both, for any fixed $\epsilon>0$ one fixes cutoffs giving $a_n\ge B-\epsilon/2$ eventually, where B is the benchmark. Thus even success with probability bounded away from zero at $B-\epsilon$ costs order m information. Constants in this quantitative claim depend on f and the gap.

### Application to Theorem 1

Use $Y=\widehat P_n$. Clip each cell's mean scaled squared loss at M **before** multiplying by its length and summing. Then $c=4\sqrt M$, independent of the number and lengths of bins, and
$$
\lim_{M\to\infty}\liminf_n a_n(M)\ge KJ.
$$
See [the small-cell proof](geometry-information.md#arbitrary-partitions), including cells with bounded expected count. In particular $D_f(r)\ge\liminf_n a_n(M)-\sqrt{8Mr}$ for every fixed M. First send r down to zero, then M to infinity. This proves the lower endpoint and continuity once the zero-rate upper bound below is included.

## 3. Achievability for any positive rate

There is a simple separation between **pruning** and **moving a cut**. To beat K one can use only pruning.

Write $A=f'^2$. On each cell of a finite dyadic macro-partition choose a positive rational rescaled width t and divide the cell into equal blocks with count nearest to $m|I|/t$ (at least one). Designate some macro-cells active. In each active block independently allow leaving it whole or splitting at its midpoint. The menu contains all combinations. If E is the active region, its limiting log size divided by m is
$$
(\log 2)\int_E 1/t.
$$
The limit of scaled expected samplewise minimum loss is
$$
\int_0^1\left\{\frac f t+\frac{At^2}{12}
-\mathbf1_E\frac1t E[(At^3/16-f Z^2)_+]\right\}dx. \tag{1}
$$
Indeed the midpoint saves scaled squared bias $At^3/16$ in units of n times block loss, and adds the squared centered empirical Haar contrast. The CLT and uniform integrability argument in [the two-location calculation](geometry-information.md#an-adaptive-construction-with-two-possible-locations) applies with one contrast. Blocks need not be independent.

With no active cells the pointwise optimal width is $t_0=(6f/A)^{1/3}$ where $Af>0$, giving $K(Af^2)^{1/3}$. Use infinite width where $A=0$, with the integrand interpreted by limits. The derivative vanishes a.e. on the zero set of f. For positive r, choose a positive-measure subset E of $\{Af>0\}$ where $t_0$ is bounded above and away from zero, small enough that $(\log 2)\int_E 1/t_0<r$. Such a set exists by nonatomicity. On E the saving in (1) is strictly positive since $At_0^3/16=3f/8$.

For precision, first truncate $t_0$ to $[1/B,B]$, leaving it unchanged on E. The extra inactive cost is bounded in integral by $\int A/(12B^2)+1/B$. Now approximate the bounded width and the indicator of E simultaneously by rational dyadic step widths and dyadic sets, using dyadic averages and thresholding at 1/2. Dominated convergence applies to both cost and rate, with cost bounded by a constant times $A+f$. The strict gain and budget slack survive for a fixed finite design. Taking E empty and the truncation error to zero proves the zero-rate upper bound in the definition. A diagonal sequence of single partitions attains it. The budget-sequence claim follows by taking a smaller positive rate, or by applying the lower bound along a subsequence with vanishing rate.

**Feasible versions.** These schedules need not be supplied by f. Enumerate the countable rational designs, include a default one-bin fit and take the union of those among the first n designs whose actual log menu size is at most $r'm$, for $0<r'<r$. This costs at most $r'm+\log(n+1)$. Every fixed design with limiting cost below $r'$ eventually enters. The same argument using only inactive designs costs $O(\log n)$. Select the closest histogram to a common pilot g satisfying $m^2 E\|g-f\|^2\to0$. The triangle inequality bounds root risk by the menu oracle root risk plus twice the pilot root error. This gives one rule per rate working pointwise under the pilot condition. It does not claim uniform separation or computational optimality.

### Large budgets

Use [the project's grid risk limits](grid-general.md#1-results). On a G-cell grid there are exactly $2^{G-1}$ partitions. Taking $G=1+\lfloor m\omega_n/\log 2\rfloor$ gives the last assertion by the fine-grid theorem. For fixed $\lambda>0$, taking $G=1+\lfloor\lambda m\rfloor$ gives
$$D_f^{\rm menu}(\lambda\log 2)\le R_f(\lambda).$$
Here $R_f(\lambda)$ is the project's critical-grid limit. It tends to $CJ$ as $\lambda\to\infty$ by diagonalization. Otherwise take a sequence $\lambda_k\to\infty$ violating convergence and sufficiently large increasing $n_k$ to approximate each critical limit to $1/k$. The resulting grids have $G_k/n_k^{1/3}\to\infty$, contradicting the fine-grid limit. The unrestricted oracle supplies the matching lower bound. Fixed-grid excess alone cannot rule out attaining $CJ$ by a different finite-rate code.

## 4. A different charge for trees

**Proposition 2 (geometry information).** Let T be a measurable binary interval hierarchy with both child fractions at least a fixed $\eta>0$. Complete any finite tree by bisection. Allow the full sample and f to retain or discard each empirical Haar contrast independently, with the constant retained. This includes every pruned empirical histogram. If for each fixed $0<a<b$ the list of split intervals and locations on $a\le m|I|\le b$ carries $o(m)$ mutual information with X, then for every $\epsilon>0$
$$
P(m^2 L<HJ-\epsilon)\to0,\qquad \liminf m^2 E L\ge HJ.
$$
In particular $I(X;T)=o(m)$ suffices. For the proof use the lemma with Y equal to this list and score the clipped sum of coefficientwise minima. The [balanced tree argument](translated-haar.md) proves the needed deterministic expectation lower bound by telescoping a cubic continued along its tangent. Take $a<\eta b$ when using that argument. The finite-band bound on path depth makes the change from one observation $O(m^{-2})$. Thus a strict improvement forces order m information in **some fixed band**, even if all other scales are free.

This proposition is a second application of the lemma. It does not follow by bounding the information of the final partition by that of T. The pruning decisions may encode much more.

* **Haar.** Fixed dyadic trees and arbitrary prunings obey the H bound. The value $H\approx0.68586$ is a lower bound, not an identified optimum.
* **Kakutani.** Prescribed longest-interval refinement with fixed fraction $\alpha\in(0,1)$ is a pruning of a fixed balanced hierarchy. Tie order and stopping may be sample-dependent so long as the split at each node is prescribed. Selecting from $\exp(o(m))$ such hierarchies works with a common balance bound. Independently randomized balanced hierarchies also qualify. Unrestricted random fractions approaching 0 or 1 are outside this proof.
* **Translated Haar.** One common origin chosen from the entire continuum also obeys H. Here use the separate [net argument](translated-haar.md#concentration-on-a-band) on full interior nodes, since exact origin information may be infinite. It is in Lean ([`translated_haar`](../lean/HaarRisk/TranslatedHaar.lean)). This does not cover averaging fitted outputs.
* **Local adaptive refinement.** [The two-location construction](geometry-information.md#an-adaptive-construction-with-two-possible-locations) allows 40% or 60% within each block and free pruning. For each fixed nonconstant f a sufficiently large fixed budget in the schedule construction gives limsup below $HJ$. The analytic multiplier before width truncation is about 0.675621. The [certificate](../sim/haar_adaptive/certificate.py) checks $C_2<0.678<0.682<H$. This establishes order m sufficiency for beating H. It does not establish a threshold at every positive geometry rate, or analyze indefinite longest-first adaptive refinement.

## 5. What is left

1. Check the estimated-pilot implementation separately from the Lean oracle theorem. The verified converse uses fourth moments in place of a CLT.
2. Characterize growing dictionaries beyond the [verified rational family](dictionary-gap.md#growing-rational-dictionaries). The one-level joint empirical 40–60 result is verified.
3. Determine the positive-rate profile beyond its [first order at small rates](small-rate.md) and sharpen the [verified high-rate bounds](high-information.md) to a leading constant. Separate menu size, mutual information and number of occupied bins.
4. Extend the [paired recursive comparison](recursive-haar.md) across sample sizes. Keep the [linear experiment](../sim/haar_adaptive/paired.csv) separate from a general pilot benchmark. See the [comparison with earlier work](small-rate.md#6-earlier-work) for the information bounds. Check the [literature leads](translated-haar.md#earlier-work-to-compare) before claiming priority.
