# Pseudo-regular histograms at the critical number of runs

**[Read the consolidated paper](../note/pseudo-regular.pdf)** · [LaTeX source](../note/pseudo-regular.tex) · [Proof index](../lean/PseudoRegular/Plan.md) · [Fit a sample](../sim/pseudo_regular/practical/README.md)

The paper is the starting point. This note keeps the critical-curve proofs,
alternative arguments and early block experiments. The section numbers
in the table refer to the paper. Each numbered section starts on its
own page.

| Paper | Question | Technical companions |
|---|---|---|
| §§1–3 | When does seeing the sample help? | [Regular runs](regular-runs.md), [sharp threshold](../lean/PseudoRegular/Critical.lean) |
| §§4–5 | What is the limiting curve and where do changes occur? | §§1–4 and §8 below, [interval placement](../lean/PseudoRegular/StageF.lean) |
| §6 | Why is the first saving logarithmically enhanced? | [Count search](pseudo-menu.md), [moving windows](pseudo-window.md), [small-budget paper](../note/pseudo-small.pdf) |
| §§7–9 | What determines the fifth power and the strict improvement? | [Thinning proof](../note/pseudo-constant.pdf), [placement and zeros](../note/pseudo-placement.pdf), [Stage H](../lean/PseudoRegular/StageH.lean) |
| §§10–11 | What does fixing boundaries cost? How large is the gain? | [Compulsory regions](pseudo-boundaries.md), [numerical coefficient](pseudo-ratio.md) |
| §§12–14 | How do pilots, grids and prices relate? | [Simultaneous attainment](../lean/PseudoRegular/StageE.lean), Proposition 8 in the paper, [quadratic search](../sim/pseudo_regular/practical/estimator.py) |
| §§15–18 | Which estimator was tested? | [Original comparison](../sim/pseudo_regular/practical/RESULTS.md), [fresh follow-up](../sim/pseudo_regular/practical/FOLLOWUP.md), [replication](../sim/pseudo_regular/README.md) |

Theorems 1–7 summarize verified results. Proposition 8 is an argument on
paper for grids with $G_n/n^{1/3}\to\infty$ and a pilot of mean squared
$L^2$ error $o(n^{-2/3})$. The bounded implementation is a separate
finite-sample procedure. The older block search in §5 below remains
useful for the history of the construction.

## 1. A budget for changes of width

For finite interval partitions $P$ of $[0,1]$ with positive widths $h_i$ put
$$
 r(P)=1+\sum_{i=2}^{|P|}1_{\{h_i\ne h_{i-1}\}}.
$$
One run buys any number of equal bins. An equivalent representation is a list of regions, each specified by its endpoints and a positive integer giving the number of equal bins inside. Adjacent equal spacings can be combined. A run may consist of a single bin. We charge empty bins by the same rule as occupied bins. There is no minimum width.

[Fixing the region boundaries](pseudo-boundaries.md) leaves only the counts to choose. The resulting mass constraints impose a variance cost. The companion experiment compares these fits with coarse blocks, freely placed runs and a cap on individual bins using one pilot and one grid.

Let $X_i$ be iid from a fixed nonconstant density $f\in H^1[0,1]$, $T=n^{1/3}$, $a=|f'|$, $b=f$, $J=\int(ab)^{2/3}$, $K=3/(2\,6^{1/3})$. Use the usual empirical heights on half-open cells, closing the final right endpoint. Write $L(P)=\|H_P-f\|_2^2$.

**Oracle theorem (verified in Lean).** For fixed $\rho>0$, $k_n/T\to\rho$, the scaled expected samplewise oracle loss has a limit
$$
 T^2 E\inf_{r(P)\le k_n}L(P)\ \longrightarrow\
 G_f(\rho)=\sup_{t\ge0}\left\{\int_0^1 (ab)^{2/3} U(t/b)\,dx-\rho t\right\}.
$$
Use zero on $\{ab=0\}$. The universal function $U$ is defined below. The curve is convex, nonincreasing and continuous on $(0,\infty)$. It satisfies
$$
 G_f(0+)=KJ,\qquad G_f(\rho)<KJ\ \ (\rho>0),\qquad
 G_f(+\infty)=CJ,
$$
where $C$ is the project's unrestricted Brownian constant. The left endpoint concerns **diverging** sublinear run budgets, not one run. For one run the constant is $K\|f'\|_2^{2/3}$. Section 5 gives an estimator attaining $G_f(\rho)$ when $k_n=\max(1,\lfloor\rho T\rfloor)$.

The stronger conclusion is convergence in $L^1$ of the scaled random oracle loss itself. Every integer sequence with the stated limiting ratio is allowed. The [quantitative saving](../lean/PseudoRegular/RunCurve.lean) is at least $c_f\min(\rho,1)$ for some $c_f>0$ when $f$ is nonconstant. For $k_n/T\to\infty$, the [supercritical theorem](../lean/PseudoRegular/RunSuper.lean) gives $CJ$ in $L^1$ and almost surely along nested iid samples. Lean uses half-open bins throughout, which agrees almost surely with closing the last endpoint under a density.

The price here is attached to **true integrated error** for the oracle duality. Penalizing the empirical training score by changes of width alone is unsafe. For example, use three one-bin regions to isolate one interior observation in width $\epsilon$. The increase in $n\int H^2$ diverges like $1/(n\epsilon)$ for fixed data, and log likelihood also diverges. No fixed price per run repairs this.

## 2. The Brownian problem

For standard Brownian motion $W$ on $[0,H]$, define
$$
 D_{a,b}(P)=\sum_{I\in P}\left(\frac{a^2|I|^3}{12}
                          +b\frac{W(I)^2}{|I|}\right),\quad
 F_H(a,b,t)=E\inf_P\{D_{a,b}(P)+t r(P)\}.
$$
Here $W(I)$ denotes the increment. Infima are measurable by countable approximation. With fixed run counts, approximate region boundaries by rational fractions of $H$ and retain exact equal subdivisions. This can only decrease the charged number relative to the representation. The same argument applies in the sample, moving boundaries slightly left before approximation to preserve count assignments, as in [regular runs](regular-runs.md).

Put $U(t)=\inf_{H>0}F_H(1,1,t)/H$. Concatenation gives subadditivity, and the one-bin cost bounds remainders of bounded length. Thus the infimum is the limit as $H\to\infty$. Changing length by the factor $(a^2/b)^{1/3}$ gives
$$
 \lim_{H\to\infty} F_H(a,b,t)/H=(ab)^{2/3}U(t/b)
$$
for $a,b>0$. If $a=0$ use one bin, and if $b=0$ use arbitrarily many equal bins. The limits are zero. A regular spacing gives $U(t)\le K$ for every finite $t$, and $U(0)=C$. Infima of affine costs in expectation over finite grids suffice (use nested factorial grids and dominate by one bin). Hence $U$ is concave, increasing in the weak sense and right-continuous at zero. In particular no differentiability assumption about prices enters the argument.

The formal proof uses a single standard Brownian path on $[0,1]$. A bin of normalized width $h$ has physical width $Hh$ and increment $\sqrt H\,\Delta W$, so the noise term is $b(\Delta W)^2/h$. [PathLimit](../lean/PseudoRegular/PathLimit.lean) proves convergence of the grid optimum for every continuous path along meshes $1/(n+1)!$ in normalized coordinates. [RunFine](../lean/PseudoRegular/RunFine.lean) also gives the mean limit per unit length for arbitrary grids whose physical mesh tends to zero and whose physical length tends to infinity.

## 3. Lower bound by cutting into blocks

### Verified comparison

Write $A_f(t)=\int_0^1(f|f'|)^{2/3}U(t/f)$. For every fixed $t\ge0$, [Stage D](../lean/PseudoRegular/StageD.lean) proves
$$
 T^{-1}\inf_P\{nL(P)+t r(P)\}\longrightarrow A_f(t)\qquad\text{in } L^1.
$$
The [block limit](../lean/PseudoRegular/RunAverage.lean) first holds on a fixed finite mesh. The key to applying it to unrestricted partitions is to keep a whole equal subdivision in a single transition. Moving individual knots independently could charge a new run at every bin.

Within each block, start from an interior knot $s$. Find the first interior knot at least a small distance ahead, then follow the bin ending there through its equal-width successors until a change or the last interior knot. The resulting step has a short initial gap followed by a regular stretch. The [three cases](../lean/PseudoRegular/RunStep.lean) are as follows.

* If the stretch is short, merge the entire step into one bin. Projection bounds the noise, and the added bias is controlled by the local derivative energy.
* If the stretch is long and its cells sufficiently wide, keep its count. Move the two region endpoints onto the coarse grid, absorbing the gap on the left.
* For a long stretch of fine cells, [pool](../lean/PseudoRegular/RunPool.lean) consecutive cells. Round each target grouping point up to the next original knot. Its displacement is at most one original cell width. Projecting onto these groups lowers the noise contribution. The grouped widths control the added bias.

After this operation the retained counts have a deterministic finite bound $M$ for the chosen tolerances. Refining each coarse grid interval by $M!$ realizes every required equal subdivision. Three successive [oscillation estimates](../lean/PseudoRegular/RunParams.lean) control the empirical errors from moving the endpoints. The estimates hold uniformly over the input partitions. Each step ends at a run start or the last interior knot. Including the two boundary repairs, the [summed comparison](../lean/PseudoRegular/RunSum.lean) allows six extra run charges per block. Their cost per unit length vanishes as the scaled block length grows. All auxiliary width thresholds belong to this comparison. The original optimization allows arbitrarily narrow cells.

### Alternative compactness argument on paper

Fix $t>0$ and divide the sample domain into $N=\lceil T/H\rceil$ equal blocks of scaled length $H_n=T/N$. In each block retain entire bins of a competing partition. On the two uncovered ends charge only the population bias on each piece separately, using its own population mean. If no entire bin remains, at most two pieces cover that block. Ignore the noise on these pieces. Price the runs of the retained sequence only, assigning zero for an empty sequence. Minimize this relaxed cost locally, in units of $nL$. Write $B_{n,J}$ for the value on block $J$. Use arbitrary nonnegative gap lengths, including zero. Across all blocks a given original run is counted at most once plus the number of block boundaries inside that run. Thus pathwise
$$
 nL(P)+t r(P)\ge\sum_J B_{n,J}-tN .
$$
For measurability the same rational approximation works with free ends. At a fixed block boundary there is almost surely no observation. The population terms are continuous at zero gap length.

At a Lebesgue point $x$ of $f'$ and $(f')^2$ with $a(x)b(x)>0$, the liminf of the expected value on the block containing $x$ is at least the analogous relaxed Brownian expectation $B_H(a,b,t)$. Here the two gaps pay $a^2 l^3/12$ each. We give details because a bound on runs does not bound the number of cells.

* Map the block linearly to $[0,H]$. The density after subtracting its left value and multiplying by $T$ converges uniformly there to $y f'(x)$ by absolute continuity and differentiation, with the factor $H_n/H\to1$. Consequently the total error in replacing all scaled bias terms by cubic ones tends uniformly to zero, by $L^2$ contraction of projection residuals.
* The centered count primitive from the block left end divided by $T$ converges to $\sqrt b W$ in distribution with continuous limit. For example, the empirical process strong approximation gives error $O_P(\log n/T)$ in these units. Probability time converges uniformly to $by$, and the global bridge correction on a fixed block is $o_P(1)$. Work along a representation with uniform convergence, using either endpoint convention since jumps are $1/T$. The noise on a cell is exactly the squared increment divided by its scaled length.
* Along any bounded-cost subsequence the number of runs is bounded by the price. Extract convergent endpoints, fixed run number, and for each run a fixed count or a count tending to infinity. A positive limiting length with diverging count is impossible. Indeed group its equal cells to approximate every fixed finite subdivision of any strictly interior rational subinterval, dropping incomplete ends. Grouping lowers noise by Cauchy–Schwarz. Thus the limiting path would have bounded sums of squared increments divided by lengths on every dyadic subdivision there. Almost surely these sums diverge on every such rational interval by Brownian quadratic variation. This argument holds simultaneously for the selected intervals.
* Delete zero-length runs. All positive runs now have fixed counts and their costs converge. The limiting price can only drop. This proves the liminf by Fatou. At $ab=0$ use nonnegativity directly.

To compare the relaxed and full Brownian problems, extend the domain by one unit at both ends with independent increments. Keep the complete bins and fill each gap of length $g$ plus its extra unit with $\lfloor g+1\rfloor$ equal bins, of lengths in $[1,2]$. For an empty sequence use the two gaps meeting at the chosen split. At most two runs are added. The expected maximum squared Brownian increment over distances at most two on the extended domain is $O(\log(H+2))$ by reflection on overlapping windows. Calling that maximum $Z$, the extra cost on one side after subtracting its gap charge is at most
$$
 C(a^2+bZ)(g+1)-a^2g^3/12+t .
$$
Its supremum over $g\ge0$ has expectation $O_{a,b,t}(1+\log^{3/2}(H+2))$ for fixed $a>0$ by the same Gaussian tail bound. This works even for a selected gap. Hence $\liminf B_H/H$ is at least the full limiting cost per length. Integrate the block liminf in $x$ using Fatou, divide by $H$ (as $H_n\to H$), then let $H\to\infty$ using Fatou again. The charge $t/H$ vanishes. This proves the priced lower bound. Subtract $t k_n/T$ and take the supremum over positive $t$ for the budget lower bound. Right continuity covers zero.


## 4. Why a hard budget gives the displayed dual

### Verified argument by finite differences

The [integrated price](../lean/PseudoRegular/RunDeriv.lean) is differentiable at every positive price. Indeed the concave function $U$ has at most countably many corners. For fixed $t>0$, a corner at $t/f(x)$ puts $x$ on one of countably many level sets of $f$, on which $f'$ vanishes almost everywhere. A chord bound justifies integration of the derivative.

At a positive maximizer $t_*$ of $A_f(t)-\rho t$, the derivative is $\rho$. Choose a common grid for $t_*$ and $t_*\pm h$. A [policy](../lean/PseudoRegular/RunPolicy.lean) attaining the grid optimum at $t_*$ pays for $R$ transitions, including restarts across blocks. Its actual number of runs is at most $R$. Writing $S(t)$ for the grid optimum in units of $nL$, the same policy at the other two prices implies
$$
 \frac{S(t_*+h)-S(t_*)}{hT}\le\frac RT\le
 \frac{S(t_*)-S(t_*-h)}{hT}.
$$
[Concentration](../lean/PseudoRegular/RunTwoSide.lean) makes these secants close to those of $A_f$ on sufficiently fine, long grids. If the maximizer is zero, compare a policy at a nearby positive price to the zero-price optimum. Taking a slightly smaller ratio first gives slack for arbitrary caps with $k_n/T\to\rho$. The upper tail beyond any fixed tolerance has probability $O(n^{-2})$. Weak duality at a maximizing price gives the matching lower bound in mean. Together these prove $L^1$ convergence.

### Alternative mixture argument on paper

Use an integer block length $H$ and $M$ equal elementary cells per block. In the limiting experiment let $x$ be uniform on $[0,1]$ and let $z$ be the vector of $M$ successive increments of $\sqrt{f(x)}W$, conditionally on $x$. An action is any coarsening of those cells. A policy chooses the action from $(x,z)$, with independent randomization allowed. Record its pair
$$
 (q,d)=(E r/H,\ E D_{a(x),b(x)}/H).
$$
The second coordinate uses $z$ directly in the noise term. Charge a fresh run at each block start. For fixed $H,M$ these pairs form a convex set. Along $H=j!, M=(j!)^2$ the sets are nested by repeating the smaller blocks and keeping the earlier cuts on the refined mesh, charging redundant restarts if needed. More precisely use the upward closure in both coordinates, since merging runs may reduce the charge. Let $\mathcal A$ be the closed union of these upward closures (take closure after union).

At every $t\ge0$,
$$
 \inf_{\mathcal A}(d+tq)=\int(ab)^{2/3}U(t/b).
$$
Indeed each finite minimum is the integral of the pointwise expected priced grid optimum divided by $H$, by finite measurable choice. At every fixed integer length all rational subdivisions eventually fit into the factorial sequence, by tiling, so the decreasing pointwise limit is the unrestricted per-length infimum from Section 2. The one-unit single-bin design dominates by $a^2/12+b+t$, integrable even for $H^1$. This proves the identity.

The lower boundary $g(\rho)=\inf\{d:(\rho,d)\in\mathcal A\}$ is finite for every $\rho>0$ by using long blocks with one regular run. It is convex, continuous and nonincreasing there. A supporting line of slope $-t\le0$ at $\rho$ gives exactly $g(\rho)=G_f(\rho)$. In particular, given any tolerance, some fixed finite block policy has $q<\rho$ and $d<G_f(\rho)+\epsilon$ by first using continuity slightly to the left. There is no need to choose a derivative at a corner.

**Transfer of a fixed policy.** Approximate its action regions in $(x,z,\text{random seed})$ by finite unions of rectangles whose boundaries have probability zero under the limiting joint law. Such rectangles generate the Borel sets by choosing dense endpoints avoiding marginal atoms. Resolve overlaps in a fixed order. This approximation costs arbitrarily little in both means by integrability of the maximum over the finite actions. Keep strict slack. The numerical endpoints can avoid zero atoms even if $f$ vanishes on sets of positive length.

Use $N=\lceil T/H\rceil$ blocks, applying that policy to the block centre and its centered elementary increments, with an independent seed per block. This is an oracle comparator. At almost every $x$ the elementary vector converges by the local CLT of Section 3 (to zero if $b=0$). At two distinct typical points the blocks eventually differ and the joint limit is independent, by the multinomial CLT with vanishing cross covariances. Hence the charged count divided by $T$ converges in mean square to $q$ by integrating over one and two locations. The expected scaled loss tends to $d$. For detail, noise is bounded by that on the full elementary grid by projection. Each block noise has bounded second moment for fixed $H,M$ by binomial fourth moments. Block bias divided by scaled block length is bounded by $C H^2$ times the block average of $(f')^2$ by Poincaré. These averages converge in $L^1$ and are uniformly integrable. These bounds justify integration and show that replacing the policy on the vanishing overflow event by one bin per block costs $o(1)$ on the scaled risk. There is room since $1/H\le q<\rho$. This proves the hard-budget upper bound and also shows that it suffices to optimize over the block grids with **restarts charged**.

**Endpoints.** The zero-price identity gives $G_f(+\infty)=CJ$ by taking finite policies arbitrarily close to that infimum. The strict upper bound for each positive $\rho$ follows from the pair construction in [regular runs](regular-runs.md). For the other endpoint suppose $G_f(0+)<KJ$. Choose fixed $\rho_j\downarrow0$ and then increasing sample sizes $n_j$ large enough that the oracle with $\lfloor\rho_j n_j^{1/3}\rfloor$ runs stays below $KJ$ by a fixed amount on the scaled risk, with at least $j$ runs. This contradicts the diverging sublinear result of that note along the subsequence. In particular $U(+\infty)=K$ by the integral formula and monotone convergence, since $J>0$.

## 5. A rule using only the observations

### Verified attainment for every positive run cap

Let $O_{n,k}=\inf_{r(P)\le k}L(P)$. There is one measurable family $\widehat P_{n,k}$, independent of $f$, such that $r(\widehat P_{n,k})\le k$ and for every $H^1$ density
$$
 n^{2/3} E_f\!\left[\sup_{k\ge1}\{L(\widehat P_{n,k})-O_{n,k}\}\right]\longrightarrow0.
$$
The supremum runs over all positive integers **on the same sample**. Consequently, even a measurable cap chosen using those observations has vanishing scaled expected excess against the oracle at that realized cap. This comparison does not select the cap itself.

1. Cross-validate the [continuous linear spline pilot](../lean/GeneralPilot/Spline.lean) on dyadic meshes with at most $n^{1/3}$ cells. Use the same selected pilot $p_n$ at every cap.
2. For positive $n,k$, choose a partition with at most $k$ runs whose empirical histogram has squared distance to $p_n$ within $\tau_n=n^{-3}$ of the infimum. Use the full sample for its heights. The [countable selector](../lean/PseudoRegular/Measurable.lean) chooses the first qualifying rational partition in an enumeration. Rational approximation preserves the infimum over real partitions.

For any $\eta>0$, the [pathwise comparison](../lean/PseudoRegular/RunFit.lean) gives, simultaneously for every $k\ge1$,
$$
 0\le L(\widehat P_{n,k})-O_{n,k}
 \le \eta O_{n,1}+
 4(1+1/\eta)\bigl(2\|p_n-f\|_2^2+\tau_n/2\bigr).
$$
Indeed the one-run class is feasible at every positive cap. Its expected scaled oracle loss has a finite limit by Stage B. The scaled mean squared pilot error tends to zero. Take the supremum, integrate, let $n$ grow, then send $\eta$ to zero. [Stage E](../lean/PseudoRegular/StageE.lean) transfers the fixed, growing subcritical, critical and supercritical oracle limits to the fitted rule in $L^1$ and in mean. In particular, every deterministic sequence with $k_n/T\to\rho>0$ attains $G_f(\rho)$.

The measurable selection proof uses the infimum over a countable class. It gives no finite stopping criterion or computational complexity bound.

### Alternative finite block search on paper

Here is one way to attain the same constant without knowing $f$. It is designed for the proof. The number of elementary cells must eventually be large compared to the scaled block length for numerical accuracy.

1. Hold out the final $v=\lceil n^{5/6}\rceil$ observations. Write $m=n-v$, $S=m^{1/3}$. Use budget $\max(1,\lfloor\rho S\rfloor)$.
2. Use $p=\max(1,\lfloor m^{1/5}\rfloor)$ equal pilot intervals of length $w=1/p$. Estimate the slope on each by $4(N_R-N_L)/(mw^2)$ using the training half-counts. For each integer $H$ and integer $M$ up to $\max(2,\lfloor\log m\rfloor)$ use $\lceil S/H\rceil$ equal blocks with $M$ elementary cells each. Skip infeasible block counts. Include a regular fallback with about $S$ bins.
3. On each block with centre $z$ use the pilot slope $s$ at $z$. For a bin $I$ put $u=N_I/m$ and use cost
$$
 u^2/|I|-2su(\operatorname{mid}(I)-z).
$$
Minimize total cost under the run cap, charging restarts at block boundaries. The cost is squared distance to a blockwise affine target up to an additive constant. Its intercept is arbitrary since every candidate puts the same mass in each block.
4. Choose by smallest $\|H\|^2-2P_v H$ using the held-out sample, then keep the chosen edges and recount all observations.

**Why the target suffices.** The pilot slope mean is a triangularly weighted average of $f'$ on its interval with integral-one kernel bounded by $2/w$, by integration by parts. Thus the mean converges in $L^2$ to $f'$ by continuity approximation and bounded operator norm. Integrated variance is $O_f(1/(mw^3))$. For fixed $H$, assigning the slope at block centres retains consistency. Indeed each pilot interval receives total block length at most $w+2H/S$, and for continuous derivatives the deterministic approximation still converges uniformly. Give the theoretical affine target $A$ the true block mean. By Poincaré,
$$
 S^2 E\|A-f\|^2\le H^2 E\|s-f'\|^2=o(1).
$$
For the empirical minimizer on that grid its error norm is at most the oracle comparator's plus $2\|A-f\|$. No independence from the pilot is required. Use all integer mesh sizes so every fixed factorial menu from Section 4 eventually occurs. Restricting to powers of two would, for example, exclude exactly three equal bins in a single block.

**Selection and recounting.** There are $O(\log^2 m)$ candidates. As in [half-block counts](block-counts.md), conditional on training the expected squared maximum of $|(P_v-P_f)(H-f)|/\|H-f\|$ is bounded by the number of candidates times $\|f\|_\infty/v=o(n^{-2/3})$, taking zero when the denominator vanishes. The winner's error norm is at most any candidate's plus twice that maximum. For recounting let $\Pi$ average on the selected cells and $V$ denote the validation histogram. By orthogonality $\|\Pi f-f\|\le\|H-f\|$ for the training winner. The additional norm after recounting is bounded above, relative to that training error bound, by $(v/n)\|V-\Pi f\|$. Its expected square is at most $v/n^2$ times the sum of the sizes of the deterministic elementary grids, by projection separately on each grid and bounding a maximum by a sum. This is $O(v S\log^3 m/n^2)=o(n^{-2/3})$. Compare successively with each fixed feasible grid and apply Section 4. The budget remains feasible for the full sample, so the oracle lower bound proves equality.

**Dynamic program.** A run from elementary index $i$ to $j$ has cost
$$
 R(i,j)=\min_{d\mid(j-i)}\sum_{\ell=0}^{(j-i)/d-1} c(i+\ell d,i+(\ell+1)d).
$$
Treat it as one edge. Shortest paths with a cap on edges solve the problem, including at-most budgets because a redundant restart is allowed. Combine the block tables by min-plus convolution. This removes the need to store the previous width when solving for a change count. For total variation of log widths the size of the change still matters.


## 6. How valuable are the first few changes?

For a nonconstant $H^1$ density, write $v=6^{-1/3}$, $w=(f|f'|)^{2/3}$ and $B=\int_0^1 fw$. The exact saving at the left endpoint is
$$
 KJ-G_f(\rho)\sim\sqrt{vB\rho\log(1/\rho)} .
$$
The right slope at zero is $-\infty$. Every maximizing price satisfies $t_\rho\sim\frac12\sqrt{vB\log(1/\rho)/\rho}$, and the normalized start intensity converges in $L^1$ to $fw/B$. The sample statement takes $n$ to infinity first at each positive ratio. The result gives no joint rate for $\rho=\rho_n$.

**Lean status.** [Stage G](../lean/PseudoRegular/StageG.lean) proves $t(K-U(t))/\log t\to v/2$ and its consequences above. The [count search](pseudo-menu.md) attains the leading saving, and the [moving-window bound](pseudo-window.md) proves that adaptive endpoints cannot improve its leading constant. The [small-budget draft](../note/pseudo-small.pdf) and [source](../note/pseudo-small.tex) also cover the experiments on curved densities.

**A simpler lower bound.** Two neighboring counts alone already give $KJ-G_f(\rho)\ge c_f\sqrt\rho$ for sufficiently small $\rho>0$.

Work in the unit Brownian problem on a length $H$. Use just one run. Compare the two regular grids of $m=\lfloor H/6^{1/3}\rfloor$ and $m+1$ bins. Their expected total errors are both $KH+O(1/H)$ by expanding $H^3/(12m^2)+m$ about its minimum. Yet their difference fluctuates on the scale $\sqrt H$.

Indeed the noise terms are Gaussian quadratic forms for the projections $P,Q$ onto the two step spaces on the common refinement. The centered difference $Y$ has variance $2\|P-Q\|_{\rm HS}^2$. At least a fixed proportion of the interior coarse boundaries lie in the middle half of a fine cell, since their fractional fine-grid positions are $j/m$. These fine cells are distinct. Each corresponding normalized fine-cell indicator has squared residual after projection onto the coarse grid at least $1-[(1/4)^2+(3/4)^2]$ by the two overlap lengths. Thus the variance is at least $cH$. Diagonalizing gives a weighted sum of independent centered squared normals, hence $EY^4\le C(EY^2)^2$ by expansion. Interpolation gives $E|Y|\ge c'\sqrt H$. The deterministic mean difference costs only $O(1/H)$.

Taking the cheaper grid therefore gives $U(t)\le K-c/\sqrt H+t/H$ for large $H$. Take $H=A(1+t)^2$ with sufficiently large fixed $A$ to obtain $K-U(t)\ge c'/(1+t)$. Integrating on a positive-measure set where $a,b$ are bounded away from zero gives
$$
 KJ-G_f(\rho)\ge\inf_{t\ge0}\{c_f'/(1+t)+\rho t\}.
$$
This proves the claim. Even this restricted construction gains by deciding between two neighboring **numbers of bins** per region. Neither option is an irregular grid within that region.


## 7. What worked in the first experiment

For $f(x)=1/2+x$ the following estimates are $n^{2/3}$ times mean integrated squared error. The regular comparator knows the optimal deterministic integer bin count. The held-out method uses just two preset grids, not the asymptotic growing list. The last three rows share the same full sample, blocks of scaled length 8, 32 elementary cells per block and total cap $\lfloor T/2\rfloor$. The last row knows the exact slope. All results are exploratory.

| Fit | 4096 observations | 32768 observations |
|---|---:|---:|
| Regular | 0.781 | 0.804 |
| Held-out, two grids, $\rho=1/2$ | 0.916 | 0.881 |
| Estimate a common slope by $12(\bar X-1/2)$ | 0.405 | 0.420 |
| Estimate each block slope by half-counts | 0.448 | 0.463 |
| Supply the true slope | 0.401 | 0.420 |

At the larger size the local half-count fit saved $0.341$ with paired Monte Carlo standard error $0.013$ versus the regular comparator. The full-sample comparison isolates the slope choice. The held-out method changes several ingredients and we cannot attribute its poorer performance to validation alone. The test density is exactly affine. A general recommendation needs curved and localized examples, especially ones with features narrower than the pilot blocks. See the [full results and seeds](../sim/pseudo_regular/README.md).

A useful variant of the attainment proof is to use the block's own half-count slope in each training candidate. For fixed $H$ its mean approximates $f'$ in $L^2$ as above, and the integrated slope variance is at most $4N^3/m$ for $N=\lceil S/H\rceil$ blocks, by summing $4P_f(B)/(m|B|^3)$. After multiplying by $S^2/N^2$ the target error squared is at most $4/H+o(1)$. Use arbitrarily large fixed factorial policies in Section 4 before sending $H$ to infinity. The held-out selection proof still works. This does **not** prove optimality at the fixed experimental value $H=8$.


## 8. Placement and the large-budget endpoint

The [placement and fifth-power draft](../note/pseudo-placement.pdf) ([source](../note/pseudo-placement.tex)) gives a local price argument for the distribution of run starts, and a Brownian comparison $P(s)-O(s)\le U(5s)\le P(5s)$ using groups of six equally spaced cells. Here $P$ prices individual bins. At small run budgets the normalized start density tends to $f^{5/3}|f'|^{2/3}/B$. At large budgets the excess over $CJ$ is of order $Q^6/\rho^5$ for finite $Q=\int_{f>0}|f'|^{2/3}f^{-1/6}$. Section 4 of the draft also treats $Q=\infty$. Section 9 gives the sharp large-budget coefficient and the unaveraged placement limit. As throughout, the Brownian results precede any passage to a shrinking or growing budget. The sample interpretation takes $n$ to infinity first.

**Lean status.** The [six-cell comparison](../lean/PseudoRegular/RareCount.lean) and [fifth-power order](../lean/PseudoRegular/RunFifth.lean) are proved, including the divergence for infinite $Q$. For nonconstant densities the limiting risk decreases strictly with the positive run ratio. At every such ratio a positive maximizing price $t_\rho$ exists, and the intensity $m_\rho$ has total mass $\rho$ and is independent of the choice of maximizing price almost everywhere.

The [interval placement theorem](../lean/PseudoRegular/StageF.lean) is proved. Let $k_n/n^{1/3}\to\rho>0$. For a feasible rule with measurable run counts that attains the limiting risk in mean or in probability, every fixed $0\le u\le v\le1$ satisfies
\[
 \frac{\#\{\text{run starts in }[u,v)\}}{n^{1/3}}
 \longrightarrow \int_u^v m_\rho(x)\,dx
 \quad\text{in }L^1\text{ and in probability},
 \qquad m_\rho(x)=\left(\frac{f'(x)^2}{f(x)}\right)^{1/3}U'(t_\rho/f(x)).
\]
Use zero on $\{f=0\}$ and include the first start at zero. The mean hypothesis includes eventual loss integrability. The [proof record](../lean/PseudoRegular/Plan.md#stage-f-status) explains why the same high-probability event works for all near optimizers at a fixed interval and tolerance. The spline pilot family attains both laws.

## 9. The sharp small-price constant

[Stage H](../lean/PseudoRegular/StageH.lean) proves the main result of [Two equal bins for the price of one](../note/pseudo-constant.pdf) ([source](../note/pseudo-constant.tex)) without hypotheses. The run and bin prices have independently defined coefficients satisfying
$$
 U(s)-C\sim c_U s^{5/6},\qquad
 \frac{c_U}{c_P}=\frac{\gamma_r}{\gamma_b},\qquad
 \frac{c_P}{2}<c_U<c_P.
$$

To define $\gamma_j$, start Brownian motion at height $y$ and keep a finite selection of its zeros on $[0,D]$, including the first and last. Minimize the sum of cubed spacings divided by 12 plus one unit per run ($j=r$) or per bin ($j=b$). Subtract the [sum of cubed open gaps divided by 12](../lean/PseudoRegular/GapCubes.lean). With fewer than two zeros take zero cost. Integrate the expected cost over $y$ against Lebesgue measure and divide by $D$. The [limits](../lean/PseudoRegular/ThinStrict.lean) as $D\to\infty$ satisfy $\gamma_b/2<\gamma_r<\gamma_b$.

Three equally spaced zeros can save a charge, while [four equally spaced zeros](../lean/PseudoRegular/BrownianPatterns.lean) are absent almost surely at a fixed level. The main difficulty is retaining the exact equalities as the interpolating curve moves. [Chain stability](../lean/PseudoRegular/SkeletonChance.lean) and [thinning continuity](../lean/PseudoRegular/ThinContinuity.lean) control these perturbations. The [uniform comparison](../lean/PseudoRegular/NormalizedTransfer.lean) uses two prices on the same physical blocks, so their common starting statistic cancels. See the [proof record](../lean/PseudoRegular/Plan.md#stage-h-status) for the order of limits.

### Large budgets

For every nonconstant $H^1$ density with finite $Q$, [the exact large-budget theorem](../lean/PseudoRegular/StageH.lean) gives
$$
 \rho^5(G_f(\rho)-CJ)\to\frac{5^5}{6^6}(c_U Q)^6,\qquad
 \rho^6 t_\rho\to(5c_U Q/6)^6,\qquad
 m_\rho/\rho\to q/Q\quad\text{in }L^1.
$$
Here $t_\rho$ may be any maximizing price. The limiting ratio compares excess above the same unrestricted oracle value $CJ$,
$$
 \frac{G_f(\rho)-CJ}{G_f^{\rm bin}(\rho)-CJ}
 \longrightarrow (c_U/c_P)^6=(\gamma_r/\gamma_b)^6\in(1/64,1).
$$
The denominator uses a cap on individual bins. For samples, take the sample size to infinity first.

**Infinite $Q$ gives a different placement law, unconditionally.** For any choice of maximizing prices, $\rho^6 t_\rho\to\infty$. The [concentration theorem](../lean/PseudoRegular/StartEscape.lean) gives, for every $\delta>0$ and fixed $g\in L^1[0,1]$,
$$
 \int_{\{0<f<\delta\}}\frac{m_\rho}{\rho}\to1,
 \qquad \left\|\frac{m_\rho}{\rho}-g\right\|_1\to 1+\|g\|_1 .
$$
Thus even the best fixed probability density has asymptotic distance two. To see why, a right-derivative representative is bounded after normalization by $Kq/(\rho t_\rho^{1/6})$. This tends to zero pointwise and has vanishing integral wherever $q$ is integrable, including $f\ge\delta$. The total mass stays one. This describes the limiting start intensity as the budget grows. It leaves open how the mass divides among different zeros.
