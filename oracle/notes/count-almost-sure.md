# Almost-sure bounds and a conditional strong law for the occupied count

Companion to [the compact Sobolev argument](compact-h1-counts.md). Use the same unrestricted problem on $[0,1]$, empirical bin masses, limiting extreme occupied counts $m_n^\pm$, and $I=\int(f|f'|)^{1/3}$. These are written arguments for review. No Lean claims.

* Part A upgrades the two-sided order in the compact note to almost sure order. It uses the all-fixed-moments version of the [draft tube lemma](../note/count-growth.tex) and the compact note, including its exceptional-set estimate. It does not need a Brownian ground state.
* Part B is a **conditional** strengthening. It relies on the uniform comparison on one unit block (Corollary 4), uniqueness of the Brownian ground state, its scaling and the limit defining $\kappa$ in [the mean-constant draft](mean-constant.md), with the clarifications in [report A](../reviews/mean-referee-a.md) and [report B](../reviews/mean-referee-b.md). I do not reprove those results here. The proposed extension uses spatial averaging for each fixed sample path, followed by localization on compact sets of differentiability. It does not infer almost-sure convergence from the draft's $L^1$ convergence.

## A. Almost sure order for compact $H^1$

For absolute constants $c,C>0$, the proposed conclusion on a single iid sequence is
$$
 cI\le \liminf_n n^{-2/3}m_n^-\le
 \limsup_n n^{-2/3}m_n^+\le CI\qquad\text{a.s.}
$$
In fact the upper and lower failures for fixed bounds with a little slack are summable. Independence across $n$ is unnecessary.

### A1. The upper bound

Do the deterministic subdivision of §1 of the compact note on a fixed interval $S$. Before conditioning on total count $n$, the upper bounds on terminal intervals $J$ are functions of the separate Poisson increments there. In particular they are independent, **even though the selected histogram is global**. The local functions bound all choices of the end knots, using the oscillation and tube variables in deterministic windows. The only property of an actual fit needed to apply them is the local one-chord comparison. It holds for all fits of excess loss at most $n^{-3}$ eventually, since in a terminal interval of mass parameter $\lambda_J=nP(J)>4$ the permitted tolerance $a_J/n=\lambda_J/(n^2|J|)$ exceeds $n^{-3}$.

For $\lambda_J>4$ call the envelope $Y_J$. The compact argument gives
$$
 \|Y_J\|_{12}\le C\sqrt{\lambda_J}.
$$
Indeed, in the window estimate replace the fourth moments by sixteenth moments, bounding the sum over selected cells by $(1+2B_U)^{15/16}(\sum K_J^{16})^{1/16}$. Hölder uses the 45th moment of the energy budget, which is available. The depth sum has factors $2^{-i/2+i/16}$ and the window maximum at span scale $j$ costs $2^{j/12}$ against $2^{-j/2}$. For $\lambda_J\le4$ just sum all observation counts in such cells, a single Poisson variable of mean at most $n$. Those small cells have total mean at most $2\sum\sqrt{\lambda_J}$.

Let $Y$ be the sum of all the envelopes. Its unconditioned expectation obeys the right side of (1) in the compact note. Also
$$
 \|Y-\mathbb E_{\rm Pois}Y\|_{12}\le C\sqrt n.
$$
For the large cells, expand the centered twelfth power. Independence deletes singleton indices and each multiplicity $k\ge2$ costs at most $C\lambda_J^{k/2}$. Summing gives at most $C(\sum\lambda_J)^6$. The small-cell Poisson sum has centered twelfth moment at most $C(n+n^6)$. Thus for fixed $\eta>0$, after conditioning,
$$
 \Pr\{Y>\mathbb E_{\rm Pois}Y+\eta n^{2/3}\}
 \le C_\eta\sqrt n\,n^{6}/n^8=C_\eta n^{-3/2}.
$$
Here the threshold uses the original Poisson expectation. No comparison between two centerings is needed. Higher fixed even powers make the polynomial decay arbitrarily fast.

Borel–Cantelli, followed by a countable sequence of $\eta\downarrow0$, gives the almost sure version of (1) after division by $n^{2/3}$ and passage to the limsup. Refine each fixed finite partition as in §1 of the compact note. For every fixed finite union $D$ of intervals we obtain on a probability-one event
$$
 \limsup_n n^{-2/3}\sup_H m_D(H)\le C\int_D(f|f'|)^{1/3}, \tag{A}
$$
where $m_D$ counts first observations in $D$ and the supremum uses excess loss at most $n^{-3}$. For countably many prescribed unions intersect the events. The supremum for limiting counts follows by stabilization.

### A2. The lower bound

In §3 of the compact note only the following estimates need upgrading.

1. A regular comparator has $L=O(n^{-2/3})$ almost surely. Use $\lceil T\rceil$ equal bins for $T=n^{1/3}$. The bias bound is deterministic by Poincaré. In the Poisson model each centered noise contribution to $nL$ is $(N_J-nP(J))^2/(n|J|)$ with uniformly bounded moments of every fixed order since $f$ is bounded and $n|J|\asymp T^2$. The independent centered twelfth moment of their sum is $O(T^6)$, its mean before centering is $O(T)$, and failure above a sufficiently large multiple of $T$ costs $O(\sqrt n\,T^{-6})=O(n^{-3/2})$ after conditioning. This excludes large bins near the chosen differentiability classes eventually.
2. Each crossing block needs just a fixed success probability. No summable rate in the exceptional-set lemma is needed. With guards truncated at $A\log n$, the probability of too few good blocks after conditioning is bounded by
$$
 C_f\sqrt n\left[(1+\log n)e^{-c_fT/(1+\log n)}+Tn^{-cA}\right].
$$
Take $A$ large enough to make this summable. The good-block fraction and hence the count lower bound hold eventually a.s. for all the finitely many classes. The constants in the local tests were fixed before taking $n$ large.

These two steps prove Part A with the inputs stated above, including the lower bound for all fits within $c_f n^{-3}$. For the uniform density the lower bound in Part A is zero and (A) still implies $m_n^+/n^{2/3}\to0$ a.s.

## B. Proposed conditional strong law

Subject to the additional inputs at the start, for $f\in H^1([0,1])$ and every deterministic positive $\eta_n\downarrow0$,
$$
 \sup_{L(H)<L_*+\eta_n n^{-3}}
 \left|n^{-2/3}m(H)-\kappa I\right|\longrightarrow0\qquad\text{a.s.} \tag{B}
$$
It would follow that both limiting counts have the same almost-sure limit on this scale. The observations below are specific to the infimum problem. They do not transfer to fits with only a risk guarantee.

### B1. Probability-one events for the raw sample

Write $T=n^{1/3}$, $t=TF(x)$, $Z=(N-T^2t)/T$, $u=(nA-T^2t)/T$, $X=Z-u$ as in the mean draft. Use $u$ only on fixed compact intervals inside $\{f>0\}$, where $F$ is invertible. In the Poisson model $N$ in $t$ time has rate $T^2$. All empirical statements are transferred by conditioning.

Here are two averaging observations. On any deterministic array of disjoint intervals, independent increment functionals with uniformly bounded moments of every fixed order have empirical average minus average expectation tending to zero a.s. if the row length $k$ is at least a fixed positive multiple of $T$. The centered twelfth-moment argument gives probability $O_\delta(\sqrt n\,k^{-6})$ at deviation $\delta>0$. This also works simultaneously for $O(\log n)$ arrays per row, and for finitely many colors of intervals disjoint within colors. One can pad with zeros when the estimate is normalized by a larger row length.

For fixed $R$ and bounded continuous test functions of $v\in[0,1]$ and the centered path $Z(Tv+\cdot)-Z(Tv)$ on $[-R,R]$, integrate the test with respect to $dv$ on a prescribed Borel set $E\subset(0,1)$ of positive measure. Discard end strips of size $R/T$. Break the $t$-integral into unit pieces, each depending on increments in a window of length $2R+1$. The preceding argument with $O_R(1)$ colors applies. The unconditioned expectations converge by the centered Poisson functional CLT and dominated convergence. A countable convergence-determining family on the Skorokhod path space and integer $R$ therefore gives, for almost every data sequence, the following weak convergence **with only $v$ random**, uniform on $E$:
$$
 (v,Z(Tv+\cdot)-Z(Tv))\ \Rightarrow\ (v,W)
$$
where $W$ is independent two-sided Brownian motion. The continuous limit allows uniform convergence on compact sets in a Skorokhod representation. No assertions of independence about the fitted curves enter this step.

### B2. Local comparison and deterministic exceptional sets

Fix a finite union $V$ compactly contained in $\{f>0\}$, with a small positive-density collar. In $t$ coordinates the common energy budget on that collar is $O_f(T)$ eventually a.s. by A2 and $\int (u')^2dt=n\int(H-f)^2/f$. Write $S_D$ for the number of jumps with $X_-\in[-1/T,0]$ and $t/T\in D\subset F(V)$, and $E_{1,D}$ for those within fraction $\beta$ of either edge of this strip. All sets here are deterministic in the $v=F(x)$ coordinate.

Use roots of length comparable to one, bisection on energy above one, and termination at lengths in $[T^{-2},2T^{-2})$. For each depth $j$ use B1 on the fourth powers of the deterministic candidate leaf envelopes from the tube lemma and the unit comparison in the mean draft. The latter are assumed to have the stated all-fixed-moment bounds. The sum of fourth powers is $O(T2^j)$ a.s. simultaneously in $j$ for fixed positive rational $a,\beta$. The eventual bound has an absolute constant when the input moment bounds are uniform. At depth $j$ at most $C_fT$ leaves are selected by energy. Consequently the contribution on dividing by $T^2$ of leaves deeper than $J$ to the jump count is at most $C_f\sum_{j>J}2^{-j/4}$. The same bound holds for the smoothed integral divided by $T$, by the tube lemma if $a$ is below the square root of leaf length, and the trivial bound otherwise. On terminal high-energy leaves use the observation count and the trivial bound for fixed $a$ once $T$ is large.

For a finite union of intervals $D\subset F(V)$, the finitely many roots touching its boundary cost $o(1)$ at the normalized scales by the same fourth-power sum at fixed depths, followed by $J\to\infty$. On the rest apply Corollary 4 of the mean draft on leaves at each fixed depth. For leaf length $b$ its smoothing error factor is $O((a/\sqrt b)^{1/14}+1/(Ta))$ if $a\le\sqrt b$, and use the crude bound otherwise. Summing $2^{-j/4}$ times these factors (using the crude bound at deep levels) gives
$$
 \limsup_n\sup_H\left|T^{-2}S_D-\int_D\rho_a(X(Tv))\,dv\right|\le C_{f,V}a^{1/14},
 \qquad
 \limsup_n\sup_H T^{-2} E_{1,F(V)}\le C_{f,V}\beta. \tag{C}
$$
Use fixed depths first for the second bound too. Importantly the first constant does not grow with the number of intervals once the limsup has been taken for each fixed union.

To extend (C) to prescribed compact $D$, the following observation avoids assuming interval structure of the derivative set. If $D_i\subset F(V)$ are deterministic with $|D_i|\to0$, then
$$
 \lim_{i\to\infty}\limsup_n\sup_H T^{-2} S_{D_i}=0\quad\text{a.s.} \tag{D}
$$
In fact first truncate the depth at $J$. On an energy-at-most-one leaf of length $b$ its contribution is at most $\sqrt b/T$ times the exceptional-set supremum of §2 of the compact note, for the rescaled intersection of $TD_i$ with the leaf. At any fixed depth a fraction at most $C|D_i|/\delta$ of all candidate leaves have relative intersection larger than $\delta$. Their envelope has bounded expectation. On the rest the unconditioned expected supremum goes to zero uniformly as $\delta\downarrow0$ after $n\to\infty$, by (2) there and uniform integrability from the tube lemma. Use B1 on these increment functionals at each fixed depth for each $i$. Measurable majorants can equivalently be taken by the deterministic dictionaries and failure events of the compact proof, capped by the tube bound. Sum the finitely many depths, let $i\to\infty$, $\delta\downarrow0$ and finally $J\to\infty$. This proves (D). Approximate compact $D$ from outside by finite unions inside $F(V)$. For fixed $a$ the integral error is at most $C|D_i|/a$ on the excess set, so (C) passes to $D$.

### B3. Identify the limit by conditioning on the sample path

Take a compact $G$ in the interior on which $f$ and $|f'|$ are bounded below by positive constants, $f'$ is continuous relative to $G$, and the differentiability expansions of $f$ are uniform at points of $G$. Such sets capture arbitrarily much of $I$ by Lusin and Egorov, using ordinary differentiability a.e. and the measurable supremum of the difference-quotient errors on shrinking neighborhoods. Suppose $D=F(G)$ has positive measure. Fix a data path on the above events. Choose **any** sequence of admissible fits in (B), and now sample only $v$ uniformly from $D$. Set $x_0=F^{-1}(v)$ and $\gamma(v)=f'(x_0)/f(x_0)^2$.

On bounded windows about $Tv$, center both $Z,u$ by $Z(Tv)$ and translate the knot set by $-Tv$. With respect to $v$ the mean local energy on a window of length $R$ is at most $C_{f,G}R$ by Fubini and the common budget. Uniformly for $v\in D$ and bounded $s$,
$$
 f(F^{-1}(v+s/T))=f(x_0)\{1+\gamma(v)s/T+o(1/T)\}.
$$
On a knot-free interval the derivative of the centered fit is $T(H/f-1)$ for constant height $H$. Thus on any fixed interval of length $R$ the minimum possible energy for such a height is $\gamma(v)^2R^3/12+o(1)$, uniformly. Indeed bounded energy forces $H/f(x_0)=1+O_R(1/T)$ and the derivative is then a constant minus $\gamma(v)s+o(1)$. Apply this on $[R,2R]$ and its reflection: the chance under $v$ of no knot on either specified side has limsup $O_{f,G}(R^{-2})$. Values at knots differ from the centered raw path by at most $1/T$. This proves tightness of the centered fitted curves by the local energy modulus, jointly with the raw paths and the closed knot sets in local closed-set topology.

Following the compactness argument of Proposition 6 of the mean draft, represent a subsequential limit by $(v,W,u_\infty,K)$. For lower semicontinuity one can include the local energy integrals on each integer window as tight auxiliary variables. The limit has $u_\infty\in H^1_{\rm loc}$, $K$ unbounded in both directions, $u_\infty=W$ on $K$ and $u_\infty''=-\gamma(v)$ off $K$. The last assertion follows on each compact subinterval of a gap from the preceding derivative expansion.

For clarity, a Brownian path a.s. agrees with **no** absolutely continuous function on a set of positive measure. For integer $M$ and dyadic $h\downarrow0$, the expected fraction of $s\in(0,h)$ with $|W(t+s)-W(t)|\le Ms$ is $O(M\sqrt h)$. Integrate over bounded $t$-ranges and sum over dyadic $h$. For almost every path, at a.e. $t$ this fraction tends to zero for every integer $M$. A differentiability point of the function that is also a right density point of the coincidence set would contradict this. This path property gives $|K|=0$ even for sample-selected limit curves.

For any $p<q$ in $K$ take approximating knots, and compare between them to any finite partition of the limiting interval, with endpoints moved to those knots. The old $nL$ has liminf at least $f(x_0)\int_p^q(u_\infty')^2$ by weak lower semicontinuity on interior subintervals. The new cost tends to $f(x_0)\sum[(\Delta W)^2/h+\gamma(v)^2 h^3/12]$ by the expansion, raw path convergence and the exact bin decomposition. The allowed excess in $nL$ goes to zero. Thus the limit is a Brownian ground state. This is a deterministic closed-limit argument on represented realizations (one can attach the rescaled local paths and knots on all integer windows). In particular no probability estimate on the *rate* of Brownian convergence is needed.

By the uniqueness and scaling inputs, every such limit gives the same centered residual law. Use a smooth symmetric mollifier $\rho_a$ of width $a$. For fixed $a$ the integral over $D$ is the expectation at the sampled place times $|D|$, so
$$
 \int_D\rho_a(X(Tv))\,dv\longrightarrow
 \int_D |\gamma(v)|^{1/3}\omega(a|\gamma(v)|^{1/3})\,dv,
 \quad \omega(r)=\mathbb E\rho_r(W(0)-u_1^*(0)).
$$
Using (C) and then $a\downarrow0$ yields $T^{-2}S_D\to\kappa\int_G(f|f'|)^{1/3}$. The probability-one events involve only the sample and deterministic sets, and the sequence of fits was arbitrary, so the conclusion is uniform over the fits.

### B4. Pass from tube jumps to occupied bins

For fixed $\beta>0$, two robust crossings at points in $G$ cannot share a bin eventually. Bins containing such a point have uniformly vanishing width by consistency and the uniform expansion on $G$. The expansion at one crossing gives a signed difference of true averages of magnitude at least $c_G$ times the bin width for every interior cut. Exclude bins of height above $2\sup f+2$ first: they contain at most $C nL=O_f(T)$ observations in total, since their loss dominates a constant times their empirical mass. For the rest the split argument of §3 of the compact note gives a gain $\ge c_{G,\beta} n^{-3}$, exceeding the allowed tolerance eventually. Thus the normalized lower limit is at least $\kappa\int_G(f|f'|)^{1/3}$ after using (C) and letting $\beta\downarrow0$.

For the upper bound, enclose $G$ by finite unions $U_i$ of intervals within a fixed positive-density collar $V$, with $|F(U_i)\setminus D|\to0$. Assign bins by their first observation. Bins assigned to $U_i$ and contained in it inject into the jumps counted by $S_{F(U_i)}$ by the elementary $m\le S$ argument of the mean draft. At most a fixed number of bins cross the interval endpoints for each fixed $i$. Use (D) for $F(U_i)\setminus D$ and (A) for the complement of $U_i$. Thus the upper limit is at most
$$
 \kappa\int_G(f|f'|)^{1/3} + C\int_{[0,1]\setminus G}(f|f'|)^{1/3}.
$$
Finally choose a countable sequence of such $G$ capturing all but a vanishing amount of $I$. This gives (B) conditional on the inputs. When $I=0$ use (A) alone. Uniform integrability follows from the moment bounds of A1. No central limit theorem or variance estimate is implied by this argument.
