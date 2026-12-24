# Referee report on equal-spacing.md

*Written by an AI agent (Claude), a different one from the author of the note. No human has checked it. Version read: commit dfefd73.*

## Verdict

| Statement | Verdict |
|---|---|
| Theorem 1 | Correct. The proof is complete. |
| Theorem 2, with (1) and uniqueness | Correct. Three steps are too short (issues 1 to 3). The repairs are below and change nothing in the statement. |
| Theorem 3 | Correct. The case $r=0$ needs a convention (issue 4). |

I found no wrong step in the proofs. All issues are minor: missing half-lines, conventions, and one missing hypothesis in a remark. (A), (B), (B') are labelled as open in the note and are not proved.

## Issues

**1. (Minor, gap) Lemma 3, far points: the limit $\mathbb E\min(1,y/\beta(H'))\to0$ is asserted without an argument.** The depth $y$ and $\beta(H')$ can belong to the same side and are then dependent. Repair: for Bessel(3), $\mathbb E\,\beta(u)^{-2}=1/u$. So by Cauchy and Schwarz
$$\mathbb E\min\Bigl(1,\frac y{\beta(H')}\Bigr)\le(\mathbb Ey^2)^{1/2}(H')^{-1/2}\le\Bigl(\frac{3G}{2H'}\Bigr)^{1/2},$$
and for the two meanders at most twice this, since the joint density on the paths up to $H'$ is at most $2$. This makes $\delta_G(H')=O(G^{3/4}H'^{-1/4})$ explicit and uniform in $\theta$ and in the pattern. Section 4 uses the same bound.

**2. (Minor, gap) Lemma 3, hypotheses.** "All gaps at most $G$" must include that $P$ is unbounded in both directions, otherwise there need not be a point within $G/2$ of $a+\theta$. It should also be said that for $\theta\in[H,T-H]$ the points within $H'$ of $a+\theta$ are all in the window. Then $X'$ is the same functional under both laws, and the points beyond the ends enter only $X$ for the Bessel process, where the far-point bound covers them.

**3. (Minor, gap) Proof of (6): "$\rho_M-\sigma_M\to0$ in $L^2$ and $\rho_M$ may be replaced by $\sigma_M$".** This is not immediate, since $\|\rho_M\|_2\ge\sqrt M\to\infty$ and the claim is about squares. Repair: $U$ is bounded, so $\|\sqrt U\hat\rho_M\|_2-\|\sqrt U\hat\sigma_M\|_2\to0$. Also $|\hat\sigma_M|^2\le4/\xi^2$ and $U/\xi^2$ is integrable, so $\|\sqrt U\hat\sigma_M\|_2$ is bounded in $M$. Hence the squares differ by $o(1)$. Two facts used here deserve a clause each:
* $U/\xi^2$ is integrable at $0$ for $q<1$, because the terms of order $\xi^2$ in $\tau(\bar x)-\frac1n\sum\tau(x_i)$ cancel and $U=O(\xi^4)$.
* $\|\rho_M-\sigma_M\|_2^2\le2\int_M^\infty\Pr(m_\nu\ge y)\,dy\to0$, because $\mathbb Em_\nu<\infty$.

**4. (Minor, statement) Theorem 3 with $r=0$.** This covers sparse, finite and empty $P$. The right side has to be read as $+\infty$. The proof gives this: the bound is $\gamma\sqrt G$ for every $G$. State $r\ge0$ and the convention, or assume $r>0$. In the proof the order of the limits should be written out: first $N\to\infty$ for fixed $T,G$, then $T\to\infty$ for fixed $G$, then $G\to\infty$. The left side does not depend on $G$, so this is legitimate.

**5. (Minor, hypothesis missing) Remark (i) of section 2.** "Theorem 1 holds if also $\mathbb E|X_t|<\infty$" needs $d=1$, as $F$ is a maximum of real numbers. For $d\ge2$ only Proposition 2 remains, a statement about the volume of $\bigcup_k(B-S_k)$. In remark (ii) add $\mathbb E\sqrt\nu<\infty$, or allow both sides to be $+\infty$.

**6. (Minor, clarity) Repeated points.** Theorem 1 allows $g_i=0$. In Theorem 2 $P$ is a set, so $g_i>0$. Theorem 2, (1) and uniqueness stay true, with the same proof, if points are counted with multiplicity: $F$ ignores zero gaps, $a_i=q<1$ is allowed in Lemma 1, the Wiener-Hopf step uses only the equal-gap chain with $\bar g>0$, and $\tanh$ is strictly concave on the closed half-line. One sentence would do.

**7. (Minor, clarity) Hessian formula in section 5.** It needs the convention $\alpha=0$ for $i=0$ and $\delta=0$ for $j=m$ (no outer neighbour). The rows sum to zero only if $j=0$ is included and the diagonal is the second derivative. With this convention the formula agrees with finite differences (below).

**8. (Minor, wording) Proof of Theorem 1.** For $R_i<M$ the union of the open intervals is exactly an interval, since neighbouring shifts differ by less than $M$. "Up to finitely many points" is not needed.

## What I rederived

*Lemma 1 and (2).* The identity for $\mathrm{Re}\,z_i\bar v_i$, the two completions of squares (constants $2\theta^2$ and $2(1-\theta)^2\tau_i$), and the value $\frac{1-\bar a}2$ at $\theta=\frac{1-\bar a}2$ are right. The gain (2) is right.

*Proposition 2.* $h\in L^1\cap L^2$ since $\|P\|=q<1$ and $h\le1$. The function $e_i$ vanishes off $B$ and $\rho=h_i=1$ on $B$ pointwise, so $\int e_i=\langle e_i,\rho\rangle=\langle e_i,h_i\rangle$. Plancherel applies to $L^2$ functions, with $\rho$ real. The index shift matches Lemma 1, and only the geometric mean of the $a_i$ enters, so the equal-gap side is right. Equality at the end uses $\rho=1$ on $B$ once more. (3) and (4) are right. $\mathbb ER_i<\infty$ makes the error in (4) $o(1)$.

*Lemma 3.* The density of the meander, the bound $\sqrt{\ell/(\ell-u)}$, the bound $\min(1,y/\beta(H'))$ for both laws, $\mathbb E|\Delta-1|=2\mathbb E(\Delta-1)^+$, and the end terms are right. The factor three for $\mathbb Ey^2$ can be two.

*Limit and (5).* The arcsine density flattens uniformly in $a$, so $D(P)$ exists and is the mean of $\psi_P$. The difference $F(\bar g,\dots,\bar g)-\frac1n\sum_iF(g_{i+1},\dots,g_{i+m})$ is bounded in $m$ and converges. Since $\Pr(\nu\le m_0)\to0$ as $q\to1$ for each $m_0$, its mean over $\nu$ converges to the same limit. The exchange is legitimate.

*(1), (6), uniqueness.* With $\Pr(\nu\ge k)=q^k$ one has $\mathbb Ee^{i\xi S_\nu}=(1-q)/(1-\bar a)$, and $S_\nu-m_\nu$ has the law of $\min_{k\le\nu}S_k$, that is of $-m_\nu$. The cross term is $2\,\mathrm{Re}(e^{iM\xi}\chi(\xi)^2)$, and $\chi^2U/\xi^2\in L^1$, so Riemann-Lebesgue applies. The constant $\frac1{4\pi}$ is right. Fatou applies since the integrand is nonnegative and converges for each $\xi\ne0$. The integral in (1) is finite.

*Theorem 3.* $P'$ and $P_N$ have gaps at most $G$, also across the seam at $N$, since $0\in G\mathbb Z$. The count, the comparison on $[H',N-H']$, and Fubini for the average over $a$ are right. Long stretches without points cause no problem, since $\psi_P\ge\psi_{P'}$ and $d_a$ for $P$ is at least $d_a$ for $P'$. Points of $P$ outside $[0,N]$ matter only for $s$ within $H'$ of the ends.

## Numerical checks (own code, not in the repository)

* Spitzer's value at $m=40$ is met to $10^{-15}$.
* $E(q)$ from the linear system and the bound (6), for $q=0.1,0.5,0.9,0.98$ and the gaps $(\frac12,\frac32)$, $(0,2)$, $(0,0,3)$, $(0.2,0.3,2.5)$, $(1,1,2)$: $E(q)$ is above the bound in all 20 cases. The closest is $0.001363$ against $0.001305$ (first pattern, $q=0.1$).
* Gaps $\frac12,\frac32$: extrapolation $q\to1$ gives $D(P)-\gamma=0.02875$ (note: $0.0288$), and (1) gives $0.00990$ (note: $0.0099$).
* Lemma 3 and the formula $D(P)=$ mean of $\psi_P$, by simulation of the two-sided Bessel(3) process with $1.2\cdot10^6$ paths, $40$ and $160$ points on each side, extrapolated in (number of points)$^{-1/2}$:

| Gaps | Simulation | Standard error | Value from the random walk |
|---|---|---|---|
| $1$ | $0.5822$ | $0.0003$ | $0.5826$ |
| $\frac12,\frac32$ | $0.6118$ | $0.0004$ | $0.6114$ |
| $1,1,1,1,16$ | $1.6470$ | $0.0007$ | $1.6482$ |

* Hessian formula at gaps $0.7,1.3,0.4,0.9$: $\partial_1\partial_3F=0.00050420$ and $\partial_2\partial_3F=0.099654$, against $0.00050420$ and $0.099654$ by differences. For four equal gaps the entry $(2,4)$ is $-0.00016$ and the entry $(1,3)$ is $+0.0021$, so both signs do occur.
* (B) held for five patterns, two of them strongly clustered. This is a test, not a proof. I did not repeat the searches for (A).

## Literature

I read search results and abstracts only. The hosts arxiv.org and projecteuclid.org could not be reached from this session, and I did not try the publishers' sites after that. None of the papers below was read in full. What is said about them comes from search summaries.

I found no statement that equal spacing is best among sets of times of a given density, and no version of Theorem 1. The nearest work:

* K. Ritter, [Approximation and optimization on the Wiener space](https://portal.mardi4nfdi.de/wiki/Item:Q2639281), J. Complexity 6 (1990) 337-364. The error of the best nonadaptive method for the maximum is of exact order $n^{-1/2}$. The summary gives no constant. This is the first paper to check, also for the placement of the knots.
* H. Al-Mharmah and J. Calvin, [Optimal random non-adaptive algorithm for global optimization of Brownian motion](https://www.bohrium.com/paper-details/optimal-random-non-adaptive-algorithm-for-global-optimization-of-brownian-motion/812336510983471104-894), J. Global Optim. 8 (1996) 81-90. The best independent random points have the Beta$(\frac23,\frac23)$ law. The same authors, [Comparison of one-dimensional composite and non-composite passive algorithms](https://digitalcommons.njit.edu/fac_pubs/16130) (1999): a composite deterministic method is better on average than the best random one.
* J. Calvin, [Average performance of passive algorithms for global optimization](https://researchwith.njit.edu/en/publications/average-performance-of-passive-algorithms-for-global-optimization/), J. Math. Anal. Appl. 191 (1995) 608-617, and J. Calvin and P. Glynn, [Complexity of non-adaptive optimization algorithms for a class of diffusions](https://web.stanford.edu/~glynn/papers/1996/CG96.html) (1996). Limit laws of the error for random and deterministic points.
* S. Asmussen, P. Glynn and J. Pitman, [Discretization error in simulation of one-dimensional reflecting Brownian motion](https://web.stanford.edu/~glynn/papers/1995/AGP95.html) (1995). The two-sided Bessel(3) limit for equal spacing. It should be cited for Lemma 3.
* A. Janssen and J. van Leeuwaarden, [Equidistant sampling for the maximum of a Brownian motion with drift on a finite horizon](https://projecteuclid.org/euclid.ecp/1465234723) (2009). Equal spacing only.
* K. Bisewski, D. Crommelin and M. Mandjes, [arXiv 1705.06567](https://arxiv.org/pdf/1705.06567v1) (2017). Grids that depend on the threshold, for tail probabilities of the supremum. A different criterion.
* J. Calvin, M. Hefter and A. Herzwurm, [Adaptive approximation of the minimum of Brownian motion](https://arxiv.org/pdf/1601.01276). Adaptive points, any polynomial rate.
* Y. Peres and P. Sousi, [An isoperimetric inequality for the Wiener sausage](https://arxiv.org/pdf/1103.6059), and A. Drewitz, P. Sousi and R. Sun, [Symmetric rearrangements around infinity with applications to Lévy processes](https://arxiv.org/pdf/1110.5592). They rearrange the sets (and the process), also in discrete time with varying transition densities. I found nothing there or elsewhere on varying the time steps for a fixed set $B$, which is Proposition 2.
* Chernoff and Petkau: the summaries show the continuity correction $0.5826$ for equal steps, nothing on placement.

*Consistency with the Beta law.* On $[0,1]$ the heuristic of section 6 of the note, for points of density $n\lambda$, gives the loss $\frac{\gamma}{\pi\sqrt n}\int\lambda^{-1/2}(t(1-t))^{-1/2}dt$. It is least for $\lambda\propto(t(1-t))^{-1/3}$, the Beta$(\frac23,\frac23)$ density, with value $\frac\gamma\pi B(\frac23,\frac23)^{3/2}n^{-1/2}\approx0.546\,n^{-1/2}$, against $0.583\,n^{-1/2}$ for equal spacing. So equal spacing is best locally at a given density, and not globally on a fixed interval. The note should say this next to Theorem 3, as its title can be read otherwise. A lower bound with this constant for all nonadaptive designs looks within reach of Theorem 3, but it is not proved in the note or here.
