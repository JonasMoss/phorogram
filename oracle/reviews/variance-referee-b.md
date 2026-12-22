# Referee report B on `variance-clt.md`

Scope: sections 6, 7 and 8 rederived, sections 9 and 10 read for wrong claims.
Taken as given: Theorem 1, Lemmas A to E and $\operatorname{Var}m\le Cn$ (the other referee), and the refereed [mean-constant.md](../notes/mean-constant.md).

## Verdict

| Statement | Verdict |
|---|---|
| Theorem 2, lower bound, fixed $n$ and Poisson | **Correct after small repairs** (issues 1 to 5), for $n\ge n_0$ |
| Theorem 3, Poisson, rate $n^{-1/6}\log^Cn$ | **Correct** |
| Theorem 3, fixed $n$, no rate | **Correct.** The passage from Poisson is a real argument, not a bare conditioning. Two lines to add (issue 6) |
| Theorem 4 | **Correct, but one step is only quoted.** Proposition 6 of mean-constant.md is about a random place in the whole sample, not a window with fixed ends (issue 7). The missing proof is short and given below |
| Proposition 5 | **Correct.** The conditional variance is legitimate because it goes through section 7, not through convergence in law alone (issue 8) |
| Sections 9 and 10 | No false statement about the theorems. One sentence claims too much (issue 9) |

No fatal error. All repairs below use tools already in the note.

## Issues

| # | Where | Severity | Issue |
|---|---|---|---|
| 1 | Section 6, conclusion | gap, easy | The count between $\tau_a$ and the slot is not bounded given $\mathcal G$ |
| 2 | Section 6, $A_2$ | gap, easy | "Bounded density" fails on the last unit interval once the slot count is fixed |
| 3 | Section 6, end heights | minor | $A_1$ has no uniform conditional probability if the end height may be close to $\pm\gamma$ |
| 4 | Section 6, $\mathcal G$ | minor | Goodness must be measurable before slots are revealed. Slots must sit at fixed places |
| 5 | Theorem 2, statement | minor | False for $n=1$. Needs $n\ge n_0$ |
| 6 | Section 7, fixed $n$ | minor | Uniform integrability and degenerate limits are not mentioned |
| 7 | Section 8, Theorem 4 | gap, repaired below | Uniqueness, convergence and tube comparison on windows with fixed ends |
| 8 | Section 8, Proposition 5 | minor | Cuts must be added one at a time. The step $\eta\to0$ is missing |
| 9 | Section 9, flat pieces | minor | "So $f'\ne0$ is needed" uses $v\ne2-\pi/2$, which section 10 says is open |
| 10 | Status lines | cosmetic | mean-constant.md is now refereed |

**1. Bins outside the slot.** $\mathcal G$ contains the data near $\tau_a$ and $\tau_b$. Given these data, the number of bins between $\tau_a$ and the
start of the slot may be large. So "at most $C_3\Lambda/\varepsilon$ with conditional probability at least one half" is not true for every value of $\mathcal G$.
*Repair:* let $Y_a,Y_b$ be the variables of Lemma E for the two neighbourhoods. Add $Y_a+Y_b\le K/\varepsilon$ to the definition of a good superblock.
This is a condition on data outside the slot. For $K$ large its failure has probability below a quarter of that of the two shapes. $K$ is chosen before $\gamma$ and enters $C_3$ only.

**2. Density on $A_2$.** Fixing the slot count fixes the end height exactly. On the last unit interval the path is then a bridge, which has no bounded density with respect
to the free law. *Repair:* cut each unit interval in two. Given both end values, the law on the first half, and on the second half read backwards, has bounded density with respect to the free law.
This holds uniformly over end values in $[-\frac12,\frac12]$ by the local limit theorem. Apply Lemma E on windows of length $3D_0$ made of such halves.
Every stretch of length $D_0$ holds a knot, so these windows cover the slot. This gives $\mathbb E[\text{count in slot}\mid A_2,\text{slot count}]\le C_2\Lambda/\varepsilon$ for **every** admissible slot count, with $C_2$ depending on $D_0$ only.

**3. End heights.** On $J_3$ the event $A_1$ demands $|W|\le\gamma$. If the end height may be anything up to $\gamma$, the conditional probability of $A_1$ given an end height near $\gamma$ is not bounded below.
*Repair:* require end heights equal up to $\gamma/2$, for $A_1$ and $A_2$ alike. Then every admissible lattice value $y$ has $\Pr(A_1,W=y)\ge c(\gamma)\varepsilon$ and $\Pr(A_2,W=y)\le C\varepsilon$, so $p(\gamma)>0$.

Also note that for $\gamma\le1/8$ one has $A_1\subset A_2$, so $A_1\cup A_2=A_2$. This does no harm: Markov's inequality on $A_2$ gives a count at most $2C_2\Lambda/\varepsilon+K/\varepsilon$ with
probability at least one half, $A_1$ gives a much larger count with probability at least $p(\gamma)$, and
$\operatorname{Var}X\ge\Pr(X\le a)\Pr(X\ge b)(b-a)^2$. But the text reads as if the events were disjoint alternatives.

**4. The conditioning.** Let $\mathcal G_0$ contain the data outside all slots, all slot counts, the indicators of $A_2$, and the paths in slots where $A_2$ fails.
On a slot with $A_2$ all heights are within 1 of its start, so guards stated with $B_1+1$ are $\mathcal G_0$-measurable. Hence so is goodness. $\mathcal G$ adds the paths in the $A_2$-slots whose superblock is not good.
That set of slots is $\mathcal G_0$-measurable, so independence of the others survives. The slots must be at deterministic places, while $\tau_a$ moves in an interval of length $\zeta$.
So leave a gap of length $\zeta$ between $\tau_a+R$ and the slot, with bounded heights.

For **fixed $n$** the claim is right. Given the counts of all slots and everything outside, the slots are independent samples, with the same law as in the Poisson model. The value of $n$ is then already determined.

For the *number of good superblocks given $N=n$* write: shape, $A_2$ and a guard violation within the nearer three quarters of $[0,1]$ involve at most a fixed share of the data, so their probabilities change by a constant factor $C_0$.
Then $\Pr(\text{good}\mid n)\ge p_0(1-o(1))-C_0p_0e^{-cB_1}-O(\sqrt n\,e^{-cn^{1/3}})$, positive for $B_1$ large.

**5. Small $n$.** For $n=1$ there is always one occupied bin, so $\operatorname{Var}m=0$. Theorem 2 at fixed sample size needs $n\ge n_0(f)$.

**6. Conditioning on $N=n$.** Two additions make the paragraph complete.
(a) *Moments.* A combination $am_1+bN_1$ whose variance divided by $n$ tends to zero converges to a constant, and Stein's bound is needed only for the others. For the others, convergence in law together with convergence of variances gives uniform integrability of the squares.
The weight is bounded, so second moments converge under conditioning.
(b) *Order of limits.* For $\eta=1/j$ take a diagonal subsequence. Given $N=n$, $(m-a_n)/\sqrt n$ is within $C\sqrt\eta$ in $L^2$ of variables with Gaussian limits, so its limits are Gaussian with converging variances. The lower bound excludes a degenerate limit.

**7. Windows with fixed ends.** Proposition 6 of mean-constant.md uses expectations at a uniformly random place to get energy bounds and a contradiction. It does not cover a deterministic window.
The direct proof is easier. Let the window have length $A$ in local units, with knots forced at both ends. Take $x=x_n$ arbitrary, so that the result is uniform in $x$.

* *Compactness.* $W_n\to W$ uniformly (Skorokhod). Unit bins bound the energy $J=\int(u_n')^2$ in every $L^p$. So along a subsequence $u_n\to u$ uniformly and weakly in $H^1$, the knot sets converge to a closed $K$ containing both ends, $u=W$ on $K$ and $u''=\mp1$ off $K$.
* *$K$ is null* by the tube lemma applied to $W_n$ and the limit curve $u$, as in Proposition 6.
* *Optimality.* $\int(u')^2\le\liminf J(u_n)$, and the cost of each fixed finite partition converges. So $u$ is optimal, on the window and between any two points of $K$.
* *Uniqueness.* Theorem 3 there with $p,q$ equal to the two ends, which are deterministic. Rational $e\subset(p,q)$ determine the slopes on all of $(p,q)$, so no further common points are needed. The full sequence therefore converges.
* *Counts.* After the time change that makes the rate constant, the leaf sum of Theorem 2 there gives
  $\limsup_n\mathbb E\sup|\varepsilon S-\int\rho_a(W_n-u_n)|\le C_Aa^{1/14}$ on each block, because the energy has all moments. Also $S-E_1-E_2-O(1)\le m_i'\le S+O(1)$ on a block,
  with $\varepsilon\,\mathbb EE_1\le C_A\beta+o(1)$ and $\varepsilon\,\mathbb EE_2\to0$. Let $n\to\infty$, then $\beta,a\to0$.
* *From windows to $\mathbb R$.* On the event of Lemma 5 inside the window, the window curve and $u^*$ share $t_i^*$. That proof uses only knots in the two buffers, and those exist for the window problem as well. So the curves agree between two such points, and the window local times converge to $\mu$ as $r\to\infty$.

The interchange of limits is then sound: $n\to\infty$ for fixed $r$ and lag $k$, error $O(e^{-c\sqrt r})$ uniform in $n$, then $r\to\infty$, then the sum over $k$ by domination.
The radius $r$ is fixed here and was $\lceil\log^3n\rceil$ in section 5. Use another letter.

**8. Proposition 5.**

* Add the cuts one at a time from left to right. Each step changes $m$ only up to the nearest common decoupling block or the previous cut. This gives the $L^2$ bound $O(N_0^{1/2})$ per cut and the decorrelation. Then $\operatorname{Cov}(\text{change},N)=\sum_B\operatorname{Cov}(\text{change},N_B)=O(N_0)$, summable over blocks $B$.
* For one window, $(\varepsilon m,\varepsilon(N-\mathbb EN))$ converges jointly to local time and increment with uniformly integrable squares. So the covariance tends to that of the limits, which is zero by (5).
* *Conditional variance.* Section 7 gives $\operatorname{Var}(m_1\mid N=n)/n\to\operatorname{Var}G_1-\operatorname{Cov}(G_1,H_1)^2$, where $(G_1,H_1)$ is the limit of $(m_1-\mathbb Em_1,N_1-\mathbb EN_1)/\sqrt n$. This holds because the law given $N=n$ has a bounded weight that converges uniformly.
  Replacing $m_1,N_1$ by $m,N$ costs $O(\sqrt\eta)$ in every term. This line is missing and should be written.

**9. Flat pieces.** The variance formula shows that $f'\ne0$ almost everywhere is needed for $\operatorname{Var}m\sim vn$ only if $v\ne2-\pi/2$. The normal limit does fail on flat pieces in any case. *Repair:* say this, or restrict the sentence to the normal limit.

## What I rederived

**Section 6.**

* *Lemma F, stage one.* Reaching zero over distance $\gamma^{1/2}$ costs $\gamma^{3/2}(1+\frac1{12})$. The remaining bins cost $O(D_0\gamma^4+K_1\eta^2\gamma^3)$. So bins are at most $C\gamma^{1/2}$ long with $C$ absolute, and $J_1,J_2$ contain knots.
* *Stage two.* From height $\gamma^2$ over distance $\gamma$ the cost is $O(\gamma^3)$. In $J$ there are $K_1\gamma^{-3}$ subintervals, each costing $O(\eta^2\gamma^6)$ with bins of length $O(\eta\gamma^2)$, one of them across $F_I$. Total $C\gamma^3(1+\eta^2K_1)$, as claimed.
* *Bad subintervals.* Without knots in $I\setminus F_I$ one bin covers $(1-\eta)\gamma^2/2$. This costs $c\gamma^6$ also when a bin covers many $I$. The share is at most $C(1/K_1+\eta^2)$.
* *The net.* On the other $I$ the curve moves by $O(\gamma^{5/2})$. After scaling by $\sqrt d\,\gamma$, the crossing lemma applies with energy $O(\gamma^3)$, height at most its constant, and jump $\varepsilon/(\sqrt d\,\gamma)\to0$.
  It holds for all curves at once, so the level may depend on the data. The net needs time $C\sqrt d\,\gamma^2\ll\eta\gamma^2$. The order $K_1,\eta,d$, then $\gamma$, then $\varepsilon$ is consistent, and $c_1$ depends on the first three only.
* *One crossing per bin.* No crossing jump is at a knot, with either count. Between two crossings $u-W$ rises through zero continuously, so $0<z<ab$ somewhere and the split gains strictly. The reflection for $\beta<0$ is right.
* *No cancellation.* Given $\mathcal G$ the rest of $m$ is constant by factorization, so nothing outside the slot can compensate.
* *Order.* $cn^{1/3}$ good superblocks, each with conditional variance $cN_0$. The argument covers the largest and the smallest count.

**Section 7.**

* After truncation the dependence **is** of finite range. $m_i'$ is a function of blocks $i-r,\dots,i+r$, and $e^{-c\sqrt r}=e^{-c\log^{3/2}n}$ beats every power of $n$, also after the factor $\sqrt n$.
* The Wasserstein bound for dependency graphs, $D^2\sigma^{-3}\sum\mathbb E|X_i|^3+CD^{3/2}\sigma^{-2}(\sum\mathbb EX_i^4)^{1/2}$ with $D\asymp r$, gives $r^2n^{-1/6}$ and $r^{3/2}n^{-1/6}$. Fourth moments suffice, and Lemma E supplies them.
* The weight $\Pr(N-N_1=n-N_1)/\Pr(N=n)$, its bound $C\eta^{-1/2}$, its uniform limit, and the variance bound for $m_2$.

**Section 8.** $N_0/\ell=nf$, identity (5), and independence: minimizers for $W$ and its bridge have the same knots, so the local time is a function of the bridge. For the Brownian path this gives independence.
$v>0$ follows from section 6 for one density, and $v$ is defined without $f$. $\beta<0$ is covered by $W\to-W$ and symmetry of Brownian motion.
The heuristic $(nk)^{1/3}$, the covariance $\frac13\mathbb Em$ and the correction $-(\mathbb Em)^2/(9n)$ are right as computations.

**Sections 9 and 10.** The end-point derivative $n(f-\bar f)^2$ is bounded in local units and the saving in step (ii) dominates it, so the sketch for $C^1$ densities is plausible.
I looked for a counterexample to $\operatorname{Var}m\sim vn$ with $I(f)=\infty$. For tails $1/(x\log^px)$ and for the flat shells of general-densities.md, the places where the local picture fails give $O(n^{1/p})$ or $O(n^{1/a})$, which is $o(n)$. So the expectation stands, as an expectation.

## Numerical checks

* The pooled table in section 10 is reproduced from `runs.csv`, including 0.392 (0.012) for $n\ge3000$. For $\beta=0$, $n=400$ the birthday law gives mean 1.237 and variance ratio 0.408, as stated.
* Poisson model, density $1/2+x$, heights divided by $n$, own samples with the solver of `countlaw.cpp` (not certified optimal):

| $n$ | Design | Fits | Simulated covariance (SE) | Predicted $\frac13\mathbb Em$ |
|---:|---|---:|---:|---:|
| 300 | $N$ Poisson | 8000 | 8.8 (2.1) | 11.8 |
| 1000 | $N$ Poisson | 6000 | 10.3 (7.6) | 24.1 |
| 4000 | $N$ Poisson | 1200 | 188 (68) | 56 |
| 1000 | $N=n\pm4\sqrt n$, slope times $n$ | 3000 | 23.1 (2.7) | 22.9 |
| 4000 | same, **stopped early** (1000 planned) | 684 | 11 (24) | 55 |

  The second design is far more precise and agrees with the prediction at $n=1000$. The two results at $n=4000$ miss it by about 1.8 standard errors in opposite directions, so they decide nothing. No verdict rests on this table.
  It concerns the heuristic size only. Proposition 5 needs just $\operatorname{Cov}(m,N)=o(n)$.

## Taken on trust

* Theorem 1, Lemmas A to E, section 5, and the numerical claims about coupling in section 11.
* The draft's tube and crossing lemmas, and the uniqueness and tube comparison in mean-constant.md, whose hypotheses I checked against their use here.
* Standard facts: Donsker's theorem, local limit theorems for Poisson paths kept in a strip, Stein's bound for dependency graphs.

## Summary

The lower bound, both central limit theorems, the limit $v$ and Proposition 5 hold, conditional on sections 1 to 5. Issues 1, 2 and 7 should be written into the note, the rest is a line each.

## Second pass

Recheck of the rewritten arguments in sections 6 and 8 listed in section 12 of the note. Section 7 at fixed $n$ is left to the other referee and is used here as stated.
Line numbers are avoided, since the note may still move. The verdicts above concern the first version.

**Verdict: all repairs are correct. Issues 1 to 5 and 7 to 9 are resolved** (6 is with the other referee). No new gap. Four clarifications are listed at the end, none of which changes an argument.

| Item | Verdict |
|---|---|
| Superblocks, guards only outside | Correct |
| Estimate (6), two extra windows at the ends of the slot | Correct |
| Bins between a forced knot and the slot | Correct |
| Goodness is $\mathcal G_0$-measurable, independence at fixed $n$ | Correct |
| $A_1\subset A_2$, two values | Correct |
| Number of good superblocks given $N=n$ | Correct |
| Window limit | Correct, one sentence worth adding (b) |
| From windows to the line | Correct, needs two common points on each side (c) |
| Four steps of Theorem 4 | Correct |
| Proposition 5, cuts at block boundaries, conditional variance | Correct |

**Superblocks.** $D_0\approx4\sqrt{C_1+sR}$ grows like $\sqrt R$, so $R\ge D_0+1$ is possible, and $B_1$ comes before $R$. The slot starts and ends at the height of the outer parts of the two shapes up to $O(1)$, so $\tau_a,\tau_b$ differ in height by $O(1)$ and
one $B_0=C_1+sR+O(1)$ serves for both. In Lemma C the midpoint of a bin covering $[2,R]$ sees end heights inside the superblock (at most $B_0$) or outside (at most $B_0+B_1+1+s'$). No guard inside is needed.

**Estimate (6).** Given the values at integer distances the units are independent bridges, conditioned on staying in $[-1,1]$, which has probability bounded below. The first half has density
$p_{1/2}(\cdot,z_{k+1})/p_1(z_k,z_{k+1})\le C$, and the second half likewise from its end. The two halves are dependent, but Lemma E uses only marginal moments (Hölder and Minkowski), so this is harmless.
Every closed stretch of length $D_0$ in the slot holds a knot. A bin starting in the middle third of a window lies between a knot of the first and a knot of the last third.
At the ends: bins starting in the first $D_0$ units lie between the first knot of the slot and a knot of the third stretch. Bins starting in the last $D_0$ units lie between a knot two stretches earlier and the last knot of the slot, except one that leaves the slot.
So the extra windows work and add at most one bin. There are at most $\Lambda/D_0+2$ windows, each contributing $C(D_0)/\varepsilon$, so $C_2$ does not depend on $\gamma$, nor on the slot count.

**Outside the slot.** The last knot before $\sigma_1$ is at least $R-D_0\ge1$ from $\tau_a$, so Lemma E applies to the chain between them. The same holds for $\tau_b$ and the first knot after $\sigma_2$. One straddling bin on each side gives $+2$. $Y_a,Y_b$ do not see the slot.

**Conditioning.** Heights across a slot are known from its count, so the guards at times outside the $A_2$-slots are $\mathcal G_0$-measurable. Inside such a slot the height is within 1 of its start, which gives $B_1+1$. The superblock's own slot does not enter its guards.
The set of slots revealed later is $\mathcal G_0$-measurable, so the others keep their conditional law. For fixed $n$ the same product law holds. Between two good superblocks everything is $\mathcal G$-measurable, including paths in bad slots.

**Two values.** $4\gamma\le\frac12$ gives $A_1\subset A_2$. $\Pr(A_1\mid A_2,y)\ge c(\gamma)\varepsilon/(C\varepsilon)$ uniformly for $|y|\le\gamma/2$. The gap between the two values is at least $(2C_2\Lambda+K)/\varepsilon$ for small $\gamma$, since $K$ and $C_2$ are chosen before.

**Number of good superblocks.** The factor $p_1$ appears in the main term and in the guard term, because outside increments are independent of the superblock in the Poisson model. So $B_1$ can be chosen although $p_1$ depends on $B_1$ through $R$ and $\gamma$. $C_0$ depends on $f$ only.

**Window limit.** Rederived.

* *Null set.* The set $\{W=u\}$ lies in $\{|W_n-u|\le a\}$ for all large $n$ of the **full** sequence, and the tube bound is uniform over curves. $Y_n'$ is tight, so $\liminf Y_n'<\infty$ almost surely. This is what allows a subsequence that depends on the sample.
* *Uniqueness* with deterministic $p,q$ is Theorem 3 of mean-constant.md verbatim. So every subsequence has the same limit, sample by sample, and no measurable selection is needed.
* *Counts.* Observations in bins with $|u'|\ge c/\varepsilon$ number at most $C\int(u')^2$, so $\varepsilon\,\mathbb EE_2\to0$. At most one bin that meets $B$ starts before it. Fatou turns $C_Aa^{1/14}$ into the Cauchy property. On the Skorokhod space $\varepsilon m_B\to\mu^A(B)$ in $L^1$, which gives joint convergence for several $B$ and several windows.
* The largest and the smallest count have the same limit, since the bounds hold for every minimizer.

**Theorem 4.** (1) uses $\Pr(m_i\ne m_i^{(w)})\le Ce^{-c\sqrt w}$ and fourth moments, for the decay with windows of radius $k/3$. (2) follows from the joint $L^1$ convergence and higher moments. Arbitrary $x_n$ gives uniformity in $i$.
(3) $L^2$ convergence of the window local times as $w\to\infty$ follows from convergence in probability and $L^p$ bounds uniform in $w$. (4) $\sum_k\operatorname{Cov}(\mu(\text{block }0),\mu(\text{block }k))=\lim\operatorname{Var}\mu[0,bT]/T=bv$, and a block has physical length $b\ell$.

**Proposition 5.**

* A cut at a block boundary is more than one unit from every possible $\tau_j$, so Lemma E applies from the cut to the forced knot. A forced knot outside block $j$ does not disturb Lemmas A and C. So both problems share $\tau_j$, and the change is local.
* $\Delta$ minus its local version has $L^2$ norm at most $CN_0^{1/2}e^{-c\sqrt k}$, and $N_B$ has standard deviation $O(N_0^{1/2})$. The sum over blocks is $O(N_0)$ with a constant independent of $T$.
* For fixed $T$ there are $O(n^{1/3}/T)$ windows with covariance $o(N_0)$ each, so $o(n)$ in total. The limit is zero because $u^A$ commutes with adding a drift, so the local time is a function of the bridge.
* *Conditional variance.* $\operatorname{Var}(H_1+H_2)=1$ gives the formula. $m_1$ is independent of $N-N_1$, so $\operatorname{Cov}(m_1,N_1)=\operatorname{Cov}(m_1,N)$. The bound on partial sums gives $\operatorname{Var}m_2\le Cn^{2/3}(C\eta n^{1/3}+2r)\le C\eta n$ for large $n$, and Cauchy–Schwarz gives the errors $O(\eta^{1/2}n)$.

**Clarifications, optional.**

* (a) $K$: say "a quarter of the probability of the two shapes **with their height bounds**", since goodness asks for both. Let $\Lambda$ be an integer, so that the last piece is a full unit.
* (b) Null set: add that the inclusion holds along the full sequence and that $\liminf Y_n'<\infty$ almost surely.
* (c) From windows to the line: slopes agree only strictly between two short intervals $S_i$, so the proof of Theorem 3 needs **two** common points on each side of $B$. This also has probability tending to one.
* (d) $K$ now denotes a constant, the leaf variable in Lemma E and the knot set. Another letter for the constant would help.

*Relied on in this pass:* Lemmas A to E and the bound on partial sums in section 5, steps 1 to 3 of section 7, and the quoted parts of mean-constant.md.
