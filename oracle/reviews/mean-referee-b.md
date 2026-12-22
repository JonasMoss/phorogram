# Referee report B on `mean-constant.md`, sections 4, 5 and 6

Scope: Definition and Facts of section 4, Lemma 5, Theorem 3, Proposition 6, Corollary 7.
Sections 2, 3 and 7 were read only for the interface.

## Verdict

**Correct after the small repairs below.** I found no fatal error and no gap in the chain used for Theorem 1.
One statement is broader than its proof: Proposition 6 for coarse grids when $f$ has jumps (issue 1).
Theorem 1 does not use that range. The other issues are omitted details that I could fill in.

## Issues

| # | Where | Severity | Issue |
|---|---|---|---|
| 1 | Prop. 6, grids with $G/T\to\infty$ | Gap in the stated generality, not used by Theorem 1 | Energy bound fails for discontinuous $f$ and $T\ll G\ll T^2$ |
| 2 | Prop. 6, "$K$ is null by the tube lemma" | Minor | The passage to the limit needs an argument |
| 3 | Lemma 5, comparator | Minor | Equal steps fail when $p$ is very close to 0, or $q$ to 1 |
| 4 | Section 4, Facts | Minor | "Closed null sets" needs an $H^1$ condition |
| 5 | Prop. 6, Identification | Minor | Uniqueness gives a function of $W$ only after a coupling step |
| 6 | Prop. 6, Tightness | Minor | One window near $t_0$ does not show that $K$ is unbounded, and the bound is not uniform in $\gamma$ |

**1. Coarse grids and jumps of $f$.** $\mathcal F$ allows jumps. A grid need not contain them. The bin across a jump then costs
order $n/G$ in $nL$ at typical grid offsets. If $T\ll G\ll T^2=n^{2/3}$ this is much larger than $T$. So
$\mathbb E\int(u_n')^2=O(T)$, the first line of the tightness proof, is false there. The conclusion may still hold, by a
comparison away from the jumps, but this is not written.
*Repair:* assume $G\ge cn^{2/3}$, or $G/T\to\infty$ and $f$ continuous. Theorem 1 uses $G\ge D_nn^2$, where the cost per jump is $O(n/G)=O(1/n)$.

**2. $K$ null.** The limit curve depends on $W$, so Fubini or Cameron–Martin for a fixed curve is not enough.
Also, the energy of $u_n^\circ$ on a short interval may exceed that of the limit. *Repair:* apply the tube lemma to the limit curve
$u$ itself, not to $u_n^\circ$. This is allowed because the lemma holds for all curves at once.
On an interval $I$ of length $b$ with $\int_I(u')^2\le1$, scaling gives
$|\{t\in I:|Z_n^\circ-u|\le a\}|\le Q_{n,I}\sqrt b\,a$ for $a\ge1/T$.
Let $n\to\infty$. Fatou gives $|\{t\in I:|W-u|<a\}|\le\sqrt b\,a\liminf Q_{n,I}$, which is finite a.s. Let $a\to0$.
A bounded window has finite energy, so some dyadic level has energy at most one on every cell. There are countably many cells.

**3. Comparator.** If $0<|p|$ is tiny, a separate step from $p$ to 0 can cost $\gamma_0^2/|p|$, which is not small.
*Repair:* fix a step $\delta$ before $\gamma_0$. If $|p|<\delta$, bridge directly from $p$ to $t^*$. Otherwise use steps in $[\delta,2\delta)$.
Do the same at $q$. Then $\kappa'\to0$ uniformly in $p,q$ when $\rho,\delta\to0$ and then $\gamma_0\to0$.
Also note that $\rho$ must be much smaller than $y_0^{3/2}$: step 3 has a margin of about $2\cdot10^{-9}$, and the term
$(1-(1-4\rho)^3)/48\approx\rho/4$ has to fit in it. $\rho=10^{-8}$ is too large, $\rho=10^{-10}$ works. The stated order of constants allows this.

**4. Facts.** For a closed null $K'$, the sum over gaps is the limit of finite partitions only if $W|_{K'}$ extends to an $H^1$ function.
Otherwise it can miss increments of $W$ on $K'$. *Repair:* add this condition. Every set used in the proof satisfies it:
$K\cup\{x\}$, $K$ with the knots in $S$ replaced by $t^*$, $W+hE$ on $K$, and $K_1\cup K_2$ (where $W(p)+\int_p s$ is the extension).

**5. Identification.** *Repair:* take two subsequential limit laws of $(U,W,u)$ and couple them conditionally independently given $(U,W)$.
Both curves are ground states of the same $W$, so they agree a.s. Hence each is a function of $(U,W)$, and the function is the same.
The exceptional set in Theorem 3 depends on $W$ only, so this is legitimate. The same step gives conditional independence at two places.

**6. Tightness.** *Repair:* apply the same energy bound to $[t_0+R,t_0+2R]$ and its mirror image, for every $R$.
On $\{|\gamma(U)|\ge c\}$ the probability of no knot is at most $C/(c^2R^2)$ in the limit. Then let $R\to\infty$ and $c\to0$, using $f'\ne0$ a.e.
If the fitted height on the window is not close to $f(x_0)$, the energy is of order $T^2R$, so this case only helps.

## What I rederived

**Section 4.**
- $u''=-\gamma$ with $\gamma=f'/f^2$, the gap cost $(\Delta W)^2/h+\gamma^2h^3/12$, the monotone limits of $Q$ and $B$, and the scaling to $\gamma=1$.
- *Accumulating knots are harmless.* No step assumes locally finite $K$. Lemma 5 uses only the first and last knots in the compact set
  $K\cap S$ and the last knot in $K\cap[p,0]$. These exist because $K$ is closed. Theorem 3 uses only that $K$ is null.

**Lemma 5.** All steps hold.
- *Order of constants.* $y_0,\Lambda$, then $B_1$ (guards only), then $L_0$, $M$, $\rho$, (step $\delta$), $\gamma_0$. No constant depends on a later one.
- *Positive probability.* The three pieces around the tip use independent increments. The cone near the tip follows from
  infinite slopes at a Brownian minimum and scaling. The drop inside the tip interval is $O(\sqrt r)\ll y_0$, so $y^*\in[y_0,2y_0]$ is compatible.
- *Buffers.* Adding $x$ pays exactly when $|W(x)-\text{chord}|<A_1A_2/2$. The gap may be arbitrarily long, and the guards cover this.
- *Steps 1–3.* At an outer knot $W(a_0)>y^*/2$ forces $a_0>0$. Minimizing over $|t_0|$ gives $0.1178\,y_0^{3/2}$, above the claimed $0.07\,y_0^{3/2}$,
  and $0.07\,y_0^{3/2}=2.21\cdot10^{-9}>16y_0^2=1.60\cdot10^{-9}$.
- *Step 4 gives the same point, not a nearby one.* The height penalty is at least $\frac45y^*\Lambda|c-t^*|\ge2.4\,|c-t^*|$ and the gain from moving
  is at most $2|c-t^*|$. The point $t^*$ is defined from $W$ alone. Replacing all knots in $S$ also handles infinitely many knots there.
- *Outside influence.* The argument uses only $p,q\in K$ in the buffers, so it holds for every ground state at once.
- *Ergodicity.* $\mathcal A$ is an event of the increments, which are ergodic under integer shifts. Positive probability gives infinitely many $i$ on each side.

**Theorem 3.** Correct. The order of quantifiers is the right one:
- $i,j,e$ are fixed first. $t_i^*,t_j^*$ depend only on increments in $S_i,S_j$, so they do not change with $g$, and they are independent of $g$.
  Whether $i,j$ are coalescence places does depend on $g$, but this is used only after the a.s. statement for all $i<j$ and $e$.
- $\varphi$ is the infimum over partitions with rational interior knots, so it is measurable in $(W^\perp,g)$. It is finite.
  $\varphi-|e|g^2$ is concave because $\sum(\Delta E)^2/h\le|e|$. Hence differentiability at the actual $g$ holds a.s. by Fubini.
- The quadratic of a ground state touches $\varphi$ from above. So $\int_es_K$ is determined by $W$ for all rational $e$, which gives $s_{K_1}=s_{K_2}$ a.e.
- *Slopes to knots.* $W(t)-W(p)=\int_p^ts$ on both knot sets, because both are null. So the union keeps $Q$ and strictly lowers $B$ unless $K_1=K_2$.
  This gives equal bins, not just equal derivatives.

**Proposition 6.** Correct with repairs 1, 2, 5 and 6.
- The improvement survives at finite $n$: lower semicontinuity goes in the needed direction for the old cost, and only finitely many new terms converge.
- Packing: a good set of expected measure at least $\delta'T/2$ contains at least $c\delta'T/R$ disjoint windows in expectation. Each replacement lies between two
  existing knots, so the improvements add. This gives $\mathbb E(L-L^*)\ge c\,n^{-2/3}$, a contradiction. For grids one improvement suffices.
- $f$ varies by $O(1/T)$ in a window. Places near breakpoints or zeros of $f'$ have vanishing probability. No uniformity near zeros of $f'$ is needed.
- Conditioning on $N(T)=n$ does not change the local limit, also jointly at two places.

**Corollary 7.** Correct. $\rho_a(\gamma^{-1/3}x)=\gamma^{1/3}\rho_{a\gamma^{1/3}}(x)$ gives $\lambda_a$. The second moment tends to $\lambda_a^2$, hence $L^2$ convergence.
The sign for $\gamma<0$ does not matter because $\rho$ is symmetric.

I also checked the remark in section 8 that $u^*$ between two coalescence points depends only on $W$ between them. It holds, by gluing minimizers and Theorem 3.

## Numerical checks

Independent code. Dynamic programming over knots on a time grid (Brownian) or at observations with either count (sample).
$\tilde X=\gamma^{1/3}(Z-u)$ at random places. Points on one path are dependent. I did not compute standard errors.

| | paths | mean | SD | $\Pr(\tilde X>0)$ | $\mathbb E\rho_{0.4}$ | $\mathbb E\rho_{0.2}$ | $\mathbb E\rho_{0.1}$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Brownian, step 0.004 | 400 | -0.065 | 0.706 | 0.501 | 0.630 | 0.647 | 0.660 |
| Brownian, step 0.001 | 150 | -0.086 | 0.731 | 0.492 | 0.607 | 0.613 | 0.606 |
| $f=1/2+x$, $n=10^4$ | 150 | -0.082 | 0.728 | 0.495 | 0.604 | 0.612 | 0.603 |
| $f=3/4+x/2$, $n=10^4$ | 100 | -0.058 | 0.744 | 0.512 | 0.584 | 0.590 | 0.588 |
| $f=1/2+x$, $n=3\cdot10^4$ | 25 | -0.045 | 0.707 | 0.519 | 0.614 | 0.609 | 0.583 |

- The rows agree to within a few hundredths, as Corollary 7 predicts, and $\omega(a)\approx0.6$ fits the simulated $\kappa\approx0.6$.
- *Coalescence.* On $[0,40]$ I solved each path with pinned ends and with ends shifted by $+4$ and $-4$. In all 550 paths the two solutions shared
  exact knots and were identical between the first and last shared one. The first shared knot was on average 6.8 from the end, at most 22.8.
  This supports coalescence. It does not test the event $\mathcal A$, which is far too rare to simulate.
- The sample programs are near-minimizers only. Their occupied counts are far below $\kappa I(f)n^{2/3}$ (ratio 0.14 to 0.18), because
  few optimal knots sit at observations. This is allowed by part 2 of Theorem 1, and is no test of $\kappa$.

## Taken on trust

- The tube lemma, its moments, and the comparator bounds in the draft. I read them but did not re-prove them.
- Section 3 (Theorem 2) and section 7, which are with the other referee. So this report does not certify Theorem 1 as a whole.
- Standard facts: Donsker's theorem (also conditioned on $N(T)=n$), Skorokhod representation, Brownian behaviour near a minimum, ergodicity of increments.

## Summary

Lemma 5, Theorem 3 and Corollary 7 are correct as argued, with a small fix to the comparator in Lemma 5.
Proposition 6 is correct for near-minimizers and for the grids used in Theorem 1. Its statement for all grids with $G/T\to\infty$ should be
restricted to $G\ge cn^{2/3}$ or to continuous $f$. The remaining repairs add missing sentences and change no result.

## Second pass

I reread only the changed parts of sections 4 and 6 and of Lemma 5, plus the new comparator in section 3, because Proposition 6 now depends on it.

**Verdict: all repairs are correct. No open issue remains in sections 4 to 6.** This replaces the repairs asked for above.

| Item | Verdict | What I checked |
|---|---|---|
| Closed null sets (section 4) | Resolved | If $v\in H^1$ equals $W$ on $K'$, the finite costs are projections of $v'$ and converge to the gap sums. All listed sets have such a $v$ |
| Comparator in Lemma 5 | Resolved | No step is shorter than $\delta$. The cost is at most $\frac1{48}+16y_0^2+\kappa'$ uniformly in $p,q$ |
| Order of constants | Consistent | See below |
| Prop. 6, data-dependent $G\ge c_Gn^{2/3}$ | Resolved | See below |
| Tightness, windows $[R,2R]$ | Resolved | The energy without a knot is at least about $c^2R^3/12$, or of order $T^2R$. If the limit $K$ misses a compact window, so does $K_n^\circ$ for large $n$. So the bound passes to the limit for every $R'\ge R$, and then $c\to0$ |
| $K$ null | Resolved | Scaling gives $\sqrt b\,a\,Q$ for $1/T\le a\le\sqrt b$. Using the limit curve avoids any energy bound for $u_n^\circ$ on small cells. Both uses of Fatou go in the right direction |
| Coupling | Resolved | Conditionally independent and equal implies a function of $(U,W)$. The null set of Theorem 3 is a null set of $W$ for each $\gamma$, so Fubini over $U$ applies. Independence of $W,W'$ then gives the claim for two places |

**Order of constants.** $y_0,\Lambda,B_1,L_0,M,\rho,\delta,\gamma_0$ is consistent. $\delta$ may depend on $L_0$ and appears only in the comparator, not in $\mathcal A$.
$\gamma_0$ comes after $\delta$ because the buffer steps cost up to $32L_0\gamma_0^2/\delta^2$. The buffer argument needs only $\gamma_0\le1$.
The margin $0.07\,y_0^{3/2}-16y_0^2=6.1\cdot10^{-10}$ is stated correctly. To leading order $\kappa'$ contains $(\rho+\delta)/8$,
so $\delta$ must be small compared with $y_0^{3/2}$, just like $\rho$. The text covers this by "$\kappa'\to0$", but it could say so where $\delta$ is chosen.
Exact arithmetic with $B_1=5$, $L_0=100$, $M=10$, $\rho=10^{-11}$, $\delta=10^{-10}$, $\gamma_0=10^{-18}$ satisfies the buffer inequality and leaves a
positive margin in step 3 for all tested $p$, including $p=0$ and $|p|=10^{-30}$. With $\delta=10^{-7}$ it fails.
($B_1=5$ is only an example. I did not check that it gives the guards probability $1/2$.)

**Data-dependent grids.** Snapping moves knots by $O(T^{-2})$, so widths stay comparable to $1/T$. A breakpoint adds at most $Cn/G\le CT/c_G$.
The bound on $\Delta Z$ is by oscillations on fixed intervals, so it holds for all $G$ at once. This gives $\mathbb E\int(u_n')^2\le CT$ for random $G$.
In the contradiction, the knots $p_n,q_n$ already lie on the selected grid, and the interior points of $P$ move by at most $C/(c_GT)$ in $t$.
The new costs converge uniformly over all such roundings, since $Z_n^\circ\to W$ locally uniformly. So the dependence of $G$ on the data does no harm.

Optional wording only: mention $\delta\ll y_0^{3/2}$ next to the same condition on $\rho$.
Still on trust: the tube lemma with its moments, and the parts read by referee A.
