# The constant $c$ in $\sqrt r(\varphi(r)-C)\to c$

**Status.** An independent AI agent [reviewed both corollaries to Proposition 11 and Proposition 12](../reviews/histogram-constants.md#grid-correction-and-tracking). All three use the [upper bound on $C$](brownian-constant.md#3m-following-one-chain-of-hull-contacts), whose numerical review is partial. An AI agent [reviewed Proposition 11](../reviews/histogram-constants.md#review-of-section-3h-and-proposition-11). Two AI agents [independently refereed Propositions 9 and 10](../reviews/histogram-constants.md). No human has read these additions. The following review covers the earlier text only. The proofs in sections 2, 4 and 5 are on paper. One referee, also an AI agent, has read them ([report](../reviews/constant-c-referee.md)) and found no error that breaks a claim. Its repairs are included here. No human has checked them. Section 2 and parts of sections 4 and 5 use the uniqueness of the ground state and Lemmas 9 to 14 of [limit-constants.md](limit-constants.md), which are refereed but not in Lean. Section 3 is a simulation, and its error contains a judgment on an extrapolation. The formula relating $c$ to `kinkLim` is in Lean. The numerical bounds are not. Code and output: [sim/constc](../sim/constc/README.md).

## 1. Results

Notation as in [limit-constants.md](limit-constants.md). A partition $K$ of $[0,\ell]$ has bins of length $L$, slopes $s=\Delta W/L$, and at an interior knot $p$ the kink $\kappa_p=s_{p+}-s_{p-}$ and $\lambda_p=L_{p-}+L_{p+}$. $F(K)=\sum(\frac{L^3}{12}+\frac{(\Delta W)^2}L)$, with the bias part $\sum\frac{L^3}{12}$ and the noise part $\sum\frac{(\Delta W)^2}L=\sum s^2L$. $K_r$ is an optimal chain with knots in $\frac1r\mathbb Z$, and $\beta(r)=\lim_\ell\frac1\ell\mathbb E\sum_{K_r}|\kappa_p|$ (a lower or upper limit will do, with $\ell_r\ge r$ chosen so that the mean at $\ell_r$ is within $\frac1r$ of it). $(K_0,c_0)$ is the ground state, $s_0=c_0'$, $\mathcal K$ the set of isolated points of $K_0$, and $\beta=\mathbb E\sum_{p\in\mathcal K\cap[0,1)}|\kappa_p|$. $\gamma=-\zeta(\frac12)/\sqrt{2\pi}\approx0.58260$.

| | Statement | Basis |
|---|---|---|
| A | $c=0.152\pm0.005$, $\beta=0.1305\pm0.004$ | **Simulation**. The sampling error of $\beta$ is $0.0005$, the rest is my range for the limit $r\to\infty$ and then $\rho\to0$ |
| A | optimizing over cell ranges gives $c\approx0.153$, $C\approx0.220$ | **Simulation**, section 3, route 3. See [Proposition 10](#route-3-optimize-over-the-entire-range-of-each-cell) for convergence without a rate |
| A | a second route, through differences of $\varphi$: $c=0.151\pm0.015$ | **Simulation**, same paths, no kinks used |
| B | the plain optimal chain has the same $\beta$ as the penalized limit: $\beta(r)\to\beta$ | **Paper**, section 2, with the uniqueness of the ground state |
| B | $ds_0$ consists of atoms at isolated knots, and neighbouring isolated knots have kinks of the same sign | **Paper**, section 2, same basis |
| B | $\beta(r)-\beta$ is of order $r^{-1/5}$ | **Conjecture**. The simulation is compatible with this rate if the model includes a second term |
| C | $0.0094<c\le2\gamma<1.1652$ | **Lean**, [`lawC_between`](../lean/SmallConstant/Main.lean), [`lawC_formula`](../lean/SmallConstant/Main.lean) |
| C | $c>0.01005$ | **Paper**, Proposition 9 with $C>0.11826$. Does not use the ground state |
| C | $c>0.034318$ | **Computer-assisted**, [averaged test](#averaging-the-bounded-test) with sections 3m and 3i of the Brownian note |
| C | $c<1.16475$ | **Computer-assisted**, [Proposition 12](#an-explicit-gap-below-the-upper-bound), with the uniqueness of the ground state |
| C | $\beta$ is the derivative at $0$ of the optimal cost with a price on kinks | **Paper**, section 5, with the uniqueness |
| C | the excess $cr^{-1/2}$ is half bias and half noise, in the mean over $r$ | **Paper**, section 5 |

**Simulation.** The estimate $c_H\approx0.15$ in [limit-constants.md](limit-constants.md) agrees with the three estimates in section 3. Repeating the original fit with the larger data set gives a lower estimate of $0.135$.

## 2. The plain chain has the same $\beta$

**Lean.** $c=2\gamma\cdot$`kinkLim`, where `kinkLim` is the limit of the kinks of a chain with a penalty on short bins, and the penalty tends to zero last ([`lawC_eq_zeta`](../lean/PhiFinite/ConstZeta.lean)). For the plain optimal chain Lean has only $\liminf_r\beta(r)\ge$ `kinkLim` ([`plain_kinks_ge`](../lean/PhiFinite/ConstPlain.lean)).

**Theorem 1.** $\beta(r)\to\beta$ as $r\to\infty$, and $\beta=$ `kinkLim`. More precisely, for $\ell=\ell_r\ge r$ and a random mesh point as origin, $\sum_{p\in K_r\cap[0,1)}|\kappa_p|\to\sum_{p\in\mathcal K\cap[0,1)}|\kappa_p|$ in $L^1$.

*What is used.* Theorem H and Lemmas 9 to 14 of [limit-constants.md](limit-constants.md), so also the uniqueness of the ground state, and Lemma 3 of [mesh-excess.md](mesh-excess.md): $|\kappa_p|\le\frac12\lambda_p$ in $K_r$. No penalty is used.

*Proof.* $\mathbb EF(K_r)\le\ell\varphi(r)+K$ and $\varphi(r)\to C$. So Lemma 9 applies: seen from a random mesh point, $K_r\to K_0$ as closed sets and the chord curves converge locally uniformly, in probability. The path $W^\circ$ seen from the random mesh point has the same law for all $r$. Realize it as one path $W$, and draw $K_r$ from its conditional law given $W^\circ=W$. The origin is a mesh point, so the mesh is $\frac1r\mathbb Z$ in these coordinates, as Lemma 13 needs. Pass to a subsequence with almost sure convergence. Let $S_r$ be the sum of $|\kappa_p|$ over $K_r\cap[0,1)$.

*Uniform integrability.* $S_r\le\frac12\sum_{p\in[0,1)}\lambda_p\le1+\frac12(L+L')$, where $L,L'$ are the bins that contain $0$ and $1$. $\mathbb EL^2\le\frac1\ell\mathbb E\sum L^3+o(1)$ is bounded. So $S_r$ is bounded in $L^2$, and convergence in probability is enough.

*The gaps.* Fix $\varepsilon>0$. $K_0$ is null. So finitely many gaps, the set $\mathcal G$, cover $[0,1]$ up to length $\varepsilon$. Almost surely $0,1\notin K_0$, and the gaps over $0$ and $1$ are taken into $\mathcal G$. For each $G=(a,b)\in\mathcal G$ the chain $K_r$ has knots near $a$ and $b$, and none in between. So one bin of $K_r$ tends to $G$, and its slope tends to that of $c_0$ on $G$. Call it big. The other bins of $K_r$ cover at most $\varepsilon+o(1)$ of $[0,1]$.

*Knots without a big bin.* The sum of their $|\kappa_p|\le\frac12\lambda_p$ is at most $\varepsilon+o(1)$.

*Knots of a big bin near an accumulation point $a$ of $K_0$.* Say $K_0$ accumulates at $a$ from the right and $G$ is on the left. There is one such knot $k$, the end of the big bin. Take small $\delta_1$ with $a+\delta_1\in K_0$ and a knot $q\to a+\delta_1$ of $K_r$. Between $k$ and $q$ consecutive slopes differ by at most $\frac12\lambda$, together at most $\delta_1+o(1)$. Their mean tends to the mean slope of $c_0$ on $[a,a+\delta_1]$. $s_0$ is continuous at $a$ by Lemma 11. So $\limsup|\kappa_k|\le\delta_1+\sup_{[a,a+\delta_1]}|s_0-s_0(a)|$ for all such $\delta_1$, and $\kappa_k\to0$.

*Knots near an isolated point $p$ of $K_0$.* By Lemma 12 $\kappa_p\ne0$, say $\kappa_p>0$. Let $k_1\le\dots\le k_m$ be the knots of $K_r$ near $p$. The bins outside this cluster tend to the two gaps at $p$. I show $m=1$ with probability tending to $1$. Then $|\kappa_{k_1}|\to|\kappa_p|$. Let $a_r$ be the least value of $W(p)-W(t)$ over mesh points $t$ near $p$, attained at $t_0$. By Lemma 13 $\sqrt ra_r$ and $r|t_0-p|$ are tight, and $a_r\ge0$.

* Replace the cluster by the point $p$. By Lemma 14 the cost falls by at least $2(\kappa_p-\zeta')\max(W(p)-W(k_1),W(p)-W(k_m))$, with $\zeta'\to0$.
* Then replace $p$ by $t_0$. The cost rises by at most $2(\kappa_p+\zeta')a_r+K|t_0-p|+Ka_r^2$.
* The result is a chain on the mesh, and $K_r$ is optimal. So
$$\max\bigl(W(p)-W(k_1),W(p)-W(k_m)\bigr)\le(1+o(1))\,a_r+O(1/r)=a_r+o(r^{-1/2}).$$

So all of $k_1,k_m,t_0$ are within $o(r^{-1/2})$ of the largest value of $W$ on the mesh. By Lemma 13 the values $\sqrt r(W(p)-W)$ on the mesh points near $p$ converge to $R(n-U)$, $n\in\mathbb Z$, with a Bessel process $R$ of dimension 3, and points at distance $\gg1/r$ do not count. The least of these numbers is attained once, almost surely. So $k_1=k_m=t_0$ with probability tending to $1$.

Lemma 13 is stated for the maximum $\theta_Q$ on one rational interval $Q$, while here $K_0$ chooses $p$. For $\eta>0$ finitely many $Q$ give all isolated points in $[0,1)$ that are ends of a gap in $\mathcal G$, with probability at least $1-\eta$. For each of them use Lemma 13 with $Y=1\{\theta_Q\in\mathcal K,\kappa>0\}$, and the same for $-W$. Then let $\eta\to0$.

*Sum.* Every knot of $K_r$ in $[0,1)$ is in one of the three classes. So $\limsup_r|S_r-\sum_{p}|\kappa_p||\le\varepsilon+\sum'|\kappa_p|$, where $\sum'$ is over the points of $\mathcal K\cap[0,1)$ that are the end of no gap in $\mathcal G$. By $|\kappa_p|\le\frac12\lambda_p$ this is at most $\varepsilon$. Let $\varepsilon\to0$.

*The same number.* By Theorem H of limit-constants.md $c=2\gamma\beta$ (for the identification of the Bessel-lattice mean with $\gamma$, see [Asmussen, Glynn and Pitman (1995)](https://web.stanford.edu/~glynn/papers/1995/AGP95.pdf), Theorems 1 and 2 and Lemma 6), and by `lawC_eq_zeta` $c=2\gamma\cdot$`kinkLim`. $\square$

**Corollary 2 (the measure of the slope).** $ds_0=\sum_{p\in\mathcal K}\kappa_p\delta_p$. There is no part on the accumulation points of $K_0$, not even a singular continuous one. So $\beta$ is the total variation of $s_0$ per unit length. *Proof.* The slope of $K_r$ tends to $s_0$ almost everywhere. So the total variation of $s_0$ on $(0,1)$ is at most $\lim S_r=\sum|\kappa_p|$. This is also the mass of the atoms. $\square$

**Lemma 3 (neighbours have the same sign).** If both ends $p,q$ of a gap of $K_0$ are isolated points, then $\kappa_p\kappa_q>0$. *Proof.* $W-c_0$ has no zero in the gap, since a zero could be added as a knot, with the same squares and smaller cubes. So it has one sign there. By Lemma 11 $\kappa_p>0$ makes $W-c_0<0$ on both sides of $p$, since $c_0$ is Lipschitz, and $\kappa_p<0$ makes it positive. The same holds at $q$. $\square$

So $c_0$ is convex or concave between two neighbouring accumulation points of $K_0$. A pair of long bins with a short one between them and kinks $+a,-a$ is impossible in the limit. This was the only way in which short bins could carry extra kinks of order one.

**What short bins do on a mesh.** The limit is approached slowly, from above. Heuristically: in a stretch of length $L$ where $W-c_0$ has zeros, about $\sqrt{rL}$ cells contain one. So the best mesh point there has $|W-c_0|$ of order $r^{-1}L^{-1/2}$. A knot at distance $L$ from its neighbours pays if this is below about $L^2$, by the split identity. So the short bins of $K_r$ stop at $L\approx r^{-2/5}$. There are about $L^{-1/2}=r^{1/5}$ of them, with kinks of order $L$. This gives

* extra kinks $\beta(r)-\beta\approx r^{-1/5}$, while their share of the cost is only $L^{5/2}=r^{-1}$,
* a number of bins that grows like $r^{1/5}$.

*Check* (simulation of section 3).

| $r$ | $2^8$ | $2^{11}$ | $2^{14}$ | $2^{17}$ | $2^{19}$ | $2^{21}$ |
|---|--:|--:|--:|--:|--:|--:|
| bins per unit length | 2.86 | 4.25 | 6.24 | 9.20 | 11.9 | 15.5 |
| $\beta(r)$ | 0.2454 | 0.2157 | 0.1928 | 0.1753 | 0.1662 | 0.1577 |
| $\beta(r)-0.1305$ | 0.115 | 0.085 | 0.062 | 0.045 | 0.036 | 0.027 |

The number of bins grows with the exponent $0.187$ per step, with little change from $r=2^9$ to $2^{21}$. The exponent of $\beta(r)-0.1305$ rises from $0.14$ to about $0.19$. So the extra kinks of the short bins are still 20 percent of $\beta$ at $r=2\cdot10^6$, although they vanish in the limit. They are kinks of a size like the bins next to them, not pairs $+a,-a$ of order one.

The exponent $\frac18$ in limit-constants.md came from $L\approx r^{-1/4}$. This is the stopping length for a chain with penalty $\frac1r$, or with knots that are rounded without choice. It is too pessimistic for the plain chain.

## 3. The value of $c$

**The program.** A chain on the mesh $2^{-21}$ needs only the path near a few curves. `adapt.cpp` solves the meshes $2^{-5},2^{-6},\dots$ in turn, on one path. It keeps a mesh point $k$ if the best chain through $k$ costs at most $T2^{-j/2}$ more than the optimum, and if $k$ cannot be replaced or dropped with a gain, even after a change of the heights by $2^{-j/2}$. Only the cells at the points kept are halved, with a Brownian bridge. This gives the optimal chains $K_r$ for all $r=2^j$ on the same path. At $r=2^{21}$ about $10^4$ points per unit length are left.

*Tests.* (a) 40 paths with 13 inner points against all $2^{13}$ partitions: the same optimum, bias, noise and kinks. (b) 130 paths of length 26 with all mesh points up to $r=2^{11}$: the chain is not optimal in at most 5 of 130 paths per level. The mean loss is at most $2.8\cdot10^{-5}$ per unit length, the change of $\beta(r)$ at most $6\cdot10^{-4}$, that of $\beta_{1/8}(r)$ below at most $1.3\cdot10^{-4}$. (c) $\beta(64)=0.2689(3)$ and $\beta(256)=0.2454(3)$ agree with $0.2686(3)$ and $0.2462(6)$ from `kinks.cpp`, and the differences of $\varphi$ with `multilevel.txt`.

*Runs.* $2709$ paths up to $r=2^{12}$, $755$ up to $2^{15}$ and $161$ up to $2^{18}$, each with a window of length $100$, and $35$ up to $2^{21}$ with length $50$. The short runs are control variates for the long ones. Standard errors are in brackets, in units of the last digit. The kinks are counted at distance at least 3 from the ends, where the ends still raise $\beta(r)$ by $0.00015$ to $0.0003$.

**Route 1: net kinks.** Let $\beta_\rho(r)$ be the total variation, per unit length, of the sequence of the slopes of those bins of $K_r$ that have length at least $\rho$. So a run of shorter bins counts only with its net change of slope. For fixed $\rho$ finitely many bins per unit length matter.

**Lemma 8.** For all but countably many $\rho$, $\beta_\rho(r)$ converges as $r\to\infty$ to the same number $\beta_\rho$ for the gaps of $K_0$. $\beta_\rho\uparrow\beta$ as $\rho\downarrow0$. *Proof.* A gap has the length exactly $\rho$ with positive probability for at most countably many $\rho$. For the others the bins of length at least $\rho$ in a window converge to the gaps, with their slopes. Uniform integrability needs care, since a jump between two long bins is bounded by the kinks of the whole run between them, and this run can leave the window. Let $J(p)$ be the jump of the run of $p$ and $T(p)$ the sum of $|\kappa|$ over this run, so $|J(p)|\le T(p)$. Put
$$X_r=\sum_{p\in K_r\cap[0,1)}|\kappa_p|\,\frac{|J(p)|}{T(p)}\le S_r ,$$
with the term $0$ if $T(p)=0$. Summed over all knots this is the total variation of the sequence, so $\mathbb EX_r=\beta_\rho(r)+o(1)$. $X_r$ is uniformly integrable, because $S_r$ is. Let $\rho$ be so small that gaps longer than $\rho$ occur. By ergodicity $K_0$ has them on both sides of $[0,1)$, so the runs that meet $[0,1)$ have tight length. Theorem 1 holds for every rational interval in place of $[0,1)$, by the same proof. Cut inside the long gaps. Then the sum of $|\kappa_p|$ over each run, and over its part in $[0,1)$, converges to its value for $K_0$. So $X_r$ converges in probability and in $L^1$. A smaller $\rho$ adds slopes to the sequence, and this cannot lower the total variation. The slopes of the gaps are values of $s_0$, at places that become dense as $\rho\to0$, since $K_0$ is null. So the total variation of the sequence tends to that of $s_0$, which is $\beta$ by Corollary 2. $\square$

So the order of limits is $r\to\infty$ first, then $\rho\to0$, and the second limit is monotone. $\beta(r)$ takes both at once, and this makes it slow.

| $r$ | $\beta_{1/2}$ | $\beta_{1/4}$ | $\beta_{1/8}$ | $\beta_{1/16}$ | $\beta_{1/32}$ | $\beta_{1/64}$ | $\beta(r)$ |
|---|--:|--:|--:|--:|--:|--:|--:|
| $2^{12}$ | 0.1099 | 0.1297 | 0.1427 | 0.1604 | 0.1810 | 0.1947 | 0.2073(3) |
| $2^{15}$ | 0.1086 | 0.1258 | 0.1336 | 0.1400 | 0.1501 | 0.1637 | 0.1863(3) |
| $2^{18}$ | 0.1079 | 0.1245 | 0.1306 | 0.1338 | 0.1371 | 0.1427 | 0.1705(5) |
| $2^{19}$ | 0.1081 | 0.1245 | 0.1303 | 0.1329 | 0.1352 | 0.1391 | 0.1662(8) |
| $2^{20}$ | 0.1081 | 0.1243 | 0.1299 | 0.1321 | 0.1339 | 0.1364 | 0.1615(8) |
| $2^{21}$ | 0.1080 | 0.1241 | 0.1295 | 0.1314 | 0.1328 | 0.1345 | 0.1577(8) |
| limit, by a fit from $2^{16}$ | 0.1080 | 0.1238 | 0.1290 | 0.1300 | 0.1306 | | |

The standard errors in the last row of data are $0.0005$ to $0.0006$. They are almost the same error in every entry, so differences are much better. The fits are $\beta_\rho+ar^{-e}$ with free $e$, which comes out between $0.4$ and $0.5$ for $\rho\le\frac14$. With $e=\frac25$ fixed the limits for $\rho=\frac18,\frac1{16},\frac1{32}$ are $0.1287,0.1296,0.1290$. With $e=\frac15$ they are $0.1268,0.1257,0.1214$, with residuals 2 to 7 times larger. These numbers fall in $\rho$, which contradicts the monotonicity. The fall for $e=\frac25$ is within the error, the one for $e=\frac15$ is not. So $e=\frac15$ is excluded for $\beta_\rho$. With $e=\frac12$ the limits for $\rho=\frac12,\dots,\frac1{32}$ are $0.1080,0.1239,0.1290,0.1304,0.1305$, which is monotone, with the best or nearly the best residuals. This exponent has a heuristic reason: at an isolated knot with bins $L,L'$ the mesh knot misses the height by $a_r\approx\gamma r^{-1/2}$ in the mean, and this changes $|\kappa|$ by $a_r(\frac1L+\frac1{L'})$.

The gains from $\rho$ to $\frac\rho2$ are $0.0158,0.0052,0.0010,0.0006$. So $\beta=0.1305$, and the rest beyond $\rho=\frac1{32}$ should be below $0.001$. (Heuristic reason: an isolated point at scale $\rho$ needs an excursion of $W-c_0$ of length about $\rho$ that comes back to within $\rho^2$. There are about $\rho^{-1/2}$ excursions, each has probability about $\rho^{3/2}$, and the kink is about $\rho$. So $\beta-\beta_\rho$ is of order $\rho^2$.) I give the range $0.1265$ to $0.1345$. It contains all fits with $e=\frac25$ or free $e$, the sampling error twice, and the errors of the solver. With $2\gamma=1.1652$ this is
$$c=0.152\pm0.005 .$$

*A lower bound that hardly needs an extrapolation.* $\beta\ge\beta_{1/4}$. $\beta_{1/4}(r)$ is $0.1241(5)$ at $r=2^{21}$ and has fallen by $0.0004$ in the last three doublings. This gives $\beta>0.122$, $c>0.142$, unless the function starts to fall again.

**A trap.** $\beta(r)$ alone fits $0.116+0.258\,r^{-1/8}$ from $r=2^8$ to $2^{21}$ with a residual below $0.0002$. This is a better fit than any with exponent $\frac15$ and one term. It gives $c=0.135$. It is wrong, because $\beta\ge\beta_{1/4}\approx0.124$. With two terms $r^{-1/5},r^{-2/5}$ the limit is $0.132$ to $0.136$ and with $r^{-0.1875},r^{-0.375}$ it is $0.130$ to $0.133$, with residuals $0.0003$ to $0.0005$. The number of bins supports these exponents and not $\frac18$. A good fit over 13 octaves is no evidence for the exponent here.

**Route 2: differences of $\varphi$.** Here no kink is used, only the costs. $c(r,r')=\dfrac{\varphi(r)-\varphi(r')}{r^{-1/2}-r'^{-1/2}}$ on common paths.

| $r$ | $2^8$ | $2^9$ | $2^{10}$ | $2^{11}$ | $2^{12}$ | $2^{13}$ | $2^{14}$ | $2^{15}$ | $2^{16}$ |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| $c(r,2r)$ | 0.2013(11) | 0.1920(12) | 0.1846(13) | 0.1784(12) | 0.1739(27) | 0.1728(36) | 0.1654(38) | 0.164(9) | 0.165(5) |
| $c(r,2^{18})$ | 0.1880(7) | 0.1823(9) | 0.1779(12) | 0.1749(16) | 0.1733(22) | 0.1701(31) | 0.1668(36) | 0.1663(25) | 0.169(8) |

$c+ar^{-e}$ fitted to $c(r,2r)$ for $2^8\le r\le2^{20}$, 11 degrees of freedom:

| $e$ | 0.2 | 0.25 | 0.3 | 0.375 | 0.5 |
|---|--:|--:|--:|--:|--:|
| $c$ | 0.138(3) | 0.147(2) | 0.153(2) | 0.159(2) | 0.165(1) |
| $\chi^2$ | 12.9 | 11.7 | 11.4 | 12.3 | 16.4 |

From $r=2^6$ on, $\chi^2$ is $15.6,12.0,12.7,20.2,45.3$ on 13 degrees of freedom. The best $e$ is near $0.27$ with $c=0.150$. The data do not fix the exponent: from $e=0.2$ to $0.5$ the values run from $0.138$ to $0.165$, all with acceptable $\chi^2$. I read this as $0.151\pm0.015$. The solver loses a little more on finer meshes, which can lower $c(r,2r)$ by about $0.002$. The routes agree. This is a test of $c=2\gamma\beta$, but not a sharp one: route 2 has an error of 10 percent. Both routes use the same paths and the same solver, so an error in the solver would affect both.

$c(r,2r)$ is far below $2\gamma\beta(r)$ ($0.1654$ against $0.2246$ at $r=2^{14}$). So the extra kinks of the short bins do not cost $2\gamma|\kappa|r^{-1/2}$. In a stretch with many zeros of $W-c_0$ the chain can choose among many mesh points.

### Route 3. Optimize over the entire range of each cell

**Paper, refereed by two AI agents.** The argument below uses the same ground state results as section 2. No human has read this addition.

Divide $[0,T]$ into cells of width $h$, $T/h$ an integer. Keep the true endpoints. At each midpoint allow one optional knot at any height between the minimum and maximum of $W$ in that cell. Denote the minimum total cost by $V_h$, and the sum of absolute slope changes of a minimizing polygon by $J_h$. The [range estimate](brownian-constant.md) in section 4 already controls the cost. Extra knots on a straight segment contribute **zero** to $J_h$, even if the segment crosses many cells.

**Proposition 10.** As $T\to\infty$ and $h\downarrow0$ jointly, $\mathbb E V_h/T\to C$ and $\mathbb E J_h/T\to\beta$ for any measurable choice of minimizer.

**Computing both quantities.** For fixed chosen cells an interior height is free to move both ways, so the two incident slopes agree by differentiation. All bends are at range endpoints. Between successive bends draw the straight line and add every intervening midpoint where the line meets the range. Each addition strictly decreases the cubic term and leaves the noise unchanged. Thus a shortest path on just two states per cell suffices. The edge cost is the squared height difference divided by duration plus the cubic charges of **all** gaps between hits, including the end gaps. Each such path is feasible and some path is optimal by the preceding argument. Choose ties in a fixed order for measurability.

The [solver](../sim/constc/ranges.cpp) drops a proposed continuation if the jump at its start has the wrong sign (at the upper endpoint it must be nonnegative), or violates the merge inequality for its two incident gaps. Also a missed range at time $t$ in a gap $(a,b)$ must be at distance at least $(t-a)(b-t)/2$ from the chord by the [one-split test](parabolic-excursions.md). This bounds the next hit time as the program scans the line. These tests preserve the minimum by induction over destinations. In an optimal prefix ending at a fixed height, replace the part up to its last bend by the stored minimum to that same bend. The cost stays optimal, so the replacement must pass all the tests, even in a tie.

**Proof of convergence.** Section 4 of the Brownian note gives $|\sqrt{V_h/T}-\sqrt{\inf F/T}|\le h$. Take $L^2$ norms to obtain the first assertion. For the second, view the polygon and the selected midpoints from a uniform time in $[0,T]$, centering heights by the path there. Extend the path to the line. The two-sided Brownian path seen from this time is independent of the uniform cell phase. A window of radius $R$ meets a domain boundary with probability at most $2R/T$.

Here are the changes to [Lemma 9](limit-constants.md) needed because heights may come from other times. The mean local energy is bounded by averaging $V_h$, and the probability of lying in a gap of length at least $R$ is at most $12\mathbb EV_h/(TR^2)$. Thus the tightness argument there applies, since at a knot the difference from $W$ is bounded by the local modulus of continuity at $h$. In any subsequential limit the polygon equals $W$ on the limiting closed set and is affine on the gaps. The set is null by the Brownian non-agreement property (Q5) in that note. Between any two limit knots the energy and sum of cubes are lower semicontinuous as there. For the reverse comparison, keep the approximating knots and their heights at the two ends. Any fixed finite competitor between the limit knots can be approximated by the midpoints containing its interior times, using the path heights at those times. Distinct times eventually have distinct cells and each edge cost converges. Hence exact optimality gives (5.1) of that note. Uniqueness identifies the limit.

As in section 2, couple all levels to the same centered path and pass to an almost surely convergent subsequence. The merge inequality is unchanged, so the uniform integrability, large gap and accumulation point arguments of Theorem 1 apply. Only a cluster near an isolated knot needs checking. Suppose the limiting kink at $p$ is positive. Let the first and last cluster midpoints use heights $W(p)-y_1,W(p)-y_2$ attained within their cells, and put $d$ equal to the largest distance of these two attainment times from $p$. Both $y_i$ are nonnegative and $\max y_i\ge d^{0.6}$ by Lemma 11 of that note. Both midpoints are within $d+h$ of $p$.

Replace the cluster by the single midpoint of the cell containing $p$, using height $W(p)$. Let $s_l$ and $s_r$ be the incoming and outgoing slopes at the replacement. The gain is at least
$$
 2s_r y_2-2s_l y_1+\frac{(y_1-y_2)^2}{2(d+h)}-O(d+h)
 \ \ge\ 2(s_r-s_l)\max(y_1,y_2)-O(d+h).
$$
Indeed the outer durations stay bounded away from zero and change by $O(d+h)$, the internal energy is bounded below by Cauchy–Schwarz, and the last inequality completes the square, as in Lemma 14. The slopes are bounded and $s_r-s_l\to\kappa_p>0$. Optimality forces $d^{0.6}=O(d+h)$, hence $d=O(h^{5/3})$. The same holds at a negative kink by reflection. With probability tending to one there is no cell boundary that close to $p$. Select the large gaps using only the centered path. Truncate their number of isolated ends at $m$ and the random distance constant at $D$. Apart from the two truncation errors it suffices to bound the probability of a boundary within $Dh^{5/3}$ of any such end. Drop the restriction on the random constant before conditioning on the path. The phase is uniform, so the union bound gives $2mDh^{2/3}$. Thus the two midpoints coincide with probability tending to one.

This proves convergence of the local kink sum as in section 2. Averaging the sum on a window $[0,1)$ after shifting loses at most the kinks in the first unit at the left end. Their sum is at most $1+\max L$ by the merge inequality, with $\mathbb E\max L=O(T^{1/3})$ by the cost bound. Division by $T$ proves the second assertion. $\square$

**Simulation.** The full [data](../sim/constc/ranges.csv.gz), [calculation](../sim/constc/ranges.py) and [commands](../sim/constc/README.md) use 38,144 independent pseudo-random paths. The conditional bridge extrema sampler is the one in [section 5 of the Brownian note](brownian-constant.md). It uses floating point and bisection. There is no grid of allowed heights. On 128 small instances with seven optional sites, exhaustive enumeration over four choices per site (skip, lower, upper, interior) agreed with both the pruned and unpruned programs to $1.8\cdot10^{-15}$ in cost. On the first four ten-unit prefixes of each run and resolution the two programs agreed within $10^{-9}$.

Here $r=1/h$ counts **ranges** per unit. The loss column uses the range problem. The point-grid cost $\varphi(r)$ uses just one point per cell. The $\beta$ column measures the full variation without a minimum length cutoff. Parentheses give one Monte Carlo standard error in the last digits.

| $r$ | Loss per unit | $\beta$ from ranges | $2\gamma$ times this estimate |
|---:|---:|---:|---:|
| 16 | 0.218008(68) | 0.13034(17) | 0.15187(20) |
| 32 | 0.219106(72) | 0.13187(26) | 0.15365(31) |
| 64 | 0.219561(76) | 0.13203(41) | 0.15384(48) |
| 128 | 0.219810(81) | 0.13164(62) | 0.15339(73) |

* **Base.** Use 16,384 paths of length 32 and as many of length 48, weighting by the length used. For loss subtract the pinned cost at time 10 from the one at $T$ and divide by $T-10$. Subtract the same statistic on the ordinary grid of 16 points per unit, then add back the archived multilevel estimate $\varphi(16)=0.2769467(374)$ from [section 7](brownian-constant.md). This reduces the standard error from $0.000547$ to $0.000068$, including uncertainty in the archive. The two mean differences were $-0.058896(95)$ and $-0.058963(72)$. For variation use the interval $[5,T-5)$, with no grid adjustment.
* **Changes.** Add independent estimates of successive differences on 4096, 1024 and 256 paths of length 32. Each pair uses the same Brownian path, taking unions of consecutive ranges for the coarser problem. Thus rows are strongly correlated. The last change in variation is $-0.00039(47)$. Trimming ten units at both ends instead of five gives $0.13185(85)$ at the finest level. The loss estimate without using the archive is $0.21995(55)$.
* **Extrapolation.** If the remaining error is proportional to $h^p$, add the last change divided by $2^p-1$. The four changes in loss from $r=8$ onward are $0.002200(22)$, $0.001098(23)$, $0.000455(25)$ and $0.000249(26)$. Halving the error at each step ($p=1$) gives $C=0.22006(9)$ and $c=0.15294(119)$. The sampling errors account for reusing the last change. For $p=0.75$ to $1.5$ the estimates run from $0.22018$ to $0.21995$ and $0.15273$ to $0.15314$. A slower $p=0.5$ gives $0.22041$ and $0.15230$.

The two methods use different optimizers and paths. For $C$ they
share the estimate of $\varphi(16)$. Neither the finite horizon bias
nor the remaining discretization error is included in the standard errors.

### Finer grids and longer windows

**Simulation.** The [fixed design](../sim/constc/precision.py) uses new
seeds disjoint from the preceding experiment. The primary estimate of
$C$ uses the archived $\varphi(16)$, a fresh range-minus-grid contrast
at $T=256$, then independent paired changes up to $r=1024$ at $T=64$.
Use the same ten-unit subtraction as above. Add the last change once
more for the linear extrapolation, and report sensitivity to
$p=0.5,0.75,1,1.25,1.5$. For each power predict changes to 256, 512
and 1024 from the preceding experiment's change to 128 multiplied by
$2^{-p},2^{-2p},2^{-3p}$. These predictions share the uncertainty in
the change to 128. Compare the primary calculation to the one using the
first half of each path, retaining the pairing. For $c$ report the direct
estimate from variation on the fine side of each pair and compare both
trims. No rate is assumed for variation.

**Simulation.** The [33,952 rows](../sim/constc/precision.csv.gz)
give **$C=0.219928$ (sampling SE $0.000071$)** under the linear
extrapolation. The last few changes are small enough that even the
widest spread across the five extrapolations is only $0.000021$.
The choice of window matters more. I would quote $C \approx 0.220$.

| Resolution | Paths | Change in cost (SE) | Direct $c$, trim 5 (SE) | Paired cumulative $c$ (SE) |
|---:|---:|---:|---:|---:|
| 16 | 4096 | base | 0.15173 (20) | 0.15173 (20) |
| 32 | 4096 | 0.0010577 (138) | 0.15309 (43) | 0.15296 (25) |
| 64 | 1536 | 0.0004964 (118) | 0.15263 (71) | 0.15358 (32) |
| 128 | 512 | 0.0002171 (105) | 0.15288 (120) | 0.15348 (40) |
| 256 | 192 | 0.0000972 (88) | 0.15229 (190) | 0.15312 (51) |
| 512 | 80 | 0.0000477 (61) | 0.15178 (306) | 0.15343 (60) |
| 1024 | 24 | 0.0000111 (58) | 0.15875 (650) | 0.15340 (67) |

Errors in parentheses refer to the last digits. The last column starts
at the base and adds sample means of within-path changes in $2\gamma$
times variation per unit, with the same trim throughout. This exploratory
estimate uses the same paths as the direct column. At 1024 the direct
estimate with trim 10 is $0.15940$ (SE $0.00757$). The paired change
on going from trim 5 to 10 is $0.00065$ (SE $0.00271$). The much
smaller sampling error of the cumulative estimate gives no bound on
its remaining grid or window bias.

| Power $p$ | Forecast at 256 | At 512 | At 1024 | Joint discrepancy | Extrapolated $C$ |
|---:|---:|---:|---:|---:|---:|
| 0.5 | 0.0001763 | 0.0001246 | 0.0000881 | 57.91 | 0.219944 |
| 0.75 | 0.0001482 | 0.0000881 | 0.0000524 | 28.47 | 0.219934 |
| 1 | 0.0001246 | 0.0000623 | 0.0000312 | 9.54 | 0.219928 |
| 1.25 | 0.0001048 | 0.0000441 | 0.0000185 | 2.39 | 0.219925 |
| 1.5 | 0.0000881 | 0.0000312 | 0.0000110 | 5.75 | 0.219923 |

For the vector $e$ of observed minus forecast changes, the discrepancy
is $e^t(D+vww^t)^{-1}e$, where $D$ contains the three estimated
variances of the new sample means, $v$ is the estimated variance of
the old change to 128 and $w_k=2^{-kp}$. A chi-squared comparison
with three degrees of freedom is approximate, especially with only
24 paths at 1024. Linear decay overpredicts all three changes.
The smallest discrepancy is at $p=1.25$ among those tried. These
diagnostics do not identify an asymptotic exponent.

Before extrapolation the estimate at 1024 is $0.219917$ (SE $0.000070$).
Without the grid control the linear estimate is $0.220079$ (SE
$0.000511$). The adjusted estimate on half windows is $0.219816$
(SE $0.000097$), giving a paired full-minus-half difference of
$0.000112$ (SE $0.000068$). The archive contributes $0.0000374$ in
standard error to each adjusted estimate and cancels in the difference.
Its [point solver](../sim/placement/multilevel.cpp) uses single
precision, an observation window from 10 to 60 and a maximum gap of
7. The confidence limits in the Brownian note use none of these inputs.

**Simulation.** The first batch showed a paired change of $0.0001322$
(SE $0.0000576$) in the base contrast on doubling $T$ from 128 to 256.
A follow-up used the [prefixes](../sim/constc/prefix.csv.gz) of the
4096 independent base paths in the [confidence experiment](brownian-constant.md#paired-confidence-limits-without-extrapolation).
There the same change was $0.0000316$ (SE $0.0000571$), followed by
$-0.0000284$ (SE $0.0000468$) from 256 to 1024. The repeat is
consistent with no change. It cannot rule out smaller biases.

With $T=1024$ throughout, the [long paths](../sim/constc/bracket.csv.gz)
give $C=0.219953$ (SE $0.000049$) before extrapolation and $0.219970$
(SE $0.0000495$) after the same linear correction. The latter is
$0.000042$ above the primary estimate (SE of the difference $0.000068$
after canceling the shared control). Without the control it is $0.219963$
(SE $0.000253$). These diagnostics do not enter the confidence limits.

For $c$ the long run gives $0.15316$ (SE $0.00040$) from the sum of
paired changes. Its direct estimates at $r=1024$ are $0.15466$
(SE $0.00138$) and $0.15520$ (SE $0.00141$) for the two trims.
I would use **$c\approx0.153$**. The direct and cumulative calculations
share data. Proposition 10 gives convergence under its hypotheses,
without a rate that could turn a sampling SE into a confidence interval
for the limit.

**Paper.** The [slope sweep](../sim/constc/precision.cpp) implements the
same minimum. An independent AI agent [reviewed the sweep](../reviews/histogram-constants.md#paired-confidence-limits-and-slope-sweep).
No human has read this. From each fixed height $x$ at time $a$, sweep future
cells in increasing time. Split the possible slopes $m$ into intervals
according to which cells the line hits. At time $t$ the noise since $a$
is $(t-a)m^2$, regardless of the hits. Add the cubic charge at each hit
and offer the resulting price to both range endpoints that are reached.
A line can end only between the extreme slopes to the remaining cells.
Tangents to their lower and upper convex hulls give these extremes.

Apply the sign and merge tests at the source and its first hit as above.
After a miss at $s$ preceded by a hit at $u$, a line below the cell
must satisfy
$$
 x+m(s-a)\le\mathrm{lo}(s)-(s-u)(t-s)/2
$$
if the next hit comes at or after $t$. Reverse the inequality and use
the high endpoint plus the allowance for a line above the cell. Keeping
one such affine constraint per side suffices for pruning. At a hit,
a known path to a range endpoint with last slope $p$ and gap $d$ can
move its final height by $v$ at extra cost at most $2pv+v^2/d$.
Discard a slope interval if a competitor beats it throughout, testing
the quadratic difference at both ends and any interior minimum.

The code records endpoint hits even for a singleton slope interval.
To see why only intervals of positive width need to continue, break
a minimizing chain at **every** selected range endpoint. Between two
such endpoints all hits lie strictly inside the ranges, and every miss
is strict since adding a feasible collinear hit would save cubic cost.
The necessary sign, merge, suffix and missed-cell inequalities all
have a positive allowance in the code. In exact arithmetic the slope
therefore stays inside an interval of positive width up to the next
endpoint. A strictly cheaper competitor at an intermediate hit would
contradict optimality by keeping the rest of the chain. A tied prefix
at the source may be replaced by the stored one at the same height.

For free ends the path is horizontal from the first selected knot up
to the first bend, by differentiation at each flexible height. Use the
same argument from the right. A path with only flexible heights can
translate until one reaches an endpoint. Thus one can price both tails
by including all hits of the horizontal line through a fixed height,
charging all cubic gaps including those at the boundaries. Also test
the single free gap. The implementation uses floating point and the
range sampler of [section 5](brownian-constant.md#5-numerical-experiment-and-its-uncertainty).

## 4. Proved bounds

**Theorem 4.** $3.3\cdot10^{-4}<c<2\gamma<1.1652$.

This weaker lower bound uses $0.030004<C<0.4295$ ([brownian-constant.md](brownian-constant.md), section 3, and [parabolic-excursions.md](parabolic-excursions.md), section 4, both with certificates in rational arithmetic). Proposition 9 below improves it.

**Lean** for $c\le2\gamma<1.1652$ ([`lawC_formula`](../lean/SmallConstant/Main.lean), [`gamma_between`](../lean/SmallConstant/Gamma.lean)). The strict inequality $c<2\gamma$ and the proof of the weaker lower bound are on paper.

*Upper bound.* By Lemma 3 of mesh-excess.md $|\kappa_p|\le\frac12\lambda_p$ in $K_r$, and $\sum\lambda_p\le2\ell$. So $\beta(r)\le1$. With `plain_kinks_ge` alone, without section 2, $c\le2\gamma$. The strict inequality uses the uniqueness of the ground state: at an isolated $p\in K_0$ with $|\kappa_p|=\frac12\lambda_p$ the point $p$ could be dropped at no cost, by the split identity. Then $K_0\setminus\{p\}$ would be a second ground state. So $|\kappa_p|<\frac12\lambda_p$ almost surely for all $p\in\mathcal K$, and $\beta<\frac12\mathbb E\sum_{p\in\mathcal K\cap[0,1)}\lambda_p\le1$. $\square$

**Lemma 5 (an identity for the noise).** Let $N(K)=\sum s^2L$ be the noise of a partition $K$ of $[0,\ell]$, and let $\bar W$ be an absolutely continuous function, $Y=W-\bar W$. Then
$$N(K)=\int_0^\ell s\,\bar W'\,dt-\sum_p\kappa_p\,Y(p)+\bigl[sY\bigr]_0^\ell .\tag{4.1}$$
*Proof.* $N(K)=\sum s\,\Delta W=\sum s\,\Delta\bar W+\sum s\,\Delta Y$. Sum the last term by parts. $\square$

For nearly optimal chains the left side is $\frac23C\ell$, exactly in the limit. So if the slope had few kinks, the noise would be small.

*Lower bound.* Fix $h>0$ and let $\bar W$ be the linear interpolation of $W$ on the grid $h(\mathbb Z+U)$, with $U$ uniform on $[0,1]$ and independent. Here $W$ is extended to $\mathbb R$. Then $Y$ is a Brownian bridge on each cell $J$ of the grid, and $\mathbb E\bar W'^2=\frac1h$. Let $K$ be a chain on a mesh of width $\delta$ with $|\kappa_p|\le\theta\lambda_p$ and $\mathbb EF(K)\le(C+o(1))\ell$. In all limits $\ell\to\infty$ first, and then $\delta\to0$ (and at last the penalty, if there is one). Then $\frac1\ell\mathbb EN(K)\to N:=\frac23C$ and $\frac1\ell\mathbb E\sum L^3\to4C$ (brownian-constant.md, section 1).

* *First term.* By Cauchy and Schwarz it is at most $\sqrt{N/h}\,\ell$ in the mean, up to $o(\ell)$.
* *Ends.* The first and the last slope satisfy $s^2L\le F$ and $L\ge\delta$. So $\mathbb E|sY|\le K\sqrt{\ell h/\delta}=o(\ell)$ for fixed $\delta$, $h$.
* *Kinks.* Let $M>0$ and $f_J=(\sup_J|Y|-M\sqrt h)^+$. Then $\sum|\kappa_p||Y(p)|\le M\sqrt h\sum|\kappa_p|+\theta\sum_Jf_J\sum_{p\in J}\lambda_p$. Bins inside $J$ count twice, and the two bins over the ends of $J$ count once. So $\sum_{p\in J}\lambda_p\le2h+L_J+L_J'$, where these are the bins over the ends. The mean over $U$ of $\sum_JL_J^2$ is $\frac1h\sum L^3$. With $e_i=\mathbb E((\sup|b|-M)^+)^i$ for a standard bridge $b$ and by Cauchy and Schwarz
$$\frac1\ell\mathbb E\sum_Jf_J\sum_{p\in J}\lambda_p\le2\sqrt h\Bigl(e_1+\frac{\sqrt{4Ce_2}}h\Bigr)+o(1).$$

$\mathbb P(\sup|b|>x)\le2e^{-2x^2}$ gives $e_1\le\frac{e^{-2M^2}}{2M}$ and $e_2\le\frac{e^{-2M^2}}{4M^2}$. Together, with $\beta_K=\liminf\frac1\ell\mathbb E\sum|\kappa_p|$,
$$M\beta_K\ \ge\ \frac1{\sqrt h}\Bigl(N-\sqrt{\frac Nh}\Bigr)-2\theta\Bigl(\frac{e^{-2M^2}}{2M}+\sqrt{4C}\,\frac{e^{-M^2}}{2Mh}\Bigr).\tag{4.2}$$
The first bracket is increasing in $N$ for $Nh>\frac14$. Insert $N\ge\frac23\cdot0.030004$ and $4C\le1.718$. With $h=210$, $M=2.15$, $\theta=\frac12$ this gives $\beta(r)\ge3.11\cdot10^{-4}-o(1)$ for the plain chain. For the chain with a penalty $\theta=\frac32$ (Lemma 1 of [phi-law-finite.md](phi-law-finite.md)), and $h=210$, $M=2.3$ gives `kinkLim` $\ge2.91\cdot10^{-4}$. This second bound does not need section 2, and $2\cdot0.5825\cdot2.91\cdot10^{-4}>3.3\cdot10^{-4}$. The program `bound.py` computes (4.2) in rational arithmetic with directed rounding. $\square$

### A lower bound by charging every change of slope

**Proposition 9.** Write $\beta_*$ for the penalized limit `kinkLim`. Then
$$
 \beta_*\ \ge\ \frac{2}{3\pi}C^{3/2},\qquad
 c\ \ge\ \frac{4\gamma}{3\pi}C^{3/2}>0.01005 .
$$
**Lean** for both inequalities in $C$ ([`kinkLim_ge`](../lean/SmallConstant/KinkLower.lean), [`lawC_formula`](../lean/SmallConstant/Main.lean)). Lean has $C>0.1131$, which gives $c>0.0094$
([`lawC_between`](../lean/SmallConstant/Main.lean)). The number $0.01005$ needs $C>0.11826$ and is **Paper**, refereed by two AI agents.

The Lean proof follows the idea below without Brownian paths. The partition lives on a mesh, and its slope earns on a random walk with normal steps. The remaining gain at one height of the slope is at most
the sum of the pushes of a reflected walk ([`earn_le`](../lean/SmallConstant/Walk.lean)). An exponential martingale bounds their mean by the Brownian value
([`push_mean`](../lean/SmallConstant/Walk.lean)). The integral over the heights is [`gain_le`](../lean/SmallConstant/Levels.lean), and the noise share $\frac23C$ is [`noise_ge`](../lean/SmallConstant/Noise.lean).

This uses the penalized definition of [`kinkLim`](../lean/PhiFinite/ConstDensity.lean) and [`lawC_eq_zeta`](../lean/PhiFinite/ConstZeta.lean). It does not require uniqueness of the ground state or the convergence of the plain kinks in section 2.

**Idea.** A step function can earn a large sum $\sum s_i\Delta W_i$ by changing sign often. Charge it both for the size of the slopes and for the variation. At each positive height of the step function the remaining gain is bounded by the upward moves of a Brownian motion with negative drift, after a fixed charge per move.

**Proof.** Write $X_t=W_t-\mu t$, $\mu>0$. For any $h>0$,
$$
 \mathbb E\sup\sum_j(X_{b_j}-X_{a_j}-h)
 \le \ell\,\frac{\mu}{e^{2\mu h}-1},
$$
where the supremum runs over finite collections of intervals in $[0,\ell]$ with disjoint interiors, including the empty collection. Continuity allows rational endpoints, so the supremum is jointly measurable in the drift and the path. This is a bound on upward truncated variation. Reflect $X$ in $[0,h]$, writing $Y=X+L-U$ with $L,U$ the increasing pushes at $0,h$ respectively, starting at zero. These can be constructed by alternating one-sided reflections using the running minimum or maximum until the other wall is hit. There are only finitely many such crossings on a compact interval by uniform continuity. Every summand is at most $U_{b_j}-U_{a_j}$. Use Itô's formula with
$$
 f'(y)=\frac{e^{2\mu y}-1}{e^{2\mu h}-1}.
$$
The lower push vanishes, the upper contributes $-U_\ell$, and $f''/2-\mu f'=\mu/(e^{2\mu h}-1)$. Since the stochastic integral has bounded integrand and $f(Y_\ell)\ge f(0)$, taking expectations gives the claimed upper bound on $\mathbb E U_\ell$.

For a step function $s$ on the partition put $V_0(s)=\sum|\kappa_p|+|s_1|+|s_{\rm last}|$, its variation after extending by zero. For $q,\lambda>0$ consider
$$
 \sum_i s_i\Delta W_i-q\int s^2-\lambda V_0(s).
$$
Integrate over levels $v>0$ of $s$ and $-s$. On each component interval of $\{\pm s>v\}$ the integrand is the increment of $\pm W(t)-2qvt$ minus $2\lambda$, since each component has two ends. The preceding pathwise supremum allows the intervals to depend on the whole path. Thus the expectation of the display is bounded above by
$$
 2\ell\int_0^\infty\frac{2qv}{e^{8q\lambda v}-1}\,dv
 =\frac{\ell\pi^2}{96q\lambda^2}.
$$
This uses only step sums. No stochastic integral with the selected slopes is needed.

Now take $s_i=\Delta W_i/L_i$ on the [penalized chain](phi-law-finite.md) with no forbidden points. Both $\sum s_i\Delta W_i$ and $\int s^2$ equal its noise. For fixed mesh $\delta$ and penalty parameter $e$, the two end charges divided by $\ell$ vanish in mean since $s_i^2\le F/\delta$ and $\mathbb EF=O(\ell)$. In the order $\ell\to\infty$ through even cell counts, $\delta\downarrow0$, $e\downarrow0$, the expected unpenalized cost per length tends to $C$ by Lemma 1 of that note. Indeed the excess over the plain minimum is between zero and $K\sqrt{e\delta}\ell+e\delta/\ell$. Use [`gridC_tendsto`](../lean/GridGeneral/GridConstant.lean) and [`phi_limit`](../lean/PhiFinite/LawFinal.lean) for the plain minimum. The noise share therefore tends in mean value to $N=2C/3$ by [scaling](brownian-constant.md). The expected variation per length tends to $\beta_*$ in the same order by `kinkLim_spec` (eventual bounds suffice throughout). Hence
$$
 (1-q)N\le \lambda\beta_*+\frac{\pi^2}{96q\lambda^2}.
$$
Choose $q=1/4$, $\lambda=\pi/\sqrt{6N}$. This gives $\beta_*\ge\sqrt6\,N^{3/2}/(2\pi)$. The decimal uses section 3a of the [Brownian note](brownian-constant.md). For $S_n=\sum_{k=1}^n k^{-1/2}$, convex midpoint and trapezoid bounds on the tail give
$$
 2\sqrt{n+1/2}-S_n\le\sqrt{2\pi}\,\gamma\le 2\sqrt n+1/(2\sqrt n)-S_n.
$$
Indeed $\sqrt{2\pi}\,\gamma=\lim_m(2\sqrt m-S_m)$ by the zeta formula, or by differencing at $m$ and $2m$ in the alternating series. At $n=1024$ these bounds give $0.58259<\gamma<0.58260$. [Arithmetic check](../sim/constc/bound.py). $\square$

**Computer-assisted.** Using $C>0.172709$ from [section 3k](brownian-constant.md#3k-comparing-two-times) in Proposition 9 gives $c>0.01774$. This bound is independent of the upper construction.

### A bounded test for the slope changes

**Proposition 11 (Computer-assisted).** With the penalized limit
$\beta_*=$ `kinkLim` of Proposition 9,
$$
 \beta_*>0.025907,\qquad c>0.03018.
$$
We use the upper bound $C<0.24499$ from [section 3e](brownian-constant.md#3e-refining-both-sides-of-the-quartic-split)
and the conditional shift of [section 3h](brownian-constant.md#3h-conditioning-and-shifting-the-chord).
The argument does not require the uniqueness of the ground state.

**Idea.** A smooth test $p$ that tracks the slope $s$ well gives a large
$\int sp$. If $p$ were the derivative of a bounded function, summation
by parts would turn this directly into a lower bound on the variation
of $s$. We approximate $p$ by such a derivative and charge the mean
square error against the known noise share.

**Proof.** Use the same penalized chains and order of limits as in
Proposition 9. For $x\ge0$ set
$$
 H(x)=(k(1+bx)-\epsilon x^2)e^{-bx},\quad
 K(x)=(a x+z x^2)e^{-dx},\quad
 (b,d,k,\epsilon,a,z)=(.53026,.53931,.19515,.04731,.18975,.10482).
$$
Extend $H$ evenly and $K$ oddly. Convolve them with two-sided white
noise $dW$ to obtain $p$ and $T$, respectively. Both have continuously
differentiable versions by integration by parts as in section 3f of the
Brownian note. Put $\sigma=\|H'\|_2$.

First bound $\int sp$ below. For a bin containing $t$ let $u,w$ be
its endpoint distances and $\Delta$ the height of the chord above
$W(t)$. Integration by parts as in section 3f gives
$$
 2\mathbb E\int_0^\ell sp
 =2\ell H(0)-\mathbb E\int_0^\ell 2p'\Delta.
$$
For the chord charge use section 3h with $\eta=1$ and
$L(x)=D(x)=k-H(x)$. There is no within-bin correction here.
We have $D\ge0$, and $D$ is bounded above by its value at
$x_*=(kb^2+2\epsilon)/(b\epsilon)$, where $H$ takes its minimum. These are all the
shape properties needed by the normal shift inequality. In particular
the slopes defining its convex function $M$ are bounded by
$D(x_*)/\sigma$ even though $H$ changes sign.
Since $\int uw/2$ is the bias, the charge $M_0=\mathbb E R(|Z|)$
in the notation of section 3h gives, for $Z$ standard normal,
$$
 \liminf\frac1\ell\mathbb E\int_0^\ell sp
 \ge k-\tfrac12(C/3+M_0).
$$

For the other direction write $A=\|K\|_2$, $l=2.39635$, $h=e^{-l^2/2}$.
Take $g(0)=0$, $g'(x)=(1-h e^{x^2/2})_+$ and
$\psi=Ag(T/A)$. Then $|\psi|\le Ag(l)=:\Lambda$. In particular,
for every finite partition
$$
 \int_0^\ell sp\le\Lambda V_0(s)+
 \left(\int_0^\ell s^2\right)^{1/2}
 \left(\int_0^\ell(p-\psi')^2\right)^{1/2}.
$$
Here $V_0$ includes both endpoint jumps as in Proposition 9.
The Gaussian variable $T(t)$ is independent of $(p(t),T'(t))$ by
parity of the kernels. Thus the mean squared error per unit length is
$$
 E=\|H\|_2^2-2\mathbb E g'(Z)\langle H,K'\rangle+
 \mathbb E[g'(Z)^2]\|K'\|_2^2 .
$$
Use Cauchy–Schwarz in expectation and take the limits of Proposition 9,
in which the noise tends to $2C/3$ per unit length. We obtain
$$
 \beta_*\ge\frac{k-(C/3+M_0)/2-\sqrt{2CE/3}}{\Lambda}.
$$

The [certificate](../sim/constc/conditional_shift.py) uses the shift
and polynomial checks of section 3h with a separate set of shifts and
coefficients. Below $r=1/2$ take $J=(kb^2+2\epsilon)r/2$.
At the remaining nodes use a floor of $.004(r-t)$ for $J$.
The second derivative bound for interpolation is
$|D''|\le .26$. Indeed, for $A_0=kb^2+2\epsilon$ and $v=bx$ we have
$D''(x)=(A_0-(A_0+\epsilon)v+\epsilon v^2)e^{-v}$, and we bound each term separately.
Above $r=6$ the bound $r^2$ follows as there since
$4\sigma<1$ and $2D(x_*)+2\sigma\mathbb E F_1<1$.

For $I=\int_0^l e^{x^2/2}\,dx$, $P=\mathbb P(|Z|\le l)$ and
$f=\sqrt{2/\pi}$ use $g(l)=l-hI$, $\mathbb E g'(Z)=P-flh$ and
$\mathbb E[g'(Z)^2]=P-2flh+fh^2I$. Exponential integrals give the
kernel norms and inner product. The results are $M_0<.15595590$,
$E<.00638748$, $\Lambda<1.699901$. Substitution and
$c=2\gamma\beta_*$ with $\gamma>.58259$ prove the claims. $\square$

### Using the second derivative

**Corollary to Proposition 11 (Computer-assisted).** We have
$$
 \beta_*>0.0280812,\qquad c>0.032719.
$$
An independent AI agent [reviewed this corollary](../reviews/histogram-constants.md#grid-correction-and-tracking).
No human has read this.

Use the proof of Proposition 11 with the same parity conventions and
$l=2.35684178$. On the positive half-line take
$$
 H(x)=P(x)e^{-bx},\qquad K(x)=Q(x)e^{-bx},\qquad b=.85.
$$
The [certificate](../sim/constc/second_order.py) gives the coefficients
of $P,Q$ in increasing order in the lists `H` and `K`. Their degrees are
eight and ten. We have $P(0)=k=.1943746902$, $P'(0)=bk$ and $Q(0)=0$.
Thus the extensions are continuously differentiable at zero.
For the norms and inner product integrate products using
$\int_0^\infty x^j e^{-2bx}\,dx=j!/(2b)^{j+1}$.

For $M_0$ apply [section 3i](brownian-constant.md#3i-a-second-derivative-from-moving-contacts)
with $\eta=1$, $D=L=k-H$ and the same $J$ floor as in Proposition 11.
Below $r=1/2$ take $J=-rH''(0)/2$. Use the second derivative rule on
$3/4\le r<27/8$ and a polynomial of degree fourteen. The rule applies
even where $D'$ is negative because (21) squares the change in the
chord average of $D$.

Here is a check of all the shape bounds on $x\ge0$. Define
$P_0=P$, $P_{j+1}=P_j'-bP_j$, so $H^{(j)}=P_j e^{-bx}$ on this side.
We need $-.06\le H\le k$ and $|H^{(j)}|\le .26,1,2$ for
$j=2,3,4$ respectively. For each required inequality
$\pm H^{(j)}\le A$ the certificate checks nonnegative power
coefficients of
$$
 (1+.3x)^{16}\left(A\sum_{i=0}^{23}\frac{(bx)^i}{i!}\mp P_j(x)\right).
$$
For $H\le k$ the first two coefficients vanish by construction.
The truncated exponential is a lower bound and the multiplier is
positive. In particular $0\le D\le k+.06<64\cdot.004$, as needed
for both tails.

The certificate gives $M_0<.15374695$, $E<.00684450$ and
$\Lambda<1.596611$. Insert these in Proposition 11 with $C<.238192$
from [section 3m](brownian-constant.md#3m-following-one-chain-of-hull-contacts)
and use $2\gamma>1.16518$. This argument also avoids ground state
uniqueness.

### Averaging the bounded test

**Corollary to Proposition 11 (Computer-assisted).** We have
$$
 \beta_*>0.0294536,\qquad c>0.034318 .
$$
This uses the same upper bound on $C$ and the same chord charge as
[the preceding corollary](#using-the-second-derivative). It also avoids
ground state uniqueness. An independent AI agent [reviewed this corollary](../reviews/histogram-constants.md#grid-correction-and-tracking).
No human has read this.

**Proof.** Keep $H,p,k,b,M_0$ unchanged. Only the bounded function
used in the upper estimate for $\int sp$ changes. Clipping a Gaussian
process gives a small uniform bound but distorts its derivative. Average
the clipped process over a time interval so the derivative becomes a
difference of two clipped values.

Use the odd extension of $K(x)=Q(x)e^{-bx}$ on $x\ge0$ with $Q(0)=0$.
The coefficients of $Q$ in increasing order are the list `K` in
`averaged_norms` in the [certificate](../sim/constc/second_order.py).
Put $T=K*dW$, $A=\|K\|_2$, $t=1.64$, $l=1.67686651$ and
$g(z)=\max(-l,\min(z,l))$. Take
$$
 \psi(x)=\frac A{2t}\int_{x-t}^{x+t}g(T(y)/A)\,dy,\qquad
 \Lambda=Al .
$$
The derivative exists by continuity and equals $A(g(X)-g(Y))/(2t)$
with $X=T(x+t)/A$, $Y=T(x-t)/A$. For kernels $U,V$ write
$R_{UV}(u)=\int_{\mathbb R}U(s)V(s+u)\,ds$.
Then $X,Y$ are standard normals with correlation
$\rho=R_{KK}(2t)/A^2\in(0,1)$. Put $P=\Pr(|X|<l)$ and let $\phi$
be the standard normal density. Gaussian regression and integration by
parts give $\mathbb E[Xg(X)]=P$. The oddness of $R_{HK}$ therefore gives
$$
 \begin{aligned}
 E&=\mathbb E(p(x)-\psi'(x))^2\\
  &=R_{HH}(0)-2P R_{HK}(t)/t+
   \frac{A^2}{2t^2}\big(P-2l\phi(l)+l^2(1-P)-\mathbb E[g(X)g(Y)]\big).
 \end{aligned}
$$

To bound the cross term below, take the probabilists' Hermite polynomials
$\mathrm{He}_n$ with squared norm $n!$ under the standard normal law.
The coefficient integral $\mathbb E[g(X)\mathrm{He}_n(X)]$ is zero for
even $n$ and equals $P$ for $n=1$. For odd $n\ge3$ it is
$-2\phi(l)\mathrm{He}_{n-2}(l)$ by integrating once against $g'$ and
then integrating over $(-l,l)$. For correlated normals the products
of matching polynomials have mean $n!\rho^n$, with mixed degrees
orthogonal, by the exponential generating function. Subtract the
projection through degree 21 from $g$. The remaining cross term is
nonnegative since $X,Y$ can be realized as conditionally independent
copies given their common Gaussian part of variance $\rho$. Thus
$$
 \mathbb E[g(X)g(Y)]\ge P^2\rho+
 4\phi(l)^2\sum_{n=3,5,\ldots,21}
 \frac{\mathrm{He}_{n-2}(l)^2\rho^n}{n!}.
$$

For the correlations at $u>0$ split the integral at $-u$ and $0$.
On each outer ray translate or reflect onto $[0,\infty)$ and use the
exponential moments of the preceding corollary. In the middle use
$\int_0^u x^i(u-x)^j\,dx=u^{i+j+1}i!j!/(i+j+1)!$.
The certificate gives $E<.00731566$ and $\Lambda<1.484333$.
Insert these in Proposition 11 with $M_0<.15374695$, $C<.238192$
and $2\gamma>1.16518$. $\square$

**Simulation.** On the [95% coverage event for $C$](brownian-constant.md#paired-confidence-limits-without-extrapolation),
substituting $0.22216$ for the upper bound in the same inequality gives
$c>0.03733$. With the ground state assumption, the same substitution
in [Proposition 12](#an-explicit-gap-below-the-upper-bound) gives
$c<1.16437$. The [arithmetic](../sim/constc/bracket.py) uses the
rounded inputs of both proofs. Both conclusions are statistical.

### An explicit gap below the upper bound

**Proposition 12 (Computer-assisted).** With the ground state of section 2,
$$
 1-\beta>0.000392,\qquad c<1.16475.
$$
This uses the upper bound $C<0.238192$ of
[section 3m](brownian-constant.md#3m-following-one-chain-of-hull-contacts).
An independent AI agent [reviewed this proposition](../reviews/histogram-constants.md#grid-correction-and-tracking).
No human has read this.

**Idea.** Bend each chord towards the path with curvature of magnitude one.
The energy of this curve is the histogram cost. If every kink used all of
its allowance, the bent curve would solve a convex approximation problem
with an absolute error penalty. We show that the minimizer of that problem
spends too much energy. The difference forces some unused allowance.

**The bent curve.** On each gap $(a,b)$ let $\sigma$ be the constant sign
of $c_0-W$ and put
$$
 q(t)=c_0(t)-\sigma(t-a)(b-t)/2 .
$$
Put $q=W$ on $K_0$. The split identity gives
$|c_0(t)-W(t)|\ge(t-a)(b-t)/2$, so $\sigma\in\mathrm{Sign}(q-W)$
almost everywhere, with $\mathrm{Sign}(0)=[-1,1]$. Writing $L=b-a$,
we have $q'=s_0+\sigma(t-(a+b)/2)$ on the gap. The cross term in the
square integrates to zero there. In particular, for the length $L(t)$
of the gap over $t$,
$$
 \mathbb E q'(0)^2=\mathbb E\bigl(s_0(0)^2+L(0)^2/12\bigr)\le C .
 \tag{4.3}
$$
For the inequality, use the local limit in [Lemma 9](limit-constants.md)
at a uniform continuous point of a nearly optimal chain. Almost surely
the origin lies inside a limiting gap, so both its length and slope
converge in probability. Apply Fatou to their nonnegative cost density.
For the equality, stationarity allows averaging over the gap containing
the origin. Indeed, spread the quantity at each point uniformly over
its gap. The expected amounts sent and received in a unit interval agree
by summing over integer translates and using Tonelli.

In the sense of measures,
$$
 dq'=\sigma\,dt+\mu,\qquad
 \mathbb E|\mu|([0,1))=1-\beta .
 \tag{4.4}
$$
Each gap contributes $-\sigma L/2$ at each end to the derivative of
$q'-s_0$. The derivatives sum in total variation on compact intervals
since the sum of lengths of intersecting gaps is locally finite. The
parabolic corrections vanish at gap ends and give a locally absolutely
continuous correction to $c_0$. By Corollary 2 the remaining measure
$ds_0$ consists of isolated kinks. At each such knot the two signs
equal the sign of the kink by the proof of Lemma 3. Thus $|\mu|$
is exactly the endpoint masses $L/2$ less the absolute kinks, using
$|\kappa_p|\le\lambda_p/2$. This includes the full mass at any
nonisolated end. Sending half the length of each gap to either end
gives mean mass one per unit length by the same stationarity argument.

**The comparison problem.** For $a>0$ define
$$
 D_T(a)=\frac1T\mathbb E\min_{f\in H^1[0,T]}
 \int_0^T (f'^2+2a|f-W|)\,dt,\qquad D=\lim_{T\to\infty}D_T(1).
$$
The endpoints are free. The total expected minimum is superadditive
by restriction and stationary increments. It grows at most linearly
for $T\ge1$ by interpolating at integers up to $\lceil T\rceil$.
Thus the limit exists, by tiling with any fixed block and dropping
the nonnegative remainder. Rescaling time by $a^{-2/3}$ and heights by
$a^{-1/3}$ gives $D_T(a)=a^{2/3}D_{Ta^{2/3}}(1)$.

At $a=1$ write $f$ for the minimizer. Compactness on bounded sublevels
gives existence. Strict convexity in $f'$ fixes the derivative and the
additive constant is fixed by the median of a continuous function on
an interval. Such a median is unique since the range has no gaps.
The minimizer depends measurably on $W$ by approximation with a
countable dense family and compactness. Testing at $a=1\pm\epsilon$
with this same $f$ sandwiches $2\mathbb E\int|f-W|/T$ between the two
difference quotients. Let $T\to\infty$ and then $\epsilon\downarrow0$.
The limit is $2/3$ times $D$, so
$$
 \lim_{T\to\infty}\frac1T\mathbb E\int_0^T f'^2=D/3 .
$$

The first variation gives $f''=\tau\in\mathrm{Sign}(f-W)$ almost everywhere
and $f'(0)=f'(T)=0$. Indeed, the two directional inequalities bound
$h\mapsto-\int f'h'-\int_{\{f\ne W\}}h\,\mathrm{sign}(f-W)$ by
$\int_{\{f=W\}}|h|$. Extend from the restrictions of $H^1$ to $L^1$
on the equality set to get the missing values of $\tau$ of magnitude
at most one. The weak equation gives the asserted regularity and
boundary conditions.

Integrate by parts against $q-f$. The term
$-\int(q-f)(\sigma-\tau)$ is nonpositive by monotonicity, and $\mu$
is supported where $q=W$. Hence
$$
 \int_0^T(q'-f')^2\le [(q-f)q']_0^T+\int_{(0,T)}|W-f|\,d|\mu| .
 \tag{4.5}
$$
The boundary term has bounded mean absolute value by (4.3) and the
second moment bounds below. Indeed $|q-W|$ at a fixed time is bounded
by the oscillation of $W$ on its gap, since $q$ lies between $W$
and the chord. The dyadic gap tail below and Cauchy–Schwarz with the
fourth moment of the Brownian maximum give a finite second moment.

**Charging the residual.** For any unit interval $J\subset[0,T]$ let
$R_J=\sup_J|f-W|$. We claim that for $x\ge6$,
$$
 \Pr(R_J>x)\le104e^{-4(x-2)}.
$$
At a point with $f-W>x$, go in the direction in which $f$ initially
does not decrease. Until $f=W$, the increase at distance $u$ is at
least $u^2/2$ by $f''=1$. A meeting must occur by the free boundary
condition. At an endpoint take the inward direction. Reflect signs
for $W-f>x$. Since $u^2/2\ge2u-2$, one of four choices of direction
and sign gives an increase greater than $y=x-2$ in Brownian motion
with drift $-2$, starting somewhere in a unit interval.

For one choice start the drifted motion $X$ at the beginning of the
interval and put $Y=X-\min_{[0,t]}X$. Up to time one, stop at the
first hit of $y$ or at time one. Itô's formula for
$g(v)=e^{4v}-1-4v$ gives expected stopped value at most $8$ since
$g'(0)=0$ and $g''/2-2g'=8$. The hit probability is at most
$16e^{-4y}$ for $y\ge4$. Also $\mathbb E g(Y_1)\le8$ by localization.
By reversing the increments, $Y_1$ is dominated in law by the all-time
maximum with drift $-2$, whose tail is $e^{-4v}$ by the exponential
martingale. Hence $\mathbb E e^{4Y_1}\le10$. For an increase ending
after time one, the future maximum is independent and the probability
is at most $e^{-4y}\mathbb E e^{4Y_1}$. Summing gives the claim.

For $J=[j,j+1)$ the total endpoint mass is at most
$1+(L(j)+L(j+1))/2$. For $r\le L(t)<2r$, the split test at the gap
midpoint forces
$\sup_{|u|\le2r}|W(t+u)-W(t)|\ge r^2/16$.
The reflection principle bounds the probability by $8e^{-r^3/1024}$.
Summing over $r=40\cdot2^i$, $i\ge0$, gives
$\mathbb E[L(t)^2\,1_{\{L(t)>40\}}]<10^{-18}$
by bounding successive terms by half the preceding one. Thus
$\|(|\mu|(J)-41)_+\|_2<10^{-9}$. The tail bound on $R_J$ gives
$\|(R_J-6)_+\|_2<1$. By (4.4) and Cauchy–Schwarz,
$$
 \mathbb E\int_J|W-f|\,d|\mu|
 \le 6(1-\beta)+41\cdot26e^{-16}+10^{-9}
 < 6(1-\beta)+0.000121 .
$$
Use integer $T$ in (4.5) and the reverse triangle inequality in
mean square over paths and time. If $D/3>C$ this yields
$$
 (\sqrt{D/3}-\sqrt C)^2\le 6(1-\beta)+0.000121 . \tag{4.6}
$$

**A finite lower bound for $D$.** For any piecewise linear $z$ with
zero endpoints and $|z'|\le1$, completing the square and integrating
by parts gives
$$
 \int_0^T(f'^2+2|f-W|)\ge 2\int_0^T z\,dW-\int_0^T z^2 .
$$
Here $\int z\,dW=-\int z'W$ pathwise. We may maximize over a finite
family after observing the path.

Take $h=(9/20)^2$, $T=nh$ and $z(ih)=hk_i$ where $k_0=k_n=0$,
$|k_i|\le7$ and each step is $\pm1$. Use even $n$. The integrals
of the interior unit-height hat functions against $dW$, divided by
$\sqrt h$, are centered Gaussian with variance $2/3$, covariance
$1/6$ for neighbours and zero otherwise. Thus they have the joint
law of $aX_{i-1}+(1-a)X_i$ for independent standard normals $X_i$
and $a=(1+1/\sqrt3)/2$. This identity in law applies to the whole
finite maximum. On that probability space a step from $k$ to $k+d$
contributes, in units of $h$,
$$
 2\sqrt h(k+ad)X_i-h^2\left(\frac{k^2+(k+d)^2}{2}-\frac16\right).
$$

Use only the octile of each $X_i$, represented by three independent
fair bits in descending significance. Replace $X_i$ by its conditional
mean in that octile. This gives the expected reward for any rule using
only octiles. For octile $j=0,\ldots,7$ the mean is
$8(\phi(\Phi^{-1}(j/8))-\phi(\Phi^{-1}((j+1)/8)))$ with $\phi,\Phi$
the standard normal density and distribution function.
[The verifier](../sim/constc/verify.py) encloses these means with Arb
and rounds each reward down to integer millionths.

Keep registers of $9,6,4$ consecutive bits, one per significance,
starting at the current step. At each step reveal one more independent
bit per register, choose a legal move, then advance the three registers.
The state consists of $k$ and the $19$ stored bits. The fresh bits are
independent of the state and of all previous decisions. This rule can
be evaluated on an infinite sequence, since extra bits beyond the
horizon cannot improve the pathwise maximum.

Let $B$ act on state values by averaging over the eight fresh triples
the maximum over legal moves of the integer reward plus the next state
value. Starting at $v_0=0$, the [integer calculation](../sim/constc/tracking.js)
forms $v_{i+1}=\lfloor Bv_i\rfloor$ componentwise and checks
$$
 \min(v_{28}-v_{26})=1735773 .
$$
Each reward has magnitude at most $14\cdot10^6$. Thus all stored
values fit signed 32-bit integers, the forbidden move penalty $10^9$
exceeds the full range, and summing eight terms and dividing by eight
is exact in binary64. Monotonicity and translation by constants give
$B^{2m}v_{26}\ge v_{26}+1735773m$. The bounded terminal value has no
effect on the limiting rate. From $k_0=0$ we can return to zero in
eight additional steps after any even number of steps by parity and
the height bound. The extra expected cost is bounded uniformly. Thus
$D\ge1735773/(2\cdot10^6)>0.8678$.

Finally (4.6) gives $1-\beta>0.000392$. Use $2\gamma<1.1652$
and $c=2\gamma\beta$ to finish. The [arithmetic check](../sim/constc/bound.py)
uses the displayed rounded inputs. $\square$

## 5. Exact identities

**Proposition 6 ($c$ as a derivative).** For $\theta\ge0$ let $C_\theta^-\le C_\theta^+$ be the lower and upper limit of $\frac1\ell\mathbb E\inf_K\bigl(F(K)+\theta\sum_p|\kappa_p|\bigr)$ over finite partitions of $[0,\ell]$. Then
$$C_\theta^\pm\le C+\theta\beta,\qquad\lim_{\theta\downarrow0}\frac{C_\theta^\pm-C}\theta=\beta=\frac c{2\gamma}.$$
*Proof.* $K_r$ has the mean cost $\varphi(r)+\theta\beta(r)$ per unit length in the limit. Let $r\to\infty$ and use Theorem 1. This is the first claim. For the lower bound let $\theta_j\to0$ and let $K_j$ be nearly optimal for $\theta_j$ on $[0,\ell_j]$, with an error $o(\theta_j)\ell_j$. By the first claim $\mathbb EF(K_j)\le(C+o(1))\ell_j$. So Lemma 9 applies, the slopes converge to $s_0$, and the total variation is lower semicontinuous. By Fatou's lemma $\liminf\frac1{\ell_j}\mathbb E\sum_{K_j}|\kappa_p|\ge\beta$. Hence $C^-_{\theta_j}\ge C+\theta_j(\beta-o(1))$. $\square$

So $\beta$ is the least total variation of the slope among all asymptotically optimal chains, and the plain optimal chain attains it. Each value of $C^-_\theta$ gives a lower bound $c\ge2\gamma(C^-_\theta-C)/\theta$.

**Proposition 7 (scaling on a mesh).** Let $B(r)$ and $N(r)$ be the bias and the noise of $K_r$ per unit length, in the limit $\ell\to\infty$ along any subsequence for which it exists. So $B+N=\varphi$.

* (a) $r^2\varphi(r)$ is nondecreasing and $\varphi(r)/r$ is nonincreasing on $(0,\infty)$.
* (b) $\varphi$ is locally Lipschitz, and $-r\varphi'(r)=2B(r)-N(r)$ wherever $\varphi$ is differentiable, so for almost every $r$.
* (c) Where $\varphi$ is differentiable $B(r)=\frac13(\varphi-r\varphi')$ for every subsequence, so $B$ and $N$ are full limits for almost every $r$. The excess over $C$ is half bias and half noise, in the mean over $r$:
$$\frac1R\int_R^{2R}\sqrt r\Bigl(B(r)-\frac C3\Bigr)dr\to\frac c2,\qquad\frac1R\int_R^{2R}\sqrt r\Bigl(N(r)-\frac{2C}3\Bigr)dr\to\frac c2,\qquad\frac1R\int_R^{2R}\sqrt r\,\bigl(2B(r)-N(r)\bigr)dr\to\frac c2 .$$

*Proof.* Stretch time by $\mu>0$ and $W$ by $\sqrt\mu$. A partition with bias $b$ and noise $n$ per unit length gets $\mu^2b$ and $\mu^{-1}n$. So $\varphi(r/\mu)=\inf(\mu^2b+\mu^{-1}n)$ over the mean shares $(b,n)$ of chains on the mesh $\frac1r$. For $\mu\ge1$ this gives $\mu^{-1}\varphi(r)\le\varphi(r/\mu)\le\mu^2\varphi(r)$, which is (a). (a) implies that $\varphi$ is locally Lipschitz. $K_r$ is one of the chains, so $\varphi(r/\mu)\le\mu^2B(r)+\mu^{-1}N(r)$ with equality at $\mu=1$. Where $\varphi$ is differentiable both sides have the same derivative at $\mu=1$. This is (b). So $B=\frac13(\varphi-r\varphi')$. Integrate by parts:
$$\int_R^{2R}\sqrt r\Bigl(B-\frac C3\Bigr)dr=\frac56\int_R^{2R}\sqrt r(\varphi-C)\,dr-\frac13\Bigl[r^{3/2}(\varphi-C)\Bigr]_R^{2R}=\Bigl(\frac56-\frac13+o(1)\Bigr)cR .$$
The other two follow from $B+N=\varphi$. $\square$

The third form in (c) needs no value of $C$. As an estimator $2B-N$ is useless: its standard error is far larger than that of differences of $\varphi$ on one path.

## 6. What is not proved, and what failed

* **Rates.** The exponents $\frac15$ and $\frac25$ in section 2 are heuristic. A proof that $\beta(r)-\beta\le Kr^{-1/5}$, or any rate for $\beta_\rho\to\beta$, would turn section 3 into a much better estimate.
* **A useful upper bound on $c$.** [Proposition 12](#an-explicit-gap-below-the-upper-bound) quantifies the strict gap below $2\gamma$, but the result is still far above the simulation. The square in (4.6) and the factor six from charging all the unused allowance at a large residual both lose precision. A tighter bound on the residual at the charged knots would improve the latter.
* **A better lower bound.** The [averaged test](#averaging-the-bounded-test) still pays for the full noise share in Cauchy–Schwarz. A possible refinement is to average several bounded tests. The new squared error must include all the cross terms, which are expectations of pairs of clipped normals.
* **Monotonicity** of $\sqrt r(\varphi(r)-C)$. The simulation shows a decrease from $r=2^5$ to $2^{14}$. I have no proof. Proposition 7(a) is much weaker.
* **In Lean.** The lower bound in Theorem 4 needs Lemma 5, the shares $\frac13,\frac23$, a tail bound for a bridge and `kinkLim`. The upper bound needs `plain_kinks_ge` and Lemma 3 of mesh-excess.md. These look short. Theorem 1 does not, since it uses the ground state. With finite chains it would need the count of near ties at a maximum, and Lemma 9 of phi-law-finite.md without a penalty.
