# The constant $c$ in $\sqrt r(\varphi(r)-C)\to c$

**Status.** Written by one agent. The proofs in sections 2, 4 (original version) and 5 are on paper. One referee, also an AI agent, has read them ([report](../reviews/constant-c-referee.md)) and found no error that breaks a claim. Its repairs are included here. No human has checked them. Section 2 and parts of sections 4 and 5 use the uniqueness of the ground state and Lemmas 9 to 14 of [limit-constants.md](limit-constants.md), which are refereed but not in Lean. Section 3 is a simulation, and its error contains a judgment on an extrapolation. Nothing here is in Lean. Code and output: [sim/constc](../sim/constc/README.md).

## 1. Results

Notation as in [limit-constants.md](limit-constants.md). A partition $K$ of $[0,\ell]$ has bins of length $L$, slopes $s=\Delta W/L$, and at an interior knot $p$ the kink $\kappa_p=s_{p+}-s_{p-}$ and $\lambda_p=L_{p-}+L_{p+}$. $F(K)=\sum(\frac{L^3}{12}+\frac{(\Delta W)^2}L)$, with the bias part $\sum\frac{L^3}{12}$ and the noise part $\sum\frac{(\Delta W)^2}L=\sum s^2L$. $K_r$ is an optimal chain with knots in $\frac1r\mathbb Z$, and $\beta(r)=\lim_\ell\frac1\ell\mathbb E\sum_{K_r}|\kappa_p|$ (a lower or upper limit will do, with $\ell_r\ge r$ chosen so that the mean at $\ell_r$ is within $\frac1r$ of it). $(K_0,c_0)$ is the ground state, $s_0=c_0'$, $\mathcal K$ the set of isolated points of $K_0$, and $\beta=\mathbb E\sum_{p\in\mathcal K\cap[0,1)}|\kappa_p|$. $\gamma=-\zeta(\frac12)/\sqrt{2\pi}=0.58260$.

| | Statement | Basis |
|---|---|---|
| A | $c=0.152\pm0.005$, $\beta=0.1305\pm0.004$ | simulation. The sampling error of $\beta$ is $0.0005$, the rest is my range for the limit $r\to\infty$ and then $\rho\to0$ |
| A | a second route, through differences of $\varphi$: $c=0.151\pm0.015$ | simulation, same paths, no kinks used |
| B | the plain optimal chain has the same $\beta$ as the penalized limit: $\beta(r)\to\beta$ | proved, section 2, with the uniqueness of the ground state |
| B | $ds_0$ consists of atoms at isolated knots, and neighbouring isolated knots have kinks of the same sign | proved, section 2, same basis |
| B | $\beta(r)-\beta$ is of order $r^{-1/5}$ | heuristic, and compatible with the simulation if a second term is allowed |
| C | $0.01020<c\le2\gamma<1.1652$ | proved, section 4, with rational arithmetic. Does not use the ground state |
| C | $c<2\gamma$ | proved, with the uniqueness of the ground state |
| C | $\beta$ is the derivative at $0$ of the optimal cost with a price on kinks | proved, section 5, with the uniqueness |
| C | the excess $cr^{-1/2}$ is half bias and half noise, in the mean over $r$ | proved, section 5 |

The value $c_H\approx0.15$ in limit-constants.md was right. But the same fit with better data gives $0.135$, which is too small (section 3).

## 2. The plain chain has the same $\beta$

In Lean $c=2\gamma\cdot$`kinkLim`, where `kinkLim` is the limit of the kinks of a chain with a penalty on short bins, and the penalty tends to zero last (`lawC_eq_zeta`). For the plain optimal chain Lean has only $\liminf_r\beta(r)\ge$ `kinkLim` (`plain_kinks_ge`).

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

*The same number.* By Theorem H of limit-constants.md $c=2\gamma\beta$, and by `lawC_eq_zeta` $c=2\gamma\cdot$`kinkLim`. $\square$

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

## 4. Proved bounds

**Theorem 4.** $0.01020<c<2\gamma<1.1652$.

The [tracking bound](brownian-constant.md#3-a-lower-bound-by-tracking-brownian-motion) and a variation inequality give the lower endpoint. A second AI agent checked the replacement argument in outline. No human has read it.

*Upper bound.* By Lemma 3 of mesh-excess.md $|\kappa_p|\le\frac12\lambda_p$ in $K_r$, and $\sum\lambda_p\le2\ell$. So $\beta(r)\le1$. With `plain_kinks_ge` alone, without section 2, $c\le2\gamma$. The strict inequality uses the uniqueness of the ground state: at an isolated $p\in K_0$ with $|\kappa_p|=\frac12\lambda_p$ the point $p$ could be dropped at no cost, by the split identity. Then $K_0\setminus\{p\}$ would be a second ground state. So $|\kappa_p|<\frac12\lambda_p$ almost surely for all $p\in\mathcal K$, and $\beta<\frac12\mathbb E\sum_{p\in\mathcal K\cap[0,1)}\lambda_p\le1$. $\square$

**Lemma 5 (variation of the slope, Paper).** For any measurable finite
chain on $[0,\ell]$, let $s$ be its step function of slopes, $V$ its
total variation including the jumps from and to zero at the ends, and
$N(K)=\int s^2$. For $a>0$,
$$
\frac34\mathbb E N(K)\le a\mathbb E V+\frac{\pi^2\ell}{24a^2}. \tag{4.1}
$$

*Proof.* For each sign $\sigma=\pm1$ and $u>0$ take the runs of consecutive
bins on which $\sigma s>u$. Since $\sum s\,\Delta W=N(K)$, we have
$$
\frac34 N(K)-aV
=\sum_\sigma\int_0^\infty\sum_{\text{runs }I}
\left(\sigma\Delta_I W-\tfrac12 u|I|-2a\right)\,du .
$$
The length term integrates to $N(K)/4$, and each run crosses
its level twice, counting the ends.

Fix the sign and level. Reflect $X(t)=\sigma W(t)-\mu t$, $\mu=u/2$,
on $[0,2a]$ starting at zero. Write $Y=X+L-U$ with continuous
nondecreasing pushes at the lower and upper endpoints respectively,
both initially zero. One can construct them by alternating one-sided
reflection at the two barriers, switching on hitting the opposite
barrier. Uniform continuity gives finitely many switches on a compact
interval. On every interval $I$,
$\Delta_I X-2a\le\Delta_I U$, so the sum for *any* disjoint runs
is at most $U(\ell)$, including runs chosen with knowledge of the future.

Take $g(0)=0$, $g'(x)=(e^{2\mu x}-1)/(e^{4a\mu}-1)$.
Then $g'(0)=0$, $g'(2a)=1$ and
$g''/2-\mu g'=\mu/(e^{4a\mu}-1)$. Itô's formula and $g\ge0$ give
$\mathbb E U(\ell)\le\ell\mu/(e^{4a\mu}-1)$.
Integrate the nonnegative bound over levels and both signs.
The reflection construction is measurable in the drift, and
$\int_0^\infty x/(e^x-1)\,dx=\pi^2/6$ gives (4.1). $\square$

*Lower bound in Theorem 4.* Use the penalized chains of
[section 2 of the finite-chain proof](phi-law-finite.md#2-model-and-constants)
with no forbidden knots. Take even $M$ large at fixed mesh $\delta$,
then $\delta$ small, then the penalty parameter small, as in
[kinkLim_spec](../lean/PhiFinite/ConstDensity.lean). The two endpoint
jumps have mean sum at most $2\sqrt{\mathbb E N(K)/\delta}=o(\ell)$
at fixed mesh. Lemma 1 there bounds the added cost per length by
$O(\sqrt{e\delta})+e\delta/\ell^2$. Thus the ordinary expected cost per length
approaches $C$ in this order of limits. By the
[cost shares](brownian-constant.md#1-existence-bounded-boundary-error-and-a-scaling-identity)
the mean noise per length approaches $N=2C/3$. One can take a diagonal
sequence meeting all three tolerances, without assuming separate limits
at fixed mesh. Divide (4.1) by $\ell$ and take $a=\pi/\sqrt{6N}$ to get
$$
\text{kinkLim}\ge \frac{N}{2a}=\frac{2C^{3/2}}{3\pi},
\qquad c\ge \frac{4\gamma}{3\pi}C^{3/2}. \tag{4.2}
$$
This uses the Lean identity for $c$ and does not require uniqueness of
the ground state. The same lower bound on variation holds for the plain
chains in the lower limit.

The [certificate](../sim/constc/bound.py) uses $C>0.11946$ and
$0.5825<\gamma<0.5826$. For the latter it multiplies $\gamma$ by
$(\sqrt2-1)\sqrt{2\pi}$ to obtain the alternating sum of $1/\sqrt{j+1}$
starting at $j=0$. Its Euler transform has terms
$2^{-k-1}\sum_{j=0}^k(-1)^j\binom{k}{j}/\sqrt{j+1}$.
Indeed $1/\sqrt{j+1}$ is the $j$th moment of $X=e^{-Z^2/2}$ for a
standard normal $Z$. Expand $1/(1+X)$ in powers of $(1-X)/2$.
The remainder after 24 terms is between zero and $2^{-24}$. $\square$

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
* **An explicit upper bound below $2\gamma$.** The conditions $|\kappa_p|\le\frac12\lambda_p$ for all knots, with the known shares of bias and noise, allow $\beta=1$: take very short bins almost everywhere. So deterministic conditions at single knots are not enough. One needs an explicit lower bound for the length covered by long bins, or for $\frac12\lambda_p-|\kappa_p|$. A count of all points that look like a knot does not help, because its mean is infinite for short bins on one side.
* **A better lower bound.** At the simulated $C=0.2197$, (4.2) would give about $0.025$, still far from the simulated $c=0.152$.
* **Monotonicity** of $\sqrt r(\varphi(r)-C)$. The simulation shows a decrease from $r=2^5$ to $2^{14}$. I have no proof. Proposition 7(a) is much weaker.
* **In Lean.** The lower bound in Theorem 4 needs Lemma 5, the shares $\frac13,\frac23$, the tracking bound and `kinkLim`. The upper bound needs `plain_kinks_ge` and Lemma 3 of mesh-excess.md. Theorem 1 uses the ground state. With finite chains it would need the count of near ties at a maximum, and Lemma 9 of phi-law-finite.md without a penalty.
