# Referee report on `constant-c.md`

*Written by an AI agent (Claude), not the author of the note. No human has checked it.* I read sections 1 to 6 of [constant-c.md](../notes/constant-c.md) and looked for an error in every step. I used [limit-constants.md](../notes/limit-constants.md) (Theorem H, Lemmas 9 to 14), Lemmas 3 and 5 of [mesh-excess.md](../notes/mesh-excess.md), Lemma 1 of [phi-law-finite.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/phi-law-finite.md), [brownian-constant.md](../notes/brownian-constant.md) and [parabolic-excursions.md](../notes/parabolic-excursions.md) as given. I only checked that they say what the note needs.

## 1. Verdict

| Statement | Verdict |
|---|---|
| Theorem 1, $\beta(r)\to\beta=$ `kinkLim` | correct, given the quoted lemmas and the uniqueness of the ground state. Points 2 and 3 are missing sentences |
| Corollary 2, Lemma 3 | correct |
| Lemma 5, Theorem 4 (both bounds, also the strict one) | correct. Numbers confirmed |
| Proposition 6, Proposition 7 | correct |
| Lemma 8 | correct, but the proof has a gap (point 1). A repair is given |
| $c=0.152\pm0.005$ (route 1) | follows from the data. The range is defensible, and rather wide than narrow |
| $c=0.151\pm0.010$ (route 2) | the centre is fine, the range is too narrow (point 4) |

I found no error that breaks a claim.

## 2. Findings

### Errors that break a claim

None.

### Gaps that need an argument

**1. Lemma 8, uniform integrability.** *Place:* section 3. "The sums are at most those of all $|\kappa_p|$, which are uniformly integrable by section 2." Section 2 proves this for the knots in $[0,1)$. A jump between two consecutive bins of length at least $\rho$ is bounded by the sum of $|\kappa_p|$ over the whole run between them, and this run can leave the window. So the sum in a window is not bounded by $S_r$. *Repair:* spread each jump over its run. Let $J$ be the jump of a run and $T=\sum|\kappa_p|$ over its knots, so $|J|\le T$. Put
$$X_r=\sum_{p\in K_r\cap[0,1)}|\kappa_p|\,\frac{|J(p)|}{T(p)},\qquad 0\le X_r\le S_r ,$$
where $J(p),T(p)$ belong to the run of $p$, and the term is $0$ if $T(p)=0$. The sum over all knots is the total variation of the sequence. So $\mathbb EX_r$, for a random mesh point as origin, is $\beta_\rho(r)$ up to $o(1)$ from the ends. $X_r$ is uniformly integrable, because $S_r$ is. Let $\rho$ be so small that gaps longer than $\rho$ occur. Small $\rho$ are enough for $\beta_\rho\uparrow\beta$. Then $K_0$ has such gaps on both sides of $[0,1)$, by ergodicity, so the runs that meet $[0,1)$ have tight length. Theorem 1 holds for every rational interval in place of $[0,1)$, by the same proof. Cut inside the long gaps. So the sum of $|\kappa_p|$ over each run, and over its part in $[0,1)$, converges to its value for $K_0$. The slopes of the long bins converge too. So $X_r$ converges in probability, and the claim follows.

**2. Theorem 1, one path for all $r$.** *Place:* section 2, "Pass to a subsequence with almost sure convergence". The path seen from the random mesh point, $W^\circ=W(t_r+\cdot)-W(t_r)$, is a different one for each $r$. Lemma 9 compares $K_r^\circ$ with $K_0(W^\circ)$ for this $W^\circ$, so there is no fixed $K_0$ yet. *Repair:* $W^\circ$ has the same law for all $r$. Realize it as one path $W$, and draw $K_r^\circ$ from its conditional law given $W^\circ=W$. The origin is a mesh point, so the mesh is $\frac1r\mathbb Z$ in these coordinates. This is also what Lemma 13 needs, because there the path is fixed and the mesh is $\frac1r\mathbb Z$.

**3. Theorem 1, near ties for random $p$.** *Place:* section 2, end of the step $m=1$. Lemma 13 is for the maximum $\theta_Q$ on one rational interval $Q$. The points $p$ are chosen by $K_0$. *Repair:* one line. For $\eta>0$ finitely many $Q$ give all isolated points in $[0,1)$ that are ends of a gap in $\mathcal G$, with probability at least $1-\eta$. For each $Q$ use Lemma 13 with $Y=1\{\theta_Q\in\mathcal K,\ \kappa>0\}$, and the same for $-W$. The probability that the two least values of $R(n-U)$, $|n|\le\varrho$, differ by less than $x$ tends to $0$ as $x\to0$, because for fixed $U$ each difference has a continuous law. No rate and no other uniformity is needed.

**4. Route 2, the exponent.** *Place:* section 3. The data do not determine the exponent, and the note gives no argument for one. My fits to the printed $c(r,2r)$ with $r\ge2^8$, $11$ degrees of freedom:

| $e$ | 0.125 | 0.2 | 0.27 | 5/14 | 0.4 | 0.5 | 0.5 and 1 |
|---|--:|--:|--:|--:|--:|--:|--:|
| $c$ | 0.111(4) | 0.138(3) | 0.149(2) | 0.158(2) | 0.160(2) | 0.165(1) | 0.160(3) |
| $\chi^2$ | 17.0 | 12.9 | 11.5 | 11.9 | 12.9 | 16.4 | 12.5 (10 df) |

From $r=2^{10}$ on all of them have $\chi^2$ between $11.0$ and $12.9$ on $9$ or $8$ degrees of freedom. So values from about $0.138$ to $0.165$ are possible, and the range $\pm0.010$ around $0.151$ contains neither end. *Repair:* say $0.151\pm0.015$, or give a reason for an exponent. The heuristics that I can offer give $\frac12$ for the second order term at an isolated knot, and $\frac5{14}$ at the end of a long gap that is an accumulation point: the best knot at distance $x$ from the end misses the height by about $r^{-1}x^{-1/2}=D$, the cost is $x+D^{3/2}$, so $x\approx r^{-6/7}$. These exponents give $0.154$ to $0.165$, above the centre of route 1 but compatible with it. Route 2 stays a rough test of $c=2\gamma\beta$. This does not touch the result $0.152\pm0.005$, which comes from route 1.

### Small points

**5.** *Section 3, monotonicity as a test for the exponent.* $e=\frac15$ is excluded because the limits fall in $\rho\downarrow0$. The limits for $e=\frac25$ fall too, from $0.1296$ to $0.1290$. The argument is still right for $\frac15$, since there the drop is large ($0.0054$) and the residuals are up to seven times larger. With $e=\frac12$ the limits from $2^{16}$ on are $0.1080,0.1239,0.1290,0.1304,0.1305$ for $\rho=\frac12,\dots,\frac1{32}$. They are monotone and have the best or nearly the best residuals. I suggest to add this line. The exponent $\frac12$ also has a reason: at an isolated knot with bins $L,L'$ the mesh knot misses the height by $a_r\approx\gamma r^{-1/2}$ in the mean, and this changes $|\kappa|$ by $+a_r(\frac1L+\frac1{L'})$.

**6.** *Section 3, the rest beyond $\rho=\frac1{32}$.* "Should be below $0.001$" has no reason in the note. Heuristic reason: an isolated point at scale $\rho$ needs an excursion of $W-c_0$ of length about $\rho$ that comes back to within $\rho^2$. There are about $\rho^{-1/2}$ excursions, each has probability about $\rho^{3/2}$, and the kink is about $\rho$. So $\beta-\beta_\rho$ is of order $\rho^2$. The gains with $e=\frac12$ ($0.0159,0.0051,0.0014,0.0001$) agree with a factor near $4$. The rest is then well below $0.001$.

**7.** *Section 1, "$\beta(r)-\beta$ is of order $r^{-1/5}$ ... fits the simulation".* With one term it does not fit. The local exponent rises from $0.14$ to $0.19$, and $r^{-1/8}$ fits better, as the note says itself in "A trap". Better: "is compatible with the simulation if a second term is allowed".

**8.** *Theorem 1, $\beta(r)$ and $\ell_r$.* $\beta(r)$ is a limit in $\ell$ at fixed $r$. Say: choose $\ell_r\ge r$ with the mean at $\ell_r$ within $\frac1r$ of the upper (or lower) limit. The knots near the two ends contribute $O(\ell^{1/3})$, since $\mathbb E\max L\le(\mathbb E\sum L^3)^{1/3}$. For real $r$ a window of length $1$ contains $r+O(1)$ mesh points. For $\ell$ that is not a multiple of $u=\lceil r\rceil/r$, Lemma 5 of mesh-excess.md needs one or two more bins of bounded mean cost.

**9.** *Proposition 6.* For $\ell\notin\frac1r\mathbb Z$ add one bin at the end. Lemma 9 is used with $\vartheta_j\to0$. For the lower bound the atoms are enough ($\mathrm{TV}(s_0)\ge\sum|\kappa_p|$), so Corollary 2 is not needed.

**10.** *Proposition 7.* Where $\varphi$ is differentiable, $B(r)=\frac13(\varphi-r\varphi')$ for every subsequence of $\ell$. So the full limits $B(r)$ and $N(r)$ exist for almost every $r$. The note can say so. This also shows that the integrals in (c) do not depend on the choice.

**11.** *Section 3, window.* The edge of the path is felt at distance $3$ to $5$. For $r=64$ the density of the kinks is $0.2741(8)$ in $[3,4)$, $0.2695(7)$ in $[4,5)$ and $0.2687(1)$ inside. So the window $[3,\ell-3]$ gives $\beta(r)$ too large by about $0.00015$ for length $100$ and $0.0003$ for length $50$. This is below the sampling error.

## 3. What I verified by proof

* **Theorem 1.** *Lemma 9* has no penalty in its statement, allows any mesh width $\vartheta_j\to0$ and random mesh points, and needs only $\mathbb EF(K_r)\le\mathbb E\inf F+o(\ell)$. This follows from Lemma 5 of mesh-excess.md, $\varphi(r)\to C$ and $\mathbb E\inf F\ge C\ell$. *Lemma 3 of mesh-excess.md* is stated for $\varepsilon>0$. The proof works for $\varepsilon=0$. *Uniform integrability:* $\sum_{p\in[0,1)}\lambda_p\le2+L+L'$, and $\mathbb EL^2=\frac1\ell\mathbb E\sum L^3$ exactly, for a random mesh point. *Three classes:* every knot in $[0,1)$ has no big bin next to it (both bins are then inside $[0,1]$ and are counted twice at most), or it is near an end of a gap in $\mathcal G$. A bin next to $k$ at an accumulation point is never big, since $K_r$ has knots near $a+\delta_1$ for each small $\delta_1$. All slopes between $k$ and $q$ lie within $q-k$ of each other, so the slope to the right of $k$ is within $\delta_1+o(1)$ of the mean of $s_0$. Isolated points of $K_0$ that are the end of no gap in $\mathcal G$ have two small gaps, so $\sum'|\kappa_p|\le\varepsilon$, and the knots of $K_r$ near them are in the first class. An isolated point with one large and one small gap is in the third class.
* **Exactly one knot.** Lemma 14 holds for a cluster of any number of knots, for given path and $p$, and has no penalty. Its bound contains the change of the outer bins and slopes. I did the second replacement again: with $W(t_0)=W(p)-a_r$ and $t_0-p=u$ the squares change by $2(s_r-s_l)a_r+a_r^2(\frac1L+\frac1{L'})+O(|u|)$ and the cubes by $O(|u|)$. The sign is right: $\kappa_p>0$ goes with a local maximum of $W$. $\sqrt ra_r$ and $r|t_0-p|$ are tight, so the inequality $\max(\cdot)\le a_r+o(r^{-1/2})$ follows. $a_r$ is also a lower bound for both heights, since $k_1,k_m$ are mesh points. Mesh points at distance $\gg\frac1r$ are excluded by the last claim of Lemma 13. The rest is point 3.
* **`kinkLim`.** `lawC_eq_zeta` has the factor $2\gamma$ in the same units as Theorem H. `plain_kinks_ge` gives the lower half for the plain chain, as the note says.
* **Corollary 2, Lemma 3.** Lower semicontinuity of the total variation under convergence almost everywhere. The zero in a gap contradicts (5.1) for the two ends of the gap alone. Lemma 12 is needed, and is available.
* **Theorem 4.** (4.1) with both boundary terms. $\sum_{p\in J}\lambda_p\le2h+L_J+L_J'$: a bin inside $J$ counts at most twice, a bin over one end once, and a bin over both ends leaves no knot in $J$. The mean over $U$ of $\sum L_J^2$ is $\frac1h\sum L^3$ for the left ends and for the right ends, because the chain does not depend on $U$. $f_J$ depends on $W$ and $U$, and Cauchy and Schwarz is used on the product space, so no independence of $f_J$ and $L_J$ is assumed. $\mathbb E\sum f_J^2=\ell e_2$ and $\mathbb E\sum f_J=\ell h^{-1/2}e_1$. Both tail integrals, with $\int4(x-M)e^{-2x^2}dx\le\frac{e^{-2M^2}}{4M^2}$. The bracket is increasing in $N$, since $Nh\ge4.2>\frac14$. The ends are $O(\sqrt{\ell h/\delta})$. $\theta=\frac32$ is Lemma 1 of phi-law-finite.md, and the shares $\frac13,\frac23$ hold for this chain, since they only need $\mathbb EF/\ell\to C$. The order of limits ($\ell$, then $\delta$, then the penalty) is the one of `kinkLim_near`. Strict bound: $K_0\setminus\{p\}$ has the same cost between any two of its points, and another curve, because $\kappa_p\ne0$. So it contradicts uniqueness. This part uses Theorem H, as the note says.
* **Proposition 6.** Both directions, Fatou, and $\mathbb E\inf F\ge C\ell$ for the last step.
* **Proposition 7.** Scaling exponents $\mu^2$ and $\mu^{-1}$, (a), the local Lipschitz bound, the equality of derivatives at $\mu=1$, and the integration by parts: $\frac13+\frac12=\frac56$, bracket $cR$, result $\frac12cR$.
* **Heuristics of section 2.** $L\approx r^{-2/5}$, $r^{1/5}$ bins, extra kinks $r^{-1/5}$, cost $r^{-1}$ follow from the stated assumptions. They are heuristics.

## 4. What I verified by computer

My own programs. They are not the ones of the note. The solver is an exact dynamic program over **all** mesh points. It skips blocks only by a lower bound for the cost, so it is exact, and it reaches $r=2^{16}$.

* **Bounds.** (4.2) with 40-digit decimals: $\beta(r)\ge3.1168\cdot10^{-4}$ and `kinkLim` $\ge2.9119\cdot10^{-4}$, so $c>3.39\cdot10^{-4}$. $2\gamma=1.165194$. $0.0079$ for the simulated interval, and $2.4\cdot10^{-3}$ (6.7 times more) if $C>0.1$ were known. The best $h,M$ are those of the note. (4.1), $|\kappa_p|\le\frac12\lambda_p$ and the bound for $\sum_{p\in J}\lambda_p$ held on all test paths with random grids.
* **Bias of the adaptive refinement.** The program of the note, with its own tolerances, against the exact optimum on the same path:

| $r$ | paths, length 26 | mean loss per unit length | change of $\beta(r)$ | of $\beta_{1/8}$ | of $\beta_{1/32}$ |
|---|--:|--:|--:|--:|--:|
| $2^{10}$ | 80 | $2.3\cdot10^{-6}$ | $0$ | $0$ | $0$ |
| $2^{12}$ | 80 | $7.7\cdot10^{-6}$ | $1.3(8)\cdot10^{-4}$ | $-0.1(2)\cdot10^{-4}$ | $-1.0(9)\cdot10^{-4}$ |
| $2^{14}$ | 80 | $8.8\cdot10^{-6}$ | $-0.3(22)\cdot10^{-4}$ | $-0.1(2)\cdot10^{-4}$ | $1.1(7)\cdot10^{-4}$ |

  One path to $2^{16}$ agreed at every level. Beyond that I could only compare the default tolerances with wider ones (`T=8 A=2 PF=1`) on 20 paths of length 20 to $2^{18}$: loss $1.5\cdot10^{-5}$, change of $\beta(r)$ $-3(2)\cdot10^{-4}$, and below $2\cdot10^{-5}$ for $\beta_{1/4},\dots,\beta_{1/32}$. The share of paths with a suboptimal chain grows with $r$ (about a third at $2^{14}$, two thirds at $2^{18}$), but the loss is tiny and the net kinks do not see it. For $c(r,2r)$ the loss is worth at most a few times $10^{-3}$, as the note says.
* **The table of section 3.** 292 own paths of length 106 to $r=2^{12}$: bins agree within $0.3$ percent, and $\beta(r)$, $\beta_\rho(r)$ are lower than in the note by $0.001$ to $0.003$, one to three standard errors, with the same sign at all levels because the errors are common. Since this could be a bias, I ran more paths at low levels: $\beta(32)=0.28130(9)$, $\beta(64)=0.26868(12)$, $\beta(256)=0.24486(20)$, against $0.2816(4),0.2689(3),0.2454(3)$. So it was a fluctuation of my first sample, and these values of the note are right. My $c(r,2r)$ for $r=2^5,\dots,2^{11}$ agree within $1.3$ standard errors ($0.1757(46)$ against $0.1784(12)$ at $2^{11}$).
* **A second look at the limit.** Knots at the places of the maximum and minimum of $W$ in cells of width $2^{-13}$, path sampled at $2^{-19}$, 80 paths of length 56, paired with the mesh $2^{-11}$ and shifted by the value of the note there. This gives $\beta_{1/2}=0.1088(7)$ and $\beta_{1/4}=0.1267(8)$, and $0.1287(8)$ for $\beta_{1/4}$ with cells $2^{-11}$, so it still falls. This is compatible with the limit $0.124$. For smaller $\rho$ the cells are too coarse to say anything. $\varphi(2^{11})$ minus the cost of this chain is $0.00338(8)$, in line with route 2.
* **One knot at an isolated point.** 10 paths of length 26, isolated knots of the chain for $2^{15}$ with $|\kappa|\ge0.05$ and both bins at least $\frac18$. For $r=2^{12}$ the coarse chain has the same neighbours in 76 of 80 cases. In 96 percent of these there is one knot, and in 93 percent it is $t_0$. For $2^8$ and $2^{10}$: 98 and 94 percent, 94 and 88 percent. This agrees with the claim, but the sample is too small to show the limit $1$.

**The range $0.147$ to $0.157$.** My fits to the printed table give, for $\rho=\frac18,\frac1{16},\frac1{32},\frac1{64}$ from $2^{16}$ on, $0.1290,0.1304,0.1305,0.1301$ with $e=\frac12$, $0.1286,0.1296,0.1290,0.1272$ with $e=\frac25$ and $0.1293,0.1309,0.1315,0.1320$ with $e=0.6$. So the extrapolation moves $\beta$ by about $\pm0.0015$, the sampling error (twice) is $0.001$, and solver and window are below $0.0003$. I would say $\beta=0.1305\pm0.003$, so $c=0.152\pm0.0035$. The stated range is **defensible and a little too wide**. It relies on an exponent of at least about $0.4$ for $\beta_\rho(r)$. This is supported by the residuals and by the reason in point 5, but it is not proved. $\beta>0.122$, $c>0.142$ hardly depends on it.

## 5. What I did not check

* The proofs of Theorem H, Lemmas 9 to 14, the uniqueness of the ground state and the Lean theorems. I read their statements, and the proofs of Lemmas 9, 13 and 14.
* The certificates for $0.030004<C<0.4295$.
* The raw runs of the note. They are not kept, so I could not repeat the weighted fits with the correlations between levels, nor the values above $r=2^{16}$ with an exact solver. There the test is only against wider tolerances of the same program.
* The interval $0.2075\le C\le0.2262$.
* `check_small.py` and `tol.py` were read, not run.
* Section 6, except the numbers $0.008$ and "six times more", and the remark that $\beta=1$ is compatible with the conditions at single knots, which I only checked for plausibility.
* The exponents in points 4 to 6 are my heuristics, not proofs.
