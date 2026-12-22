# Is the finite-bandwidth count constant strictly larger than $\kappa$?

**Status: open problem, with partial results. Not refereed.** Nothing in [limit-law.md](limit-law.md) or [theorems.md](theorems.md) depends on this note.

**The questions.** Let $\Phi$ be the function of [limit-law.md](limit-law.md). Scale the Brownian problem there so that the curvature is one and the bandwidth is $B$, and let $\psi(B)$ be the density of $X_B=W-u_B$ at zero. Then
$$\Phi(s)=s^{1/6}\psi(s^{1/3}),\qquad\psi(\infty)=\kappa .$$

1. Is $\psi(B)>\kappa$ for all finite $B$, that is $\Phi(s)>\kappa s^{1/6}$ for all $s$? If so, a pilot fit with $\int\sqrt f<\infty$ and $f$ not uniform has the oracle's count only if $nb^3\to\infty$.
2. Is $\psi$ decreasing?

In terms of $\Phi$ the expansion below reads $\Phi(s)=\kappa s^{1/6}\{1+\frac{A/\kappa}s+o(\frac1s)\}$.

**Answer in short.** Neither question is settled here. I have no proof and no counterexample.

* *Proved, trivially:* $\psi(B)>\kappa$ for all $B\le B_0$, with a non-explicit $B_0$, because $\psi(B)\asymp B^{-1/2}$ and $\kappa<\infty$.
* *Heuristic, matched by simulation:* $\psi(B)=\kappa+A B^{-3}+o(B^{-3})$, where
$$A=-\frac{\kappa}{36\sqrt\pi}-\Bigl(\frac1{\sqrt{2\pi}}-\frac1{8\sqrt\pi}\Bigr)f''(1),\qquad A/\kappa\approx4\text{ to }5.5 .$$
  Here $f(r)$ is the oracle count density when the data have curvature $r$ and the target has curvature $1$. So for large $B$ Question 1 becomes a
  sign question about **one** pure oracle quantity: is $f''(1)<-0.048\,\kappa$? Numerically $f''(1)\approx-10\kappa$ to $-17\kappa$.
* *Numerical:* $\psi(B)>\kappa$ at all 17 bandwidths tried in $[0.9,12]$, and $\psi$ decreases along them.

Sections 1 to 4 contain proofs, except where a hypothesis is named. Section 5 is heuristic, section 6 numerical, section 7 lists what is open.

## 0. Notation

$X=W-u$, $\lambda=W_B''$, $\rho_a(x)=a^{-1}\rho(x/a)$ with $\rho$ smooth, symmetric, supported in $[-1,1]$.
$W_B=\phi_B*W$, $\phi_B$ the $N(0,B^2)$ density, $u_B$ the ground state curve for bandwidth $B$, $u_\infty$ that of the oracle problem.
For a knot set $K$, $u_K$ is the curve with $u_K=W$ on $K$, $u_K''=-1$ off $K$.
$C=\mathbb E(u_\infty')^2$ is the oracle cost density. Quoted inputs: Lemma 5 and Theorem 3 of `mean-constant.md`; for finite $B$, existence,
uniqueness and stationarity of $u_B$ from limit-law.md, sections 2 to 4.

## 1. The pilot is an external field

**Proposition 1 (exact, pathwise).** For $p<q$ in $K$,
$$\int_p^q(u_K'-W_B')^2=\int_p^q(u_K')^2-2\int_p^q\lambda\,(W-u_K)\,dt+c(W,p,q),$$
where $c$ does not depend on $K$.

*Proof.* Expand the square. By parts, $-2\int u_K'W_B'=-2[u_KW_B']_p^q+2\int u_K\lambda$. Now $u_K=W$ at $p,q$, and $u_K=W-X_K$. $\square$

So $u_B$ solves the oracle problem with the reward $2\int\lambda X$ added. The field has
$$\operatorname{Var}\lambda(t)=\frac1{4\sqrt\pi\,B^3},\qquad \mathbb E[\lambda(t)\,dW(s)]=\phi_B'(t-s)\,ds .\tag{1}$$

**Proposition 2 (overfitting inequality).** $\mathbb E[u_B'W_B']-\mathbb E[u_\infty'W_B']\ \ge\ \tfrac12\bigl(\mathbb E(u_B')^2-C\bigr)\ \ge0.$

*Proof.* $\mathbb E(u_B'-W_B')^2<\infty$, by comparison with partitions into bins of length in $[1,2)$ and Fatou, and $\mathbb E(W_B')^2<\infty$. Both curves are
stationary factors of the ergodic increments of $W$. On $[0,T]$ let $p,q$ be the first and last knots of $K_B$. Compare $K_B$ with the set made of $p$, the
knots of $K_\infty$ in $[p+1,q-1]$, and $q$. The two linking gaps have length at least one, and their cost is tight as $T\to\infty$, by stationarity.
Divide by $T$ and use the ergodic theorem: $\mathbb E(u_B'-W_B')^2\le\mathbb E(u_\infty'-W_B')^2$. The same argument with the roles exchanged and $B=\infty$ gives
$C\le\mathbb E(u_B')^2$. Expand the first inequality. $\square$

This says that $u_B$ follows the pilot noise more than the oracle does. It does not mention the density at zero.

**Proposition 3 (virial identity).** For the oracle, $\mathbb E s_K^2=\tfrac23C$ is the density of $\sum(\Delta W)^2/h$, and the density of $\sum h^3/12$ is $\tfrac13C$.

*Proof.* The scaling in section 4 of `mean-constant.md` gives minimal cost density $\gamma^{2/3}C$ for $V_\gamma$. The optimal $K$ for $\gamma=1$ is a competitor
(linking as in Proposition 2), so $\gamma^{2/3}C\le Q+\gamma^2\mathcal B$ for all $\gamma>0$, with equality at $\gamma=1$. Differentiate there: $\frac23C=2\mathcal B$. $\square$

## 2. Sum rules from slope invariance

Adding $\varepsilon t$ to $W$ changes $V$ by a telescoping sum. So $u$ becomes $u+\varepsilon t$ and $X$ does not change.

**Theorem 4 (oracle, proved).** Let $\Delta_R=W(R)-W(-R)$. For each $a>0$, as $R\to\infty$,
$$\mathbb E[\rho_a(X(0))\,\Delta_R]\to0,\qquad \mathbb E[(u(1)-u(0))\,\Delta_R]\to1 .$$
The second statement says that the cross-covariance of $u'$ with the noise $dW$ has total mass exactly one.

*Proof.* *Localization.* In the event $\mathcal A$ of Lemma 5 replace the guard $B_1+s$ by $B_1+s/2$. It still has positive probability for large $B_1$. Split the guard at distance
$\sqrt R/3$ and take places $i$ spaced by at least $\sqrt R$. The truncated events use disjoint increments, so they are independent, each with probability at least $p_0>0$, and there are about
$\sqrt R$ of them on each side. A guard is violated beyond distance $\sqrt R/3$ with probability at most $Ce^{-c\sqrt R}$. Hence, off an event $N_R$ with
$P(N_R)\le Ce^{-c\sqrt R}$, there are good places $i<-1$ and $j>2$ whose local windows lie in $[-R,R]$.

*Stability.* Let $h_R'=\mathbf 1_{[-R,R]}$, $h_R(0)=0$, $|\varepsilon|\le\frac12$. Then $W^\varepsilon=W+\varepsilon h_R-\varepsilon t$ equals $W$ on $[-R,R]$ and gains slope $-\varepsilon$ outside, which the
spare $s/2$ in the guard allows. Its ground state exists a.s. (Cameron–Martin and slope invariance). Off $N_R$, Lemma 5 applies to $W^\varepsilon$ with the same points $t_i^*,t_j^*$, and between them the
proof of Theorem 3 gives a unique minimizer. So off $N_R$ the ground state of $W+\varepsilon h_R$ is $u+\varepsilon t$ on $[-1,2]$.

*Moments.* Between common points $p<q$ the energy is at most the cost of a partition into bins of length in $[1,2)$ (one bin if $q-p<1$; $q-p$ is bounded below). With the tail of $N_R$, $u(1)-u(0)$ has all moments.

*Conclusion.* Let $G$ be either functional, and $c=0$ or $1$ its shift. By Cameron–Martin $F(\varepsilon)=\mathbb E\,G(W+\varepsilon h_R)=\mathbb E[G\,e^{\varepsilon\Delta_R-\varepsilon^2R}]$. So $F'(0)=\mathbb E[G\Delta_R]$, and
$|F''|\le C_GR$ for $|\varepsilon|\le R^{-1/2}$. By stability and Cauchy–Schwarz $|F(\varepsilon)-F(0)-c\varepsilon|\le C_GP(N_R)^{1/2}$. Thus
$|F'(0)-c|\le C_G\bigl(P(N_R)^{1/2}/\varepsilon+R\varepsilon\bigr)$. Take $\varepsilon=P(N_R)^{1/4}$, or $e^{-c\sqrt R/4}$ if that is larger. $\square$

**Proposition 5 (a formula for the density, every $B\in(0,\infty]$, proved).** Let $\psi_a''=\rho_a$ with $\psi_a'$ odd. Then
$$\mathbb E\rho_a(X(0))=-2\lim_{\delta\downarrow0}\delta^{-1}\,\mathbb E\bigl[\psi_a'(X(0))\,(W(\delta)-W(0))\bigr].$$

*Proof.* By stationarity $\mathbb E[\psi_a(X(\delta))-\psi_a(X(0))]=0$ ($\psi_a$ is Lipschitz and the increment is integrable). Expand to second order, with $\Delta X=\Delta W-\Delta u$ and
$\mathbb E(\Delta u)^2\le\delta^2\mathbb E(u')^2$. The remainder is at most $C_a(|\Delta W|^3+|\Delta u|^2)$ in mean, so $o(\delta)$. Cross terms are $O(\delta^{3/2})$.
$\delta^{-1}\mathbb E[\rho_a(X(0))(\Delta W)^2]=\mathbb E\int_0^1\rho_a(X_t)\delta^{-1}(W_{t+\delta}-W_t)^2dt\to\mathbb E\rho_a(X(0))$, since these random measures converge to Lebesgue measure in probability and have bounded second moments.
$\Delta u/\delta\to u'(0)$ in $L^2$ (average over $t\in[0,1]$). Finally $\mathbb E[\psi_a'(X(0))u'(0)]=0$: time reversal preserves the law of $(W,K)$ and $X(0)$ and changes the sign of $u'(0)$. $\square$

## 3. An exact formula for $\psi'(B)$

Write $Y=W+t^2/2$. For finite $B$ the pilot is $\phi_B*Y$ up to a constant. So the whole problem is a **fixed functional of $Y$**, and the curvature enters only through the
drift of $Y$. Hence the curvature is a Cameron–Martin shift. This fails at $B=\infty$, where the target is not a function of $Y$.

For bounded smooth compactly supported $g$ let $D_g(\gamma)=\mathbb E\,g(X(0))$ when data and target have curvature $\gamma$ and the bandwidth is $B$. Scaling gives
$$D_g(\gamma)=\mathbb E\,g\bigl(\gamma^{-1/3}X_{\gamma^{2/3}B}(0)\bigr).\tag{2}$$

**Hypothesis (H$_B$).** Let $q_R'(t)=\max(-R,\min(t,R))$. For small $\varepsilon$ the replacement of $Y+\varepsilon t^2/2$ by $Y+\varepsilon q_R$ changes $\mathbb E\,g(X(0))$ by at most $C_kR^{-k}$ for every $k$.
(For the oracle the proof of Theorem 4 has a much better tail. For finite $B$ I have not proved H$_B$.)

**Theorem 6 (conditional on H$_B$).** $D_g$ is $C^\infty$ near $\gamma=1$, and with $T_R=\int q_R'\,dW$,
$$\lim_R\mathbb E[g(X(0))\,T_R]=\tfrac23B\,\partial_B\mathbb E\,g(X_B(0))-\tfrac13\mathbb E[X_B(0)\,g'(X_B(0))].$$
If also $g=\rho_a$ is allowed to concentrate ($a\to0$, limits exchanged), then with $\chi(B)=\lim_{a}\lim_R\mathbb E[\rho_a(X(0))T_R]$
$$\boxed{\;B\,\psi'(B)=\tfrac12\bigl(3\chi(B)-\psi(B)\bigr).\;}\tag{3}$$

*Proof.* (The kink of $q_R$ has infinite Cameron–Martin norm, so cut $q_R'$ off to zero at distance $2R$; H$_B$ is meant for this version.) Then $F_R(\varepsilon)=\mathbb E\,g(X(0))[Y+\varepsilon q_R]$ is analytic with
$|F_R^{(k)}|\le C_kR^{3k/2}$ for $|\varepsilon|\le R^{-3/2}$, and by re-centring at any small $\varepsilon$ also near it. $|F_{2R}-F_R|\le C_kR^{-k}$ for all $k$. Interpolation between these bounds makes all derivatives summable over
$R=2^j$. So $D_g$ is smooth with $D_g'(1)=\lim F_R'(0)=\lim\mathbb E[g(X(0))T_R]$. Differentiate (2). For $g=\rho_a$ use $-\mathbb E[X\rho_a'(X)]\to\psi(B)$. $\square$

**Consequences (same conditions).** $\psi'(B)<0\iff\chi(B)<\psi(B)/3$, which is Question 2. Integrating (3) from $B$ to $\infty$,
$$\log\frac{\psi(B)}\kappa=\frac12\int_B^\infty\Bigl(1-\frac{3\chi(b)}{\psi(b)}\Bigr)\frac{db}b,$$
so Question 1 asks whether this integral is positive.

**Why this does not give a countable exceptional set.** That would follow if $\psi$ were real analytic, since $\psi\to\infty$ at $0$. The shift on a window of length $R$ costs $e^{C|\operatorname{Im}\gamma|^2R^3}$, while coalescence fails with
probability about $e^{-cR}$. This gives smoothness of Gevrey type, not analyticity. I expect analyticity but could not prove it.

## 4. The oracle with mismatched curvature

Let the data have curvature $r=1+\varepsilon$ and the target curvature $1$. Up to terms independent of the partition the cost is
$$V^\varepsilon=\sum\Bigl[\frac{(\Delta W)^2}h+(1-\varepsilon^2)\frac{h^3}{12}+2\varepsilon\,m\,\Delta W\Bigr],\qquad m=\text{midpoint}.\tag{4}$$
Let $K_\varepsilon$ be its ground state, $X^{(r)}=W-u^{(r)}$ with $(u^{(r)})''=-r$ off $K_\varepsilon$, and $f(r)$ the density of $X^{(r)}(0)$ at zero. So $f(1)=\kappa$.

**Proposition 7.** (a) *(symmetry)* $K_\varepsilon(W)=K_{-\varepsilon}(-W)$. So the law of $K_\varepsilon$ is even in $\varepsilon$.
(b) *(split identity)* Splitting a bin at $x$, with $a,b$ the two lengths, $w=a+b$ and $z=W(x)-\text{chord}(x)$, changes $V^\varepsilon$ by
$$\frac w{ab}\Bigl(z-\frac{1+\varepsilon}2ab\Bigr)\Bigl(z+\frac{1-\varepsilon}2ab\Bigr).$$
(c) *(excursions)* For $|\varepsilon|<1$, on every gap of $K_\varepsilon$ the path lies entirely on or above $\text{chord}+\frac{1+\varepsilon}2ab$, or entirely on or below $\text{chord}-\frac{1-\varepsilon}2ab$.

*Proof.* (a) (4) is invariant under $(W,\varepsilon)\to(-W,-\varepsilon)$. (b) The first term of (4) changes by $z^2w/(ab)$ and the second by $-(1-\varepsilon^2)abw/4$. By parts $\sum m\Delta W=\text{boundary}-\int\text{chord}$, and the integral
of the chord interpolation grows by $zw/2$, so the third changes by $-\varepsilon zw$. Factor. (c) Optimality makes (b) nonnegative at every $x$ in the gap. The two regions are disjoint in the open gap and $W$ is continuous. $\square$

**Consequence $f(1+\varepsilon)=f(1-\varepsilon)$, hence $f'(1)=0$ if $f$ is differentiable** (proof relies on one unwritten lemma). By (a), $f(1+\varepsilon)$ is the density at zero of $X^*=W-\text{chord}+\frac{1+\varepsilon}2ab$ for $K_{-\varepsilon}(W)$, and $f(1-\varepsilon)$ that of
$X=W-\text{chord}-\frac{1-\varepsilon}2ab$ for the same set. By (c), $X$ and $X^*$ have the same sign everywhere. The discrete form of Proposition 5 on a time grid, summed over a window, contains $\operatorname{sgn}X=\operatorname{sgn}X^*$ in the noise term,
up to an error $Ra^{1/7}$ from the tube $|X|\le a$. The $u'$ terms differ by $\int\operatorname{sgn}(X)(u'-u^{*\prime})$. This is zero, since the sign is constant on each gap and $u-u^*$ vanishes at its ends. The error bound is Lemma 1 of
`mean-constant.md` with Gaussian in place of Poisson increments. I expect its chaining proof to carry over, but I have not written it. The simulation agrees (section 6).

## 5. Expansion at $B=\infty$ (heuristic)

Let $D(r,\gamma)$ be the count density with data curvature $r$ and target curvature $\gamma$. Scaling gives $D(r,\gamma)=\gamma^{1/3}f(r/\gamma)$. A constant field $\lambda=c$ is $\gamma=1+c$. A shift of $W$ with $W'=\varepsilon s$ is $r\to r+\varepsilon$.

By (1), $\lambda$ has size $B^{-3/2}$ and varies on the scale $B$. Expand $\mathbb E\rho_a(X)$ in $\lambda$ and integrate by parts.

* *Second order:* $\frac12D_{\gamma\gamma}\operatorname{Var}\lambda=D_{\gamma\gamma}/(8\sqrt\pi B^3)$. Extra contractions are $O(B^{-6})$.
* *First order:* $\mathbb E[\lambda(t)dW(s)]\approx\phi_B''(0)(t-s)ds$ with $\phi_B''(0)=-1/(\sqrt{2\pi}B^3)$. The part with $t$ is the response to a constant slope of $W$, which is **zero** by slope invariance. The part with $-s$ gives
  $-\phi_B''(0)D_{r\gamma}=D_{r\gamma}/(\sqrt{2\pi}B^3)$.
* The variation of $\lambda$ inside the coalescence range, $\lambda'(0)t$, is $O(B^{-5/2})$. It is odd in $t$, so its mean first-order effect vanishes by time reversal, and its covariance with a slope of $W$ has no effect.

With $f'(1)=0$: $D_{\gamma\gamma}=-\frac29\kappa+f''(1)$ and $D_{r\gamma}=-f''(1)$ at $(1,1)$. This gives the $A$ stated at the top.

Notes. (i) The naive picture "independent slowly varying curvature" keeps only $D_{\gamma\gamma}$ and has the **wrong sign**: it lowers the count. The increase comes from the correlation of the pilot with the noise ($D_{r\gamma}$).
(ii) To make this a proof one needs localization for the problem with field $\lambda$ (plausible for large $B$, by perturbing Lemma 5) and a $C^{1,\alpha}$ response to a **linear** field $\lambda=dt$. The second is missing: a constant field reduces to Cameron–Martin by scaling, a linear one does not.
(iii) If the cross term in (4) did nothing, scaling would give $f(1+\varepsilon)=(1-\varepsilon^2)^{1/6}\kappa$ and $f''(1)=-\kappa/3$, already enough for $A>0$. The cross term is a random potential that selects knots. I cannot bound its effect on the count.

## 6. Numerical checks

Exact dynamic programming on a lattice with $M$ points per unit, all $B$ (or $r$) on the same noise. Estimators: "cross" is the rate of sign changes of $X$ times $\sqrt{\pi\delta/2}$, $\rho_a$ is an Epanechnikov kernel of half-width $a$, "bins" is
the number of bins times $\sqrt\delta$ (compare ratios only). Brackets are standard errors. $\kappa$ from cross: $0.515(1)$ at $M=200$.

**Excess $\psi(B)/\kappa-1$**, $M=200$, 40 runs of 5243 units:

| $B$ | 1 | 1.5 | 2 | 2.5 | 3 | 4 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| cross | 0.446(3) | 0.273(2) | 0.178(2) | 0.122(2) | 0.086(2) | 0.048(2) | 0.016(1) |
| $\rho_{0.1}$ | 0.370(2) | 0.229(2) | 0.151(2) | 0.104(1) | 0.074(1) | 0.041(1) | 0.014(1) |

**The rate $B^{-3}$**, $M=50$, 150 runs of 20972 units. Values of $B^3(\psi/\kappa-1)$, and $A/\kappa$ computed from separate runs of the mismatched oracle ($r=1\pm0.05$, no pilot involved, first differences kept):

| | $B=5$ | 6 | 8 | 10 | 12 | $A/\kappa$ predicted |
|---|---:|---:|---:|---:|---:|---:|
| cross | 3.49(4) | 3.91(7) | 4.47(13) | 4.89(21) | 5.15(32) | 5.45(14) |
| $\rho_{0.1}$ | 2.52(2) | 2.80(4) | 3.17(8) | 3.40(13) | 3.46(19) | 4.00(8) |
| bins | 2.18(2) | 2.38(3) | 2.66(7) | 2.81(11) | 2.96(16) | 3.45(7) |

The estimators differ from each other on a finite lattice, but each one approaches its own prediction. At $M=200$, $r=1\pm0.1$, the prediction is $5.3(2)$, $4.5(1)$, $3.9(1)$.

**Symmetry of $f$.** $f(0.8)/\kappa$ and $f(1.2)/\kappa$: bins $0.8384(6)$, $0.8375(5)$; cross $0.7516(9)$, $0.7499(11)$. At $0.9$ and $1.1$: cross $0.9254(9)$, $0.9247(9)$.
$f''(1)/\kappa$: cross $-16.7(4)$ ($M=50$, step $0.05$), $-16.3(5)$ ($M=200$, step $0.1$); bins $-10.5(2)$, $-11.8(3)$. (For $\rho_a$ with $a$ fixed the symmetry fails, as it should, because $p$ has a kink at zero.)

**Theorem 4 and (3)**, $M=100$, 220 runs of 5243 units, density estimated with $\rho_{0.2}$:

| | $\mathbb E[\rho\Delta_R]$, $R=10$ | $\mathbb E[(\Delta u)\Delta_R]$, $R=10$ | $\chi$, $R=10$ | $(\psi+2B\psi')/3$ |
|---|---:|---:|---:|---:|
| $B=\infty$ | $-0.019(12)$ | $0.993(5)$ | | |
| $B=1$ | $-0.025(16)$ | $0.996(5)$ | 0.143(12) | 0.150(1) |
| $B=1.5$ | $-0.023(15)$ | $0.997(5)$ | 0.151(12) | 0.141(1) |
| $B=3$ | $-0.020(13)$ | $1.005(5)$ | 0.193(12) | 0.178(1) |

The rows share the noise, so the small negative values in the first column are one fluctuation. Theory: $0$, $1$, and equality of the last two columns. The split identity 7(b) holds to $10^{-13}$ on 10000 random bins.

## 7. Status

| Statement | Status |
|---|---|
| $\psi>\kappa$ for $B\le B_0$, not explicit | Proved from the quoted asymptotics |
| Propositions 1, 2, 3, 5, 7; Theorem 4 | Proved here from the quoted lemmas, not refereed |
| $f(1+\varepsilon)=f(1-\varepsilon)$ | Proved up to the Gaussian version of Lemma 1; numerics agree |
| Theorem 6, formula (3) for $\psi'$ | Conditional on H$_B$ and an exchange of limits; numerics agree |
| $\psi(B)-\kappa\sim AB^{-3}$ | Heuristic; numerics agree |
| $A>0$ | Numerical only; equivalent to $f''(1)<-0.048\kappa$ |
| Question 1 for all $B$; exceptional set countable; explicit $B_0$ | **Open** |
| Question 2 (monotone) | **Open**; equivalent to $\chi<\psi/3$ under H$_B$; numerically true on $[0.9,12]$ |

The most promising next step is $B\ge B_1$: write the expansion rigorously, then prove $f''(1)<-0.048\kappa$, against a numerical value more than 200 times larger. Code and output: [oracle/sim/limitlaw/strict](../sim/limitlaw/strict/README.md).
