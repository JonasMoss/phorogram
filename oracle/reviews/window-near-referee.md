# Referee report: section 10 of clt-lean.md and variance-limit-lean.md

Scope: sections 10.1 to 10.5 of [clt-lean.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/clt-lean.md) and all of [variance-limit-lean.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/variance-limit-lean.md) (called the plan). I read the definitions and statements of the Lean theorems that are used. I built nothing. Files `Limit*.lean` were being written while I read. I looked at their statements only.

**Outcome.** I found no gap that stops the proof. Step 3 of 10.3 is correct, and the statement of `winFit_chain` is true. Section 2 has a full proof with all constants. A shorter statement is enough for the plan (section 3). It needs no chain $\pi$. The six changes of the plan are correct. Three small points in the text need a correction (section 5).

## 1. Verdicts

| Item | Verdict |
|---|---|
| 10.2, plan point 1 (`rigid_window`) | Proved in Lean. The mean bound is linear, as the plan says |
| 10.3, step 1 (`winFit_count`) | Correct |
| 10.3, step 2 (`winFit_tube`) | Correct. No theorem in Lean gives it directly |
| **10.3, step 3 (`winFit_chain`)** | **Correct.** Full proof in section 2 |
| 10.3, step 4 (`window_near`) | Correct |
| Order of the constants in 10.3 | Correct. No circle. $a,\eta,k$ do not depend on $f$ |
| 10.4, limit of the variance | Correct. The constant of the fourth moment depends on $f$ (5.1) |
| 10.4, covariance | Correct. Needs a truncation of the sum (5.2) |
| 10.5 | Correct, also in the version of the plan |
| Plan point 2, probability in place of the mean | Correct |
| Plan point 3, one factor and the sign of $f'$ | Correct |
| Plan point 4, no mean $a_L$ | Correct |
| Plan point 5, $f_0$ and subsequences | Correct |
| Plan point 6, one contact at a time | Correct |

## 2. Step 3 in full

### 2.1 Notation

Fix $n$. Write $u,v$ for $u_n,v_n$. Let $\ell=\ell(u)$, $N_0=nf(u)\ell$, $D=\frac{v-u}k$, $p_i=u+iD$, $\delta=\frac Lk$, $L'=\frac{v-u}\ell$, $\delta'=\frac D\ell=\frac{L'}k$. So $L'\to L$. Let $s_0$ be the sign of $f'$ and
$$
\tilde W(y)=\frac{s_0\,n\,\mathrm{massErr}(u,y)}{\sqrt{N_0}},\qquad \omega=\max_{i<k}\ \sup_{y\in[p_i,p_{i+1}]}|\tilde W(y)-\tilde W(p_i)| .
$$
$K_B=n\int_u^v(\hat f_B-f)^2/f(u)$ is the cost of $B$ in local units. $V_0$ is `best (cst δ W) 0 k`, and $W_i$ is `path δ (winNoise ...) i`. Two identities are used: $n\ell^3f'(u)^2=f(u)$, and
$$
W_i=c_n\tilde W(p_i),\qquad c_n^2=\frac{N_0L}{n\int_u^vf}\to1 .
$$
The factor $c_n$ is the same for all $i$. This is the use of point 3 of the plan.

### 2.2 The mesh cost has a multiplicative error

**Claim.** There are numbers $\kappa_n\to0$, not random, with
$$
(1-\kappa_n)\,\mathrm{stepOf}(\mathrm{cst})(i,j)\le\frac{\mathrm{cellCost}(i,j)}{f(u)}\le(1+\kappa_n)\,\mathrm{stepOf}(\mathrm{cst})(i,j)\qquad(i<j\le k). \tag{2.1}
$$

*Noise.* The two noise terms have the ratio $\frac{f(u)(v-u)}{\int_u^vf}$ exactly.
*Bias.* Let $\eta_n=\sup_{[u,v]}|f'/f'(u)-1|\to0$. On $[l,r]\subset[u,v]$ the function $f$ differs from a line of slope $f'(u)$ by at most $\eta_n|f'(u)|(r-l)$. So `bias_near` gives a bias of $\frac{f'(u)^2(r-l)^3}{12}\bigl(1+O(\eta_n)\bigr)$. In local units this is $\frac{((j-i)\delta')^3}{12}(1+O(\eta_n))$, and $\delta'/\delta=L'/L\to1$. $\square$

The note has an additive error $C_L\eta_n$ here. The form (2.1) is better, since no bound of the path is needed.

*Cost of $B$.* Take the best mesh chain as $Q$ in `WinFit.near`. Then
$$
K_B\le(1+\kappa_n)V_0+\frac{n^{-3}}{f(u)},\qquad V_0\le\frac{W_k^2}L+\frac{L^3}{12}. \tag{2.2}
$$

### 2.3 The steps

Let $\lambda$ be a length in local units with $4\delta'\le\lambda\le L'$. Let $s<v$ be a knot of $B$ with $v-s\ge\lambda\ell$. Let $t$ be the first knot $\ge s+\lambda\ell$. If $v-t<\lambda\ell$, put $t=v$.

* Then $t=v$ or $v-t\ge\lambda\ell$. So one can go on from $t$, and the first step starts at $s=u$.
* All knots of $B$ in $(s,t)$ lie in $(s,s+\lambda\ell]$ or in $(t-\lambda\ell,t)$. The second set is empty unless $t=v$.

So every step satisfies one hypothesis, with $\rho=\lambda\ell$:
$$
\text{no knot of }B\text{ in }(s+\rho,\,t-\rho),\qquad t-s\ge\rho. \tag{2.3}
$$
Nothing is joined afterwards. Round $s$ and $t$ down to $p_i$ and $p_j$. For $t=v$ this is $j=k$ with no rounding error. We have $i<j$, since $D<\rho$. The induction is on the number of knots after $s$, as in `from_knot`.

### 2.4 Cost of one step

Let $h=\frac{t-s}\ell\ge\lambda$, and let $0<\theta\le\frac14$ with $\delta'\le\theta\lambda$.

*Lower bound for $B$.* Let $p=\min(s+\rho,p_j)$ and $q=\max(p,t-\rho)$. Then $q\le p_j$, since $t-p_j<D<\rho$. By (2.3) $\hat f_B$ is constant on $[p,q)$. `split_square` allows such a middle piece:
$$
\frac{\mathrm{massErr}(s,t)^2}{t-s}+\mathrm{bias}(p,q)\le\int_s^t(\hat f_B-f)^2 .
$$

*Bias.* `bias_trim` cuts at most $\rho+D$ from the left end. Its mirror image cuts at most $\rho$ from the right end. So
$$
\mathrm{bias}(p_i,p_j)\le\mathrm{bias}(p,q)+(2\rho+D)(p_j-p_i)\int_{p_i}^{p_j}f'^2 .
$$
With $H=(j-i)\delta'$ the last term is, in local units, at most $(2\lambda+\delta')H^2(1+\eta_n)^2\le3\lambda H^2$ for large $n$. The numbers $H$ of all steps have the sum $L'$. So $\sum H^2\le L'^2$.

*Noise.* The rounding changes the increment of $\tilde W$ by $a-b$ with $|a|,|b|\le\omega$, and the length by at most $\delta'\le\theta h$. `charge_round` gives
$$
\text{noise}(p_i,p_j)\le(1+3\theta)\,\text{noise}(s,t)+\frac{8\omega^2}{\theta h},\qquad\frac1h\le\frac h{\lambda^2}.
$$

*Sum.* Let $K_\pi$ be the cost of the mesh chain $\pi$ in local units. Then
$$
K_\pi\le(1+3\theta)K_B+3\lambda L'^2+\frac{8L'\omega^2}{\theta\lambda^2}. \tag{2.4}
$$

### 2.5 Tube mass of one step

Let $K_B\le E$ and $K_\pi\le E$. For $y\in[p_i,p_j]$ let $U_B(y)$ and $U_\pi(y)$ be the fitted counts from $u$ to $y$ of $B$ and of $\pi$, minus $n\int_u^yf$, times $s_0/\sqrt{N_0}$. So the scaled gaps are $\tilde W-U_B$ and $\tilde W-U_\pi$. $U_\pi$ starts from the value $\tilde W(p_i)$ at $p_i$. We have:

* $U_B=\tilde W$ at $s$ and $t$, and $U_\pi=\tilde W$ at $p_i$ and $p_j$.
* $|U_B(y)-U_B(z)|\le\sqrt{E|y-z|/\ell}$, and the same holds for $U_\pi$. This is the inequality of Cauchy and Schwarz.

*Near $s$,* for $p_i\le y\le s+\rho$: $|U_B(y)-U_\pi(y)|\le\omega+2\sqrt{E(\lambda+\delta')}$. Go from $y$ to $s$ along $U_B$, from $s$ to $p_i$ along $\tilde W$, and from $p_i$ to $y$ along $U_\pi$.
*Near $t$,* for $t-\rho\le y\le p_j$: the same bound, by the way over $t$ and $p_j$.
*Between.* On $[s+\rho,\,t-\rho]$ both histograms are constant. So $U_B-U_\pi$ is affine there, and the bound at the two ends holds in between. If $s+\rho\ge t-\rho$, every $y$ is near $s$ or near $t$.

Let $x$ lie in the cell $[p_l,p_{l+1}]$ of the step, and let $T_l$ be the scaled gap of $\pi$ at $p_l$. The change from $x$ to $p_l$ costs $\omega$ for $\tilde W$ and $\sqrt{E\delta'}$ for $U_\pi$. So
$$
\Bigl|\frac{s_0\,\mathrm{gap}_B(x)}{\sqrt{N_0}}-T_l\Bigr|\le\sigma:=2\omega+3\sqrt{E(\lambda+\delta')} . \tag{2.5}
$$
This is `point_close` with the constants that it has now, but with the hypothesis (2.3) on both sides. Only the affine part of its proof changes.

*The model.* $T_l=\tilde W(p_l)-\mathrm{itp}(\tilde W)-P_l$, and $P_l=(1+O(\eta_n))\frac{\delta'^2(l-i)(j-l)}2$ for both signs of $f'$, because of $s_0$. Let $M_l$ be the argument of `tri` in `tub`. As $|\tilde W(p_l)|\le k\omega$,
$$
|T_l-M_l|\le2k\omega|1-c_n|+\kappa_n'L^2\to0\qquad(n\to\infty,\ k\text{ fixed},\ \omega\le1).
$$
The crude bound $k\omega$ is enough, because $n\to\infty$ comes after the choice of $k$.

*Sum.* `tri a` is even, at most $\frac1a$, and Lipschitz with constant $a^{-2}$. The cells have length $\delta'$ and not $\delta$, which costs $\frac{|L'-L|}a$. So
$$
\Bigl|\frac1\ell\int_u^v\mathrm{tri}_a\Bigl(\frac{\mathrm{gap}_B}{\sqrt{N_0}}\Bigr)-\Phi(\pi)\Bigr|\le\frac{L'\sigma}{a^2}+r_n,\qquad r_n\to0\ \text{ for fixed }k,\lambda,\theta. \tag{2.6}
$$

### 2.6 The event

*Path at the end.* For fixed $n$ we have $\mathbb EW_k^2\le L$. So $\Pr(W_k^2>4L/\vartheta)\le\frac\vartheta4$.

*Modulus.* Second moments are **not** enough here. The union over $k$ cells would give $k\cdot\delta=L$. `fixed_sample_max4` has fourth moments and a constant $M$ that does not depend on the density:
$$
\mathbb E\sup_{y\in\text{cell}}|\tilde W(y)-\tilde W(p_i)|^4\le M\Bigl(\frac{nF(\text{cell})}{N_0}\Bigr)^2\to M\Bigl(\frac Lk\Bigr)^2,\qquad\Pr(\omega>\bar\omega)\le\frac{ML^2}{k\bar\omega^4}(1+o(1)).
$$
It needs $nF(\text{cell})\ge1$ and $F(\text{cell})\le\frac12$. Both hold for large $n$.

*Regular samples.* $0<X_i<1$ and no ties. This has probability one.

The event does not depend on $B$. So the result holds for all $B$ at once.

### 2.7 The order of the choices

Let $z,\vartheta\le1$. Given $L,a,z,\vartheta$, choose in this order:

1. $\Lambda_0=\frac4\vartheta+\frac{L^3}{12}$ and $E=4\Lambda_0+3$.
2. $\theta=\min\bigl(\frac14,\frac z{24\Lambda_0}\bigr)$.
3. $\lambda=\min\bigl(\frac L2,\ \frac z{48L^2},\ \frac{\vartheta^2a^4}{720\,L^2E}\bigr)$.
4. $\bar\omega=\min\bigl(1,\ \sqrt{\frac{z\theta\lambda^2}{128L}},\ \frac{\vartheta a^2}{16L}\bigr)$.
5. $k$ with $\frac Lk\le\frac{\theta\lambda}2$ and $\frac{ML^2}{k\bar\omega^4}<\frac\vartheta4$. All larger $k$ work too.
6. $f$, the sequence of windows, and then $n$ large. In particular $L'\le2L$, $L'^2\le2L^2$, $\delta'\le\theta\lambda$.

*Check.* On the event $V_0\le\Lambda_0$, so $K_B\le2\Lambda_0+1$ and $K_\pi\le\frac74(2\Lambda_0+1)+\frac z4\le E$ for large $n$. By (2.1), (2.2) and (2.4)
$$
\mathrm{tot}(\mathrm{cst})(\pi)-V_0\le3\theta\Lambda_0+6\lambda L^2+\frac{16L\bar\omega^2}{\theta\lambda^2}+o(1)\le\frac z8+\frac z8+\frac z8+o(1)<z .
$$
By (2.5) and (2.6), with $\lambda+\delta'\le\frac54\lambda$, the error of the tube mass is at most
$$
\frac{2L}{a^2}\Bigl(2\bar\omega+3\sqrt{\tfrac54E\lambda}\Bigr)+o(1)\le\frac\vartheta4+\frac\vartheta4+o(1)<\vartheta .
$$
The event fails with probability at most $\frac\vartheta4+\frac\vartheta4+o(1)<\vartheta$. The numbers $\Lambda_0,E,\theta,\lambda,\bar\omega,k$ do not depend on $f$. This is `winFit_chain`. $\blacksquare$

*Numerical check.* I tested (2.4) and (2.5) on one core for about 40 seconds: 88 000 cases with random paths of three sizes, $L\in\{0.7,2,5\}$, $k\in\{24,60,200\}$, and random partitions with clusters of knots, also at both ends. There was no violation. The left side of (2.5) was at most $0.44$ times the right side. The test uses the exact parabola, so it does not test (2.1). It supports the proof and does not replace it.

## 3. A shorter statement that is enough

`window_near` uses the chain $\pi$ only through (10.1). So the chain need not appear. Let $\Phi_B=\frac1\ell\int_u^v\mathrm{tri}_a(\mathrm{gap}_B/\sqrt{N_0})$. Prove for $\eta'=\eta$ and for $\eta'=-\eta$, on one event and for all $B$ as in `winFit_chain`:
$$
\mathrm{best}\,(\mathrm{til}\ a\ \delta\ \eta'\ W)\ 0\ k\ \le\ \mathrm{best}\,(\mathrm{cst}\ \delta\ W)\ 0\ k+\eta'\,\Phi_B+z. \tag{3.1}
$$
Division by $\eta$ gives at once
$$
A^+_\eta-\frac z\eta\le\Phi_B\le A^-_\eta+\frac z\eta .
$$

*Proof.* Use the steps of 2.3 and the induction of `from_knot`, with `opt_le` for the step cost `stepOf (til a δ η' W)`. A step costs at most its share of (2.4) plus $\eta'$ times its share of $\Phi_B$ plus $\eta$ times its share of (2.6). In 2.7 replace $\vartheta$ by $\min(\vartheta,z/\eta)$ in lines 3 and 4. Then the tube error costs at most $\frac z2+o(1)$, and the sum is at most $\frac{3z}8+\frac z2+o(1)<z$. $\square$

This avoids finite sets of knots, `lo`, `hi`, and the additivity of `tot`. It follows the pattern of `from_tilt`. It is simpler than that, since both ends of the window are knots: no constant $R$, no `left_end`, no `right_end`, no bound for long bins. My guess is 450 lines in place of 700.

*Practical points.*

* `Setting` asks for $5\le T$ and for `base`. They do not fit here. Take `interior` out, with a short list of hypotheses.
* `interior` and `step_tube` need (2.3) in place of a one-sided condition. `interior` also needs $j\le k$ in place of $j<k$.
* `Dens f g` speaks about all of $\mathbb R$, `Smooth f g` about $[0,1]$. `Smooth.dens` for `ext f` closes this.
* `step_tube` divides the gap by $n^{1/3}$, and here it is $\sqrt{N_0}=n^{1/3}(f^2/|f'|)^{1/3}$. Its integral has the weight $n^{1/3}f(x)$, and here it is $\frac1\ell$. Change $a$ and $E$ by these factors once, before the induction. If this is done inside the steps, $k$ may depend on $f$, and the statement needs that it does not.

## 4. The other steps of 10.3

**Step 1.** Correct. I checked these points.

* *Slope condition.* `contact_gain` is used with slope $f'(u)$ on a bin in the window. Its condition holds for large $n$, because $f'$ is uniformly continuous.
* *Gain.* The gain in the loss is $c_1n^{-3}$, so in the cost it is $c_1n^{-2}$. The excess $n^{-3}$ of the plan is smaller for large $n$.
* *Contacts and weak up-crossings.* Let $x$ be a contact in a bin of height $h$, and suppose that there is no gain. If $f'>0$, the next observation lies at a distance below $\frac\beta{nh}$. The gap there is in $[-\beta,0]$. If $f'<0$, the previous observation lies at a distance of at most $\frac\beta{nh}$, and the gap plus one is at most $\beta$. So both are weak up-crossings of `weakUps`.
* *Injective.* Both sides of a contact in its bin hold at least one observation, and $\beta<1$. So the observation lies in the same bin. The gap falls between two observations of a bin, so there is at most one contact between them.
* *High bins.* Take $M=4\sup f$ in `contact_gain`. A bin above $M$ with $N$ observations costs at least $\frac94N\sup f$ and has fewer than $N$ contacts. In all there are at most $\frac49\cdot\text{cost}/f(u)$ contacts in high bins. The factor 2 in `winFit_count` has room.

**Step 2.** Correct. With cells of $w^8$ units the window has $Lw^{-8}$ cells, each with a factor $\sqrt{N_0}\,w^4$.

* Good cells with energy at most 1 give $Lw^{-8}\cdot w^4\cdot w^5=Lw$ times $\sqrt{N_0}$.
* Cells with energy above 1 give $CAw^4\sum E_c\le C\Lambda w$ with $A=w^{-3}$. The terms $V/A^2$ of all cells give $CLw^{-4}w^6=CLw^2$.
* Cells with a bad event of probability $w^8$ give, by Hölder's inequality with the fourth moment of $Q$, $CLw^{-4}\cdot w^6=CLw^2$.

`sum_cells` and `sample_tube` cannot be quoted. Their remainder is of order $n^{2/3}$, and here the order is $\sqrt{N_0}\asymp n^{1/3}$. Also $a_0$ in `sample_tube` depends on a lower bound of $f$. Cells of equal $F$ mass with $N_0w^8$ expected observations remove this, as the note says. The energy of a cell does not change under the scaling. So the total is at most $\Lambda(1+o(1))$.

**Step 4 and the order.** Correct:
$$
L,\vartheta\ \to\ \Lambda\ \to\ a,\beta\ \to\ \eta,\delta_0\ \to\ z=\eta\vartheta'\ \to\ \theta,\lambda,\bar\omega\ \to\ k\ \to\ f\ \to\ n .
$$
`rigid_window` gives $\mathbb E[A^-_\eta-A^+_\eta]\le\vartheta'^2$ for the model. $A^-_\eta-A^+_\eta$ is continuous, lies in $[0,\frac La]$, and depends on $g_1,\dots,g_k$ only. So `winNoise_tendsto` carries the bound to the sample, and Markov's inequality gives the probability.

## 5. Sections 10.4, 10.5 and the changes of the plan

### 5.1 Convergence of the variance

*Point 2.* If $\Pr(|X-A|>\vartheta)\le\vartheta$ and $X,A\ge0$, then $|\min(X,M)-\min(A,M)|\le\min(|X-A|,M)$, so its mean is at most $\vartheta(1+M)$. This gives
$$
\mathbb E|X-A_M|^2\le\frac{2\,\mathbb EX^4}{M^2}+2M(1+M)\vartheta .
$$
With $M=\vartheta^{-1/4}$ the right side is $O(\sqrt\vartheta)$. The choice $M=\vartheta^{-1/3}$ of 10.4 gives $O(\vartheta^{1/3})$. Both tend to zero.

*Correction.* The note writes $\mathbb EX_n^4\le C_L$. The constant of `envelope` depends on $f$. This does no harm. For two densities take the larger constant, then $M$, then $\vartheta$, and only then $a,\eta,k$ from `window_near`. But the order must be this one in Lean, and $V(L)$ must be defined with one fixed density, for example $f_0$.

*From fixed $n$ to the Poisson model.* Use `window_tv` for $m$ and $m^2$. The fourth moment bounds $\|m^2\|_{L^2}$, and the probability of the window tends to zero. Correct.

### 5.2 Covariance

*Correction.* $\sum\hat g_i$ is not bounded, so `winNoise_tendsto` does not apply to $A_M\sum\hat g_i$.
*Repair.* Let $\psi_R(x)=\max(-R,\min(x,R))$. The rest costs at most $M\,\mathbb E|\sum\hat g_i|\mathbf 1\{|\sum\hat g_i|>R\}\le\frac{Mk}R$, since $\mathbb E(\sum\hat g_i)^2\le k$. For the model state `tiltUp_sum` for any bounded odd $\psi$:
$$
\int\min(A,M)\,\psi\Bigl(\sum_{i<k}g_i\Bigr)=0 .
$$
The reflection $g\mapsto g-\frac2k(\sum g_i)\mathbf 1$ gives it at once, and no integrability of $\sum g_i$ is needed. I checked numerically that $A$ does not change under the reflection and under $g\mapsto g+c\mathbf 1$.

The error of $X$ against $A_M$ costs at most $\|X-A_M\|_2\,\sqrt{2L}$, by the inequality of Cauchy and Schwarz. Correct.

### 5.3 One factor and the sign of $f'$ (point 3)

Correct. The variance of the count of cell $i$ is $np_i(1-p_i)$ with $p_i=\frac{F(I_n)}k(1+o(1))$. So the common factor changes nothing in the limit. In 2.1 it is more than a simplification: it makes $W$ a multiple of the sample path. With one factor for each cell, (2.1) would need a bound for the path.

The sign $s_0$ turns the parabola of a decreasing density into that of an increasing one. The noise term is a square, `tri` is even, and `cst` has no sign. So one function $A$ serves both cases.

### 5.4 The density $f_0$ (point 5)

* $\int_0^1f_0=1$ and $f_0'=\log2\cdot f_0^2$. So $f_0\ell=(n\log^22)^{-1/3}$ does not depend on $x$, and $N_0$ does not either.
* A window of probability $\frac1{2k_n}$ has $\frac1{2k_nf_0\ell}(1+o(1))\to L'=(\log2)^{2/3}L$ units, uniformly.
* $\frac1n\sum_a\operatorname{Var}\to\frac{V(L')}{L'}$, since $\frac{2k_nN_0}n\to\frac1{L'}$. The covariance term tends to zero.
* `exists_grid_approx` holds for **all** $L\ge L_0(\varepsilon)$ and gives $\limsup_n|\sigma_n-\sqrt{V(L')/L'}|\le\varepsilon$. $\sigma_n$ does not depend on $L$. So $\sqrt{V(L)/L}$ is Cauchy for real $L\to\infty$.
* $v>0$ by the lower bound in `count_normal` for $f_0$.

There is no circle: $V(L)$ comes from `window_var`, which does not use $v$.

### 5.5 General $f$ by subsequences (point 5)

Correct. Let $L_a$ be the length of window $a$ in its local units. For large $n$ all $L_a$ lie in a fixed interval $[A,B]$ with $A\ge L_1$. This uses both bounds for $k_n$. Suppose that for infinitely many $n$ some window has $\bigl|\frac{\operatorname{Var}}{N_0L_a}-v\bigr|>\frac32\vartheta$. On a subsequence $L_a\to L^*\in[A,B]$. The windows of the subsequence are part of a `WinSeq` with limit $L^*$. For the other $n$ take any window of length $L^*\ell$. `window_var` gives the limit $\frac{V(L^*)}{L^*}$, which is within $\vartheta$ of $v$. This is a contradiction. No continuity of $V$ is used.

Then $\sum_aN_0(z_a)L_a=n\sum_af(z_a)(z_{a+1}-z_a)=n(1+o(1))$ gives $|V-v|\le2\vartheta$ for large $n$. The covariance goes the same way.

*Order in `count_clt`.* First $\vartheta$, then $L_1$, then $L\ge\max(L_0(\varepsilon),\,L_1\cdot2\sup(f\ell n^{1/3}))$. The second bound is the hypothesis `hk` of `grid_var`.

## 6. Statements in section 3 of the plan

I found no false statement.

| Statement | Remark |
|---|---|
| `WinSeq` | Fine for $n=0$, where `unitLen` is 0 |
| `winNoise_tendsto` | True. The sign may depend on $n$, the normal law is symmetric |
| `winFit_tube` | True. $B$ needs no knots at $u,v$ |
| `winFit_chain` | True. (3.1) is shorter and enough |
| `window_near` | True. `win` may stand before or after "for large $n$" |
| `tiltUp_const` | True for all $k$, also $k=0$, and for $\eta=0$ |
| `tiltUp_sum` | True, also for $M<0$. Use the form with a bounded odd function (5.2) |
| `window_var` | True. $V$ comes before $f$, which is what `count_clt` needs |
| `grid_var`, `grid_cov` | True |
| `count_clt` | Says the theorem. The hypothesis $f\in C^1(\mathbb R)$ is no loss for $C^1[0,1]$ |

## 7. Not checked

* No Lean build. The statements in the plan are said to elaborate. I did not test this.
* The proofs in `LimitRigid.lean` and in the other `Limit*.lean` files.
* The proofs of the older theorems `unit_tube`, `unit_robust`, `cell_bounds`, `contact_gain`, `envelope`, `fixed_sample_max4`. I used their statements.
* Line counts of mine are guesses.
