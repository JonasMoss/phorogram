# Referee E: planned section 10 (other kernels, boundary corrections, intervals)

## Verdict

**No fatal error.** Theorem 14 is correct. Theorem 13 is correct for symmetric compactly supported $k$ with Lipschitz $k'$. Three steps are wrong or incomplete as written and need a repair (G1 to G3). I checked each repair. The rest is minor (m1 to m9).
For the **Gaussian** kernel with a correction other than reflection, (B1) and (B2) alone are not enough for the argument given (G2).

| | Issue | Class |
|---|---|---|
| G1 | "Slope above one" (Theorem 14): the set need not contain the actual $\chi$ | gap, one-word repair |
| G2 | Strip term in Lemma 6: it is $Cb^{-1/2}$, not $C$. Harmless for compact $k$, not covered for the Gaussian | gap, repaired |
| G3 | $\sup b\lvert\nu'\rvert$ has no moment bound when $k'$ is only Lipschitz | gap, repaired |
| m1 | PT (1) does not see $\int g$ between knots | minor |
| m2 | Strips in Lemma 11: wrong power, same conclusion | minor |
| m3 | $K=0$ and the uniform density at all $b$ also go through | minor, stronger statement |
| m4 | "Theorems 1 and 2 hold" for which $I$? | minor |
| m5 | Constants $\frac12$ become $\frac12\sigma_k^2$ | minor |
| m6 | "Local linear", "boundary kernels", "renormalization" need a definition | minor |
| m7 | "Reproduce constants" is not the full reason, plain estimate if $f=0$ at the ends | minor |
| m8 | Positivity: OR Proposition 7 also needs the kernel changed | minor |
| m9 | Remark 2: right, and the case looks closable | remark |

## 1. Theorem 14, step by step

**Lemma 4 for $k$.** Holds. Let $\sigma_k^2=\int x^2k\le1$.

* $\psi-k*\psi=-\frac12\sigma_k^2$ exactly on $[-L+1,L-1]$, and $|\psi-k*\psi|\le\frac12\sigma_k^2$ everywhere.
* $\theta''=\Lambda+(k*D)''$ there, with $|(k*D)''|\le\operatorname{Lip}(k')\int_{t-1}^{t+1}|D|\le C\gamma'+CM_0\Lambda\eta^3$. This gives item 1.
* $\tilde z-z=-\{k*D(\eta r)-k*D(0)\}/(\Lambda\eta^2)$ is at most $CM_0\eta+C\gamma'/(\Lambda\eta^2)$ for $|\eta r|\le L/2$. On $[0,1]$ its Lipschitz constant in $r$ is at most $CM_0\eta^2+C\gamma'/(\Lambda\eta)$. This gives item 2, with $\gamma'$ chosen last.
* Item 3 is simpler than for the Gaussian, as $k*D$ is an average over distance one. The end point derivative in MC step 4 needs only $\theta'\in C^1$, which holds.

**(10.1).** Follows from the buffer argument. Let a gap $(l,r')$ of a ground state cover $[a,a+4L_0\eta]\subset[-\frac L4,0]$. Cut at $a+jL_0\eta$, $j=1,2,3$. The bias gain is at least $(1-\gamma_1)^2L_0^3/2$ in units of $\Lambda^2\eta^3$. The two middle bins cost at most $8\gamma_0^2/L_0$. An end part whose far end lies in $|t|\le\frac L2$ costs at most $16$, also if this end is on the spike. If the far end is beyond $\frac L2$, the part has length at least $\frac L4$ and costs $C_B\log^2L/L$. So the contradiction is the same. $4L_0\eta\le\frac1{10}$ is allowed because $\eta$ is chosen after $L_0$.

**G1. The open set (gap, trivial repair).** The draft uses the set of $\chi$ for which the cone at the minimum has slope *above one*. On $\mathcal A$ the cone is $z(r)\ge z(r^*)+\frac4{y_0}|r-r^*|$ with $z=D(\eta r)/(\Lambda\eta^2)$. In original units the slope is $4\Lambda\eta/y_0=4\cdot10^5\,\Lambda\eta$. The constants of Lemma 4 force $\gamma_0\ll10^{-10}$ and $\eta\ll\gamma_0/M_0$. So the slope is **far below one**, and the actual $\chi$ need not be in the set.
*Repair:* use the set of $\chi$ for which the cone at the minimum has **some positive slope**. If the slope is $c>0$ at $\chi$, then for $|\chi'-\chi|<c$ the same point is the strict minimum, with slope at least $c-|\chi'-\chi|$, because $|E(t)-E(t')|\le|t-t'|$. So the set is open, the minimum point is locally constant on it, and it contains the actual $\chi$ on $\mathcal A_i\cap\mathcal A_j$. **Works.** The next sentences stay as they are.

**Concavity.** On a component $p,q$ are fixed, and $V_\chi(P)$ is a quadratic polynomial with leading coefficient $\|\Pi_P\mathbf 1_e-k*\mathbf 1_e\|_{L^2(p,q)}^2\le(2\sqrt{|e|})^2$, by contraction and Young. So $\Gamma-4|e|\chi^2$ is a finite infimum of concave functions, hence concave. The exceptional set is countable for each $W^\perp$, and $\chi$ is independent of $W^\perp$ with a continuous law. Rational inner points make $\Gamma$ jointly measurable. There are countably many $(e,i,j)$. ✓

**$V_\chi(K_a)\ge\Gamma(\chi)$ near the actual $\chi_0$.** The path at $\chi$ agrees on $K_a$ with $u_a+(\chi-\chi_0)E\in H^1_{loc}$. So "Facts" applies, and $\Pi_{K_j}\to\Pi_{K_a}$ strongly. Equality at $\chi_0$. ✓

**Derivative and (10.2).** $\frac{d}{d\chi}V_\chi(K_a)=2\int_p^q(s_{K_a}-\theta')(\Pi_{K_a}\mathbf 1_e-k*\mathbf 1_e)$. As $\Pi$ is self-adjoint and $\Pi s=s$, the first part is $\int_e(s_{K_a}-r_a)\mathbf 1_{[p,q]}$. In the second, $\int_p^q\theta'\,k*\mathbf 1_e$ does not depend on $a$, and $\int(s_{K_1}-s_{K_2})\mathbf 1_{[p,q]}\,k*\mathbf 1_e=\int_ek*d$ by symmetry of $k$. The difference is $\int_e\{d-(r_1-r_2)-k*d\}=0$ for all rational $e$, also those that overlap $i+S$, $j+S$ or lie outside $[p,q]$. So (10.2) holds on $\mathbb R$, with the right signs. ✓ (Checked numerically, see section 5.)

**Titchmarsh.** $d\in L^2$ has compact support and $k$ is integrable. $\sup\operatorname{supp}(k*d)=\sup\operatorname{supp}k+\sup\operatorname{supp}d$ holds for signed functions, and only this end is needed. $h=0$ on $(q,\infty)$ is (10.2) for $e$ to the right of $q$. So $z+1\le q$. As $z\ge p$, $I=(z,q)\subset[p,q]$. ✓

**$h$ constant on $I$.** The knot sets may be uncountable. This does no harm. $I\setminus(K_1\cup K_2)$ is open and of full measure. On each of its components $r_1$ and $r_2$ are constant, so $h$, which is continuous, is constant there and $h'=0$. $h$ is absolutely continuous ($k$ is Lipschitz, $d\in L^1$), so a Cantor type function is excluded. ✓ Absolute continuity is essential here, and the draft states it.

**$c=0$.** On $I$ $u_1'=u_2'$ a.e. and $u_1(q)=W(q)=u_2(q)$, so $u_1=u_2$. $I\supset(q-1,q)$ and $q\in j+(0,\eta)$, so $I$ contains two disjoint intervals as in (10.1), shifted by $j$ (this needs $L\ge4$). At $t_1,t_2\in K_1$ $W=u_1=u_2$. So $s_{K_2'}=s_{K_2}$ and $V_{\chi_0}(K_2')=\Gamma(\chi_0)$, and $V_\chi(K_2')\ge\Gamma(\chi)$ by "Facts". Only these two properties enter the derivative step, on $[p,q]$.
The null set was fixed before any $K$ was chosen: the exceptional event is that $\Gamma$ is not differentiable at the actual $\chi$, for some $(e,i,j)$. So (10.2) holds for $(K_1,K_2')$ on the same event, with the same $d$ and $h$. $\int_{t_1}^{t_2}r_1=\int_{t_1}^{t_2}\theta'$, as $K_1$ is null and contains $t_1,t_2$, and likewise for $r_2'$. So $c(t_2-t_1)=0$. ✓
(Full ground state property of $K_2'$ also holds: extend a partition of $[p',q']$ by $K_2'$ to points of $K_2$ and subtract.)

**End.** $h=0$ on $(z,\infty)$ contradicts $z+1>z$. ✓ **Theorem 14 is proved, with G1 repaired.**

## 2. Theorem 13, boundary

**Do the four corrections satisfy (B2)?** Yes, almost surely, for every $f\in H^1(I)$, all $I$, with $f$ zero or not at an end. Let $g(y)=\frac1n\sum K_y(X_i)$ with $\int_IK_y=1$, $|K_y|\le C/b$, $K_y$ supported within $Cb$ of $y$, and $K_y=k_b(y-\cdot)$ inside.

* *Bias in a strip.* $|\mathbb Eg(y)-f(y)|\le\int|K_y(z)||f(z)-f(y)|dz\le C\sqrt b\,\|f'\|_{L^2(\text{strip})}$. Squared and integrated over length $Cb$: $Cb^2\|f'\|^2$.
* *Bias inside.* $\|k_b*f-f\|_2\le Cb\|f'\|_2$, also on an unbounded $I$. Together $Cb^2\|f'\|^2=C(nb^3)\|f'\|^2/(nb)$. Only $nb^3\le C$ is used.
* *Noise.* $\mathbb E\|g-\mathbb Eg\|^2\le C/(nb)$. Bousquet as in Lemma 5, with envelope $Cb^{-1/2}$ and variance $C\sup f$. The exponent is $c\min(1/b,\sqrt n)$.

Reflection is $k_b*\tilde f$ with the even extension, which is in $H^1$ near the end. For the cut and renormalized estimate the denominator is at least $\frac12$. No lower bound for $f$ is used.

**Does the plain estimate fail?** Yes if $f>0$ at a finite end: $|\mathbb Eg-f|\ge cf(0)$ on a strip of width $cb$, so $\int(g-f)^2\ge cf(0)^2b$, against $C/(nb)\asymp b^2$. If $f=0$ at every finite end the zero extension is in $H^1(\mathbb R)$ and the plain estimate satisfies (B2) (m7). Failure of (B2) shows that this proof does not apply. It does not show that the count is different.

**Lemma 5, (3.3), high bins.** They use only $\|g-f\|_2$. $\int g=1$ is never used. (B2) suffices. ✓

**G2. Lemma 6 (gap, repaired).** The additional term is
$$
\varepsilon n\int_{\rm strip}|g-g^\sharp|\le\varepsilon n\sqrt{C_0b}\,\Bigl(\frac C{nb}\Bigr)^{1/2}=\frac{Cn\sqrt b}{nb}=C\,b^{-1/2},
$$
**not $C$**. It tends to infinity. The conclusion survives for another reason. $\zeta$ enters as $n\omega^2/|\cdot|=b\,(\zeta(l')-\zeta(l))^2/|l'-l|$. With $|l'-l|\ge c$ the new part is at most $2b\cdot C^2b^{-1}/c=C_G$. That is a constant **independent of $R$**, like the bias part in Lemma 6, while the gain is $cf_0R/h_0$. So take $R$ large. **Works** for compact $k$, on both sides, and for bounded or unbounded $I$. "It costs nothing" should be "it costs a constant that does not depend on $R$".

*For the Gaussian this is not enough.* There the strip has width $b\log n$. The same computation gives $C\sqrt{\log n/b}$ and a cost $C\log n$, which beats $cf_0R/h_0$ at fixed $R$. (B1) and (B2) as stated do not exclude this.
*Repair:* add
$$
\text{(B3)}\qquad\int_{\rm strip}|g-g^\sharp|\,dx\le Cn^{-1/2}\quad\text{almost surely for large }n .
$$
Then the term is $\varepsilon n\cdot Cn^{-1/2}=Cb^{-1/2}$ and the argument above applies. For compact $k$ (B3) follows from (B2). For the Gaussian versions of the four corrections it holds:

* *Mean.* At distance $d$ from the end the two kernels differ by at most $Ce^{-cd^2/b^2}$ in $L^1$, with Gaussian tails. Both reproduce constants. So $|\mathbb Eg-\mathbb Eg^\sharp|\le C\sqrt b\,\|f'\|e^{-cd^2/b^2}$, with integral $Cb^{3/2}\le Cn^{-1/2}$.
* *Noise.* At most $(b\log n)^{1/2}$ times its $L^2$ norm on the strip. That norm has mean square $C\log n/n$, and by Bousquet it is at most $C\log n/\sqrt n$ almost surely. The product is $Cn^{-1/2}\sqrt b\,(\log n)^{3/2}=o(n^{-1/2})$.

The alternative is to claim corrections other than reflection for compact $k$ only.

**The reflected part.** $\int_0^l(k_b*\tilde f-\tilde f)=(k_b*\tilde F-\tilde F)(l)$ with $\tilde F$ odd, so there is no contribution from $0$, and the bound by $\Omega(l)$ holds up to the end. ✓

**m1. PT (1).** The draft says that PT (1), like Lemma 6, sees the pilot through $\int g$ between knots. It does not. It uses A (5.1), a comparison inside one cell, where the pilot enters through $\min_c\|g-f-c\|_{L^2(J)}$. Nothing outside the cell matters. So no extra term arises there, and only the strips need a new line.

**m2. Lemma 11.** On a strip of width $w=C_0b$ (B2) gives $n\sqrt w\,\|g-f\|_{2}\le n\sqrt{C_0b}\,(C/nb)^{1/2}=C\sqrt n$. The draft has $\sqrt{nw}=\sqrt{C_0nb}$, which assumes the sharper $\|g-f\|^2_{\rm strip}\le C/n$. That does not follow from (B2), and for the bias it is not true in general. Both are $o(\sqrt{n/b})$, as $\sqrt n=\sqrt b\,\sqrt{n/b}$. For the Gaussian: $\sqrt{n\log n}=o(\sqrt{n/b})$. ✓
*Root terms:* subdivide with $V=\int|f'|\le C\sqrt b$ only, $q\le Cb$, starting with at least $n^{\delta/2}$ pieces. Then $n^{2/3}(wqV)^{1/3}\le Cn^{2/3}b^{5/6}$. Divided by $\sqrt{n/b}$ this is $C(nb^3)^{1/6}b^{5/6}\to0$. The bounds PT (2) are nonasymptotic, so $S$ may depend on $n$. ✓
On $S$ minus the strips $\mathbb Eg=k_b*f$ and $\mathrm{TV}(k_b*f-f)\to0$. ✓

**Section 9.** At an unbounded end nothing is corrected. OR Proposition 6 is about $|x|>R$ and is one-sided shell by shell. Its Gaussian tail term vanishes for compact $k$. The case $\int\sqrt f=\infty$ uses (a), so only the lower bound. ✓ No further use of the pilot near a finite end.

## 3. Theorem 13, kernel: every use of the Gaussian in limit-law.md

| Place | What is used | Compact, symmetric, $k'$ Lipschitz |
|---|---|---|
| Lemma 4 | bounds for $(\varphi*D)''$, constant $-\frac12$, tails $e^{-cL^2}$ | ✓ section 1, constant $-\frac12\sigma_k^2$ (m5), no tails |
| Theorem 3 | analyticity, $\hat\varphi\ne0$ | replaced by Theorem 14 |
| (H) | cut at $b\log n$ | ✓ local, no error |
| Lemma 5 | $\lVert k_b*f-f\rVert\le Cb\lVert f'\rVert$, $\lVert k_b\rVert_2^2=C/b$ | ✓ |
| (3.4) | symmetry, $\lvert k_b'\rvert\le Cb^{-2}$ | ✓ |
| Lemma 6, gain | $\mathbb E(\Delta_J k_\beta*W)^2=h_0-O(\beta)$ | ✓ it is $h_0-\beta\,\mathbb E\lvert\xi-\xi'\rvert$, $\xi,\xi'$ independent from $k$, for $h_0\ge2\beta$. $\mathbb E(\Delta_J\zeta)^2=O(\beta)$. Finite range, so bounded spectral density |
| Lemma 6, parts | $\zeta^\circ$ local average, $\Omega(l)$ | ✓ needs symmetry |
| Proposition 7, step 1 | $\pi^\circ\approx k_\beta'*Z^\circ$ in $C_{loc}$, change of variables | ✓ continuity of $k'$ in $L^1$ |
| Proposition 7, step 2 ff., (4.1) | $k_\beta(x)=\beta^{-1}k(x/\beta)$ scales as $\varphi_\beta$ | ✓ |
| (5.1), (5.2), continuity | moments of $\zeta$, $\overline W'$. TS E1 to E3 contain no kernel | ✓ |
| Large $s$ | $\operatorname{Var}(k_B*\widetilde W)'\to0$ | ✓ it is $B^{-1}\int k^2$ |
| Positivity | OR Proposition 7, A Theorem 5 | ✓ see below |
| Lemma 10, section 8 | none | ✓ |
| Lemma 11 | $\mathbb E\lVert g-\mathbb Eg\rVert_{2,S}^2$, Bousquet | ✓ |
| Lemma 12, variance | $\operatorname{Var}g'=\lambda_n^2f\int k'^2$ | ✓ positive |
| Lemma 12, $\sup b\lvert\nu'\rvert$ | two more derivatives of $\varphi$ | **G3** |
| Section 9 | tail term in OR Proposition 6 | ✓ zero |

**G3. $\sup_Jb|\nu'|$ in Lemma 12 (gap, repaired).** For Lipschitz $k'$, $k''$ is only bounded and measurable. $\nu'$ is then a centered sum of $k''((y-X_i)/b)$, and pointwise moments are fine. The supremum over $y$ in a cell needs control of the translates of $k''$, and for a general bounded measurable $k''$ there is none. Even for the quartic kernel $k''$ jumps at $\pm1$, so the Sobolev argument that works for the Gaussian does not apply to $\nu'$.
*Repair:* only the oscillation of $\nu$ on a cell $J$ is needed. $|\nu(y)-\nu(y_J)|\le\int_J|\nu'|$, and $\mathbb E|\nu'(y)|^p\le C_p(\lambda_n/b)^p$ for almost every $y$ by Rosenthal, as $nb\ge1$. By Hölder $\|\operatorname{osc}_J\nu\|_p\le C_p\eta\lambda_n$. This is all that the estimate of $\Pr(J\in\mathcal F_0)$ uses. **Works**, with the same exponents. The same remark covers the supremum of $|g'-\lambda\gamma|$ on $J$ in A (8.2).

**Positivity (m8).** I went through OR Proposition 7 and A Theorem 5 with $k$.

* The tilt has cost $\exp(C\lambda^5)$, without the kernel. Under it $(\mathbb Eg)'=\lambda\gamma+f'(x)+o(1)$ on $[x-b,x+b]$, exactly as the window is at least $2b$. $g$ and $g'$ have noise of variance $C\gamma^2b^2$ and $C\gamma^2$.
* In (8.3) the constant $\frac12\lambda\gamma b^2$ becomes $\frac12\sigma_k^2\lambda\gamma b^2$. It cancels in increments as before. The bias $F-k_b*F$ is at most $Cb^{3/2}\omega$ by symmetry.
* Steps 1 to 5 use the kernel only through (8.2), (8.3). Constants depend on $k$ and $\varepsilon_0$. So $\Phi_k\ge c_0(k,\varepsilon_0)/2$ on $(0,\varepsilon_0]$, and at $0$ by continuity.
* $\Phi_k$ does not depend on the correction, so use reflection here. Then no strip term arises.

Text needed: "OR, Proposition 7, holds for $k$ with $c_0$ depending on $k$", not only "the tilt".

**Same $\kappa$.** After scaling to curvature one the kernel is $k_B$ with $B=s^{1/3}$. $(k_B*\widetilde W)'$ has variance $B^{-1}\int k^2\to0$. With unit cells the energy per unit length is at most $C(1+B^{-1})$. (5.2) is uniform in $B\ge1$ and kernel free. Limits are ground states of MC, section 4, with $\gamma=1$. There is only one, whatever $k$ is. ✓

**Range of $K$ (m3).** $(0,\infty)$ is safe but not sharp.

* $K=0$: no step needs $K>0$ on a **compact** $I$ with $b\ge n^{-1+\delta}$. (B2) for the four corrections needs $nb^3\le C$. The strip terms were computed above without $K$. Lemma 12 needs $\lambda_n$ bounded below, which holds. So $K\in[0,\infty)$. For Theorem 2, $K>0$ is part of the original statement.
* *Uniform density*, $n^{-1+\delta}\le b\le n^{-\delta}$, any behaviour of $nb^3$: all four corrections have bias exactly zero, as they reproduce constants. $c_J$ and the $o(1)$ in Lemma 12 are zero. So it goes through too, with the tolerance $o((nb)^{-7/2})$.
* $\Phi_k(0)$ is already covered by $K\in(0,\infty)$ with $f$ uniform. So the restricted statement is not circular or empty at $s=0$.
* $nb^3\to\infty$, $f$ not uniform: not covered, as Remark 3 says.

## 4. Remark 2 (Epanechnikov)

**Correct.** *Theorem 14.* $(k*D)''=-\frac32\int_{t-1}^{t+1}D+\frac32\{D(t-1)+D(t+1)\}$, so it is bounded by $C\sup|D|$. The spike now enters with its height $2M_0\Lambda\eta^2$ and not with its integral, near $t=\pm1$. That is still at most $\gamma_1\Lambda$. $(k*D)'$ is as before. $h$ is Lipschitz. So the proof goes through.

*Lemma 12.* $g'/\lambda_n$ varies by $\eta^{1/2}$ on a cell. So $\Pr(J\in\mathcal F_0)\approx\eta^{1/2-}$, $\nu_0\approx\eta^{-1/2-}$, and Lemma 10(4) gives $\eta^{3/8-7/16-}=\eta^{-1/16-}$. With $p$-th moments it is $\eta^{-1/(2p)-}$. It fails for every $p$, by an arbitrarily small power. "Just fails" is accurate. The same count shows that modulus $\eta^\alpha$ with $\alpha>\frac12$ for $g'/\lambda_n$ is enough, if high moments are used.

*This case looks closable (sketch, not fully checked).* On a root $R$ with $|R|\le f_0$ the rough part of $g'$ comes from the path at $t\pm\beta$, outside $R$. For the Epanechnikov kernel the part from increments inside $R$ is an **affine function** $a_R+b_Rt$, because $k'$ is linear on $[-1,1]$. So $\{t\in R:|g'|\le\delta\lambda_n\}$ lies in one of at most $\delta^{-C}$ sets that are independent of the path on $R$. Each has measure $O(\delta^{1-})$ by the tube lemma. L, Proposition 9 (U3), applied conditionally with high moments and a union over the net, then gives a share $O(\delta^{c})$ of the crossings. This replaces Lemma 10(4) by Lemma 10(2). I would leave "open" in the text until it is written out.

## 5. Smaller points

* **m4.** Say that Theorem 1 is meant for bounded $I$ and Theorem 2 for unbounded $I$, with monotone tails at the infinite ends only and $J_K$ over $I$. (1.1) is invariant under $x\mapsto\ell x$, so the length of $I$ does not matter. ✓
* **m5.** With $\operatorname{supp}k=[-1,1]$, $\Phi_k$ depends on the shape **and** the scale of $k$. A sentence would help. Only $\sup\operatorname{supp}k=1$ matters in Titchmarsh, and $k\ge0$ is not used in Theorem 14.
* **m6.** "Local linear" must be the linear version (a boundary kernel, density of the design uniform), not a local likelihood estimate. "Boundary kernels": ask for $\int K_y=1$, $|K_y|\le C/b$, support within $Cb$. "Renormalization" must be pointwise, as in the formula. Division of the cut estimate by its total mass does not reproduce constants and fails (B2).
* **m7.** The reason is: reproduces constants, bounded by $C/b$, local. Say also "if $f=0$ at the finite ends the plain estimate is allowed".

**Numerical check.** Discretized version of section 1, quartic and Epanechnikov kernel, 200 random paths, partitions and intervals $e$ each: finite differences of $V_\chi(P)$ against $2\int_e\{(s-r)\mathbf 1_{[p,q]}-k*(s\mathbf 1_{[p,q]})\}+2\int_p^q\theta'\,k*\mathbf 1_e$ agree to $10^{-12}$. The leading coefficient never exceeded $4|e|$.

## 6. What I did not verify

* limit-law.md itself beyond the places where the kernel or the boundary enters. In particular I took Lemma 10, TS, MC Lemma 5 steps 1 to 4 and A (5.1) as given. I found no error there that affects section 10. Reports C and D were available, I read them after my own derivation, and none of their points changes a conclusion here.
* A, Theorem 5, steps 2 to 4 (blocks from general-densities.md): I checked only that the kernel does not enter.
* The Epanechnikov sketch in section 4, beyond the outline.
* No simulation of the count for other kernels or corrections.
