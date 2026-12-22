# Referee C: limit-law.md, sections 1 (statements), 2, 4, 5, and TS Corollary E3

## Verdict

**Correct. No fatal error, and no step whose failure would change a statement.** Three places need an added argument (G1 to G3). I give each one and checked that it works. The rest is minor (m1 to m9).
Theorem 3 is right, including the unusual feature that the perturbation is outside $[p,q]$.

Scope. I rederived sections 2, 4 and 5 and TS E1, E2, E3 line by line. I checked the quotations from MC sections 4 to 7, L Proposition 5, OR Proposition 7 and A Theorem 5. I took as given: Lemma 6 for the sample (I checked the Brownian version, see G2), (H), (3.3), section 7 beyond a circularity check, MC Corollary 4, and A Theorem 1 for $nb^3\to\infty$ (statement compared, proof not reread).

## 1. Theorem 3, section 2.2

* *$t_i^*$ and $W^\perp$.* $t_i^*$ is the argmin of $W-\psi(\cdot-i)$ on $i+S$, so it depends on increments in $i+S$ only. $\chi E$ is constant there and on $[p,q]$. So $p,q$ are functions of $W^\perp$, for **every** $i<j$, whether or not coalescence occurs at $i,j$. ✓
* *Coalescence only at the actual path.* The almost sure statement ("$\Gamma$ is differentiable at the actual $\chi$") is made first, for all $i<j$ and $e$. Coalescence is used afterwards, for a fixed $W$. That the good $i,j$ depend on $\chi$ through $W$ is harmless. ✓
* *$\Gamma$.* $V_\chi(P)=c_e\chi^2+\text{affine}$ with $c_e$ independent of $P$. So $\Gamma-c_e\chi^2$ is a finite infimum of affine functions, hence concave. The exceptional set is countable and depends on $W^\perp$ only, and $\chi$ is independent with a continuous law. Countably many $(e,i,j)$. ✓ Measurability: m1.
* *$V_\chi(K_a)\ge\Gamma(\chi)$ for all $\chi$.* For another $\chi$ the path on $[p,q]$ changes by a constant, so it still agrees with an $H^1$ function on $K_a\cap[p,q]$. $s_{K_a}$ does not change. Finite $K_j\uparrow$ dense give $V_\chi(K_j)\to V_\chi(K_a)$. ✓ At the actual $\chi$ equality holds by the definition of a ground state.
* *$d=0$.* (2.3) for all rational $e\subset(\sup(j+S),\infty)$ gives $\varphi*d=0$ there by continuity. $d\in L^2$ has compact support, so $\varphi*d$ is entire and vanishes. $\hat\varphi\hat d=0$ and $\hat\varphi>0$ give $d=0$. ✓
* *Ground states chosen in a nonmeasurable way.* The null set depends on $W$ and $\mu$ only. For $W$ outside it the conclusion holds for every pair. ✓

## 2. Lemma 4

All constants can be chosen in the stated order.

* $|\psi-\varphi*\psi|\le\frac12\sup|\psi''|=\frac12$. On $|t|\le L/2$ it is $-\frac12$ up to $CL^2e^{-L^2/8}$. ✓
* *Claims 1, 2.* The errors in $\theta''$ are $CM_0\Lambda\eta^3+C\gamma'+CBe^{-cL^2}$, those in $\tilde z$ are $CM_0\eta+(C\gamma'+CBe^{-cL^2})/(\Lambda\eta^2)$. $L$ and $\gamma'$ come after $\eta$. ✓ *Claim 3* ✓ (growth of $D$ is at most $j\log j$, the kernel is local).
* (2.2): $\int_B(\theta'-\bar\theta')^2=\frac1{2h}\iint(\theta'(x)-\theta'(y))^2$, so the two bounds hold. ✓
* *Buffers.* Gain on the two middle bins at least $L_0(m_2-m_1)^2/2\ge(1-\gamma_1)^2L_0^3/2$. This is the claimed $(1-\gamma_1)^2(2L_0)^3/16$. Only $\theta''$ on the buffer is used, so a gap that ends beyond $L/2$ or in the spike is covered. Two end parts, each at most $16$ or tiny. For $L_0=5$: gain $50$, end parts at most $32$, in fact $16.8$. ✓
* *MC steps 1 to 4 with bias error $\gamma_1$ and $\tilde z$.* Recomputed:

| Step | Margin |
|---|---|
| Comparator | $\frac1{48}+16y_0^2+\kappa'$, $\kappa'\ni\gamma_1/24$ |
| 1 | $(M_0-\gamma_0)^2/(8L_0+1)\approx\frac18>\frac1{48}$ |
| 2 | $\approx\frac1{12}>\frac1{48}$ |
| 3 | $\min_x\{y_0^2/(16x)+x^3/12\}=0.1179\,y_0^{3/2}$, note uses $0.07$. $0.07y_0^{3/2}-16y_0^2=6.1\cdot10^{-10}$ |
| 4 | Length below $(1/4)^{1/3}=0.63$. Noise slope at least $\frac45y^*\cdot\frac3{y_0}\ge2.4$, against $\lvert\partial_c\ell\rvert\le2$ |

  Step 3 forces $\gamma_1,\gamma_0,\rho\ll10^{-10}$. This is allowed, since $y_0$ is fixed first. In step 4 $\partial_c\beta=(\theta'(c)-\bar\theta')^2/(\Lambda\eta)^2\le(1+\gamma_1)^2h^2/4$. ✓
* *Same point.* $\tilde z-z$ has Lipschitz constant $\gamma_0$, so the cone at $r^*$ keeps slope at least $3/y_0$ and $r^*$ is also the minimum of $\tilde z$. The point forced in terms of $\tilde z$ is the argmin of $W-\psi$. ✓
* *$\Pr(\mathcal A)>0$.* Cameron and Martin applies ($\psi'\in L^2$). In the variable $r$, $z$ is Brownian with variance $1/(\Lambda^2\eta^3)$. MC's tip argument works for any slope: near its minimum the path grows faster than linearly, and on a short interval the rescaled slope tends to zero. The level fits in $[1.1y_0,1.9y_0]$ because the interval is short. ✓

## 3. Definition and Facts

✓ L, Proposition 5, step 4, gives exactly what is quoted, for all absolutely continuous functions at once. The union of the step spaces of $K_j$ is dense in the functions constant on the gaps of $K'$ (an end point of a gap is isolated or a limit of points of $K_j$), and $K'$ is null. So $s_{K_j}\to s_{K'}$ strongly in $L^2$.

## 4. Section 4

* *Units.* $n\varepsilon^2b=1$ gives (3.1). $\pi^\circ=(\varphi_\beta*Z^\circ)'$ with **standard deviation** $\beta$ in $t$. $u'$ has slope $-\sqrt{K_n}f'/f^2$. ✓
* *(4.1).* $\tilde u''=-\gamma\beta^{3/2}$, so $\mu^2=Kf'^2/f$. $K$ has dimension $x^3$, $f'^2/f$ has $x^{-3}$. $\sqrt{n/b}\int\sqrt f$ is dimensionless. ✓
* *Corollary 9.* $dt/M=f\,dx$, density at zero scales with $f^{-1/2}$. Together $\sqrt f\,\Phi$. ✓ For $s\to\infty$: $\sqrt{n/b}\,\sqrt f\,\kappa(nb^3f'^2/f)^{1/6}=\kappa n^{2/3}(f|f'|)^{1/3}$, and all powers of $b$ cancel. ✓
* *Steps 1 to 4.* Joint convergence, the bias $O(\sqrt{K_n}\,\tilde e(b))$, the splice between $p_n$ and $q_n$, and lower semicontinuity ($\pi$ strong, $u'$ weak) are right. See m2, m3.
* *Subsequences with different $K$.* The path events concern $b_n$ only. The null set of Theorem 3 lies in the space of the limit $W$, not in the sample space. So uncountably many possible $K$ do no harm. ✓

## 5. Section 5 and TS E3

* *E1 to E3.* ✓ In (U2) the count cancels for the same path and curve. $\|Z_\varepsilon-W\|_\infty\to0$ transfers the bound for fixed $a$, uniformly in $u$. Leaves: $2^{-j/2}\cdot2^{j/8}=2^{-3j/8}$. $\sum_j2^{-3j/8}(\bar a2^{j/2})^{1/14}$ converges. No last generation, since $\int(u')^2<\infty$. Arbitrary dependence of $u$ on $W$ is allowed.
* *Existence.* For $f=(\alpha+\sigma x)^2$, $\int f=1$ has $\alpha>0$ for $\sigma\le1$, and $f'^2/f=4\sigma^2$ is constant. So it gives **the** value $\mu$, not only almost every one. ✓
* *(5.1)* ✓. *Continuity* ✓ with G2.
* *$\mu\to\infty$.* $B=\mu^{2/3}$, $\operatorname{Var}((\varphi_B*\widetilde W)')=1/(2\sqrt\pi B)$, $\Phi(s)=s^{1/6}(\cdots)$. No knot in $[R,2R]$ has probability at most $C/R^2$. The limit satisfies the definition of MC with $\gamma=1$, and MC Theorem 3 identifies it. ✓
* *Positivity.* The modification of OR Proposition 7 is right. See G1.
* *No circularity.* (7.4) uses only $\Phi\le C(1+s^{1/6})$, which is available before positivity. Only "General sequences" and section 8 use $\Phi>0$.

## 6. Theorem 1

Well posed. Where $f=0$ also $f'=0$ almost everywhere, and $\sqrt f\,\Phi(nb^3f'^2/f)\le C\{\sqrt f+(nb^3)^{1/6}(f|f'|)^{1/3}\}$ is integrable. The table follows. $\sqrt{n/b}=n^{2/3}(nb^3)^{-1/6}$ gives row 2. Flat pieces are $o(n^{2/3})$ in row 3. $(nb)^{7/2}\le Cn^{7/3}$ if $nb^3\le C$, so the second tolerance matters only for the uniform density. A covers row 3 almost surely, for every nonuniform $f\in H^1[0,1]$ and every $b\to0$.

## 7. Issues

### Fatal
None.

### Gaps that need an argument (all repaired)

**G1. Positivity: OR Proposition 7 is quoted outside its statement**, in two ways: $\varepsilon_0$ arbitrary, and $[0,1]$ with a reflected pilot instead of $\mathbb R$. The special density is not in $H^1(\mathbb R)$. I went through OR and A, Theorem 5.

* *$\varepsilon_0$.* $\gamma=(f_0/K)^{1/2}$, $|f'(x)|\le\sqrt{\varepsilon_0}\gamma$. In (8.2) replace $B$ by $B+\sqrt{\varepsilon_0}$. The bias part of $n\zeta^2/|R|$ is at most $CKf'(x)^2+CK\,o_\delta(1)\le C\varepsilon_0f_0+\dots$. The gain in step 1 is $f_0\{c\lambda^2-C(B^2+\varepsilon_0)-C\lambda-C\varepsilon_0\}$, positive for $\lambda\ge\lambda(\varepsilon_0)$. In steps 2 to 4 the drift is at most $(B+\sqrt{\varepsilon_0})\lambda^{-1/3}$. In step 5 $g'\ge\frac12\lambda\gamma$ on $J$. The tilt costs $\exp(C\lambda^5)$, finite and independent of $n$, $K$, $f$. So $c_0=c_0(\varepsilon_0)$. **Works.**
* *$[0,1]$.* Take points $x\in[\theta,1-\theta]$. The tilt lives within $2\lambda b$ of $x$. Far ends of a bin enter only through $\zeta=P_n-\int g$. With the even extension $\tilde f\in H^1_{loc}$ the same Cauchy and Schwarz bound holds with $\tilde f'$, and $\zeta(0)=\zeta(1)=0$. The noise bound $\zeta^2\le Cb\log n/n$ also holds with reflection. For a far end $|R|\ge c\delta$, so both parts are $o(1)$. **Works.** Loss of $K^{-1/6}\int_{[0,\theta]\cup[1-\theta,1]}\sqrt f$, hence the factor $\frac12$.

Suggested text: these two paragraphs, or restate OR Proposition 7 in this form.

**G2. Continuity: knots "by the proof of Lemma 6".** That proof is for samples and has fixed parameters. The Brownian version should be written. Let a gap with $s_K=c$ cover $Q=[R,2R]$. Cut out the middle third in pieces $J$ of length $h_0$. By (2.1) the cost changes by at most
$$
-\sum_Jh_0\bigl(c-\mu t_J-\tfrac1{h_0}\Delta_J\overline W\bigr)^2+\sum_J\frac{(\Delta_J\zeta)^2}{h_0}+\sum_{\text{2 ends}}\frac{(\Delta\zeta)^2}{|\cdot|} .
$$
The infimum over $c$ and $\mu$ bounds the first sum below by a quantity that depends on $W$ only. The first two sums give at most $-R/(10h_0)$ with probability tending to one. The ends give at most $C(W)\log^2R/R$, as $\zeta$ is stationary Gaussian and the ends have length at least $R/3$. So the probability of no knot tends to zero **uniformly in $\mu\in\mathbb R$**. **Works.** With (5.1), bounded for bounded $\mu$, this is tightness.

**G3. Step 5 of Proposition 7: "by Fubini the null sets do no harm".** Fubini needs a jointly measurable exceptional set in $(\mu,W)$. None is shown, and "two ground states exist" is not obviously measurable. *Repair:* disintegrate the coupled law over $x_0$. Given $x_0=x$, $W$ is Brownian and $u,\tilde u$ are almost surely ground states for $\mu(x)$. So $\{u\ne\tilde u\}$ is contained in a null set of $W$, for almost every $x$. Integrate. Only the measurability of $\{u\ne\tilde u\}$ is used. **Works.** (Alternatively, the constants in Lemma 4 can be chosen independent of $\mu\ge0$, since every error is relative to $\Lambda\ge1$. Then $\eta,S,\psi,t_i^*$ do not depend on $\mu$.)

### Minor

* **m1.** Measurability of $\Gamma$: take rational inner points. $V_\chi(P)$ is continuous in them, so $\Gamma$ is a countable infimum, jointly measurable in $(W^\perp,\chi)$, and Fubini applies.
* **m2.** Steps 4, 5: in the Skorokhod representation $x_0^{(n)}$ varies, so $\beta(x_0^{(n)})$, $\gamma(x_0^{(n)})$ must converge. (3.2) gives $|f'(x)-f'(x')|\le Ce(2|x-x'|)$ on $G$, so $f'|_G$ is continuous. Say so, or carry $\gamma(x_0)$ along as L does.
* **m3.** Step 2: "constant minus $(\gamma+o(1))(t-t_0)$" also uses $H/\beta\to1$, which follows from the energy bound on the window. One clause.
* **m4.** Buffers: there can be two long end parts, so the bound is $2\cdot16+8\gamma_0^2/L_0+$ tiny against $0.4L_0^3$, and $0.4$ needs $(1-\gamma_1)^2\ge0.8$. True, but say "two".
* **m5.** "$\Phi(s)$ is the density of $W(0)-u(0)$ at zero": proved is only that mollified densities converge at zero. Write "the limit of the mollified densities at zero".
* **m6.** $\kappa\approx0.52$ stands inside a theorem. It is a simulation value ($\pm0.04$ in the source). Move it to a remark.
* **m7.** (5.1): say $q-p\ge3$, and that the ergodic theorem is used for a nonnegative functional whose mean is not known to be finite beforehand.
* **m8.** Corollary 9 needs $af^{-1/2}\le1$ on $G$, that is $a\le\sqrt{f_0}$. Harmless, as $a\to0$.
* **m9.** Theorem 1: say that $\Phi$ belongs to the **Gaussian** kernel, and that "universal" means independent of $f$ and $b$.

## 8. Numerical check

Grid version of the problem of section 2 (dynamic programming over all grid knots, my own code, a few minutes on one thread). Second solution: both end values shifted by $3$. Tube density of $W-u$ with width $a$, scaled by $\mu^{-1/3}$ for $\mu>1$.

| $\mu$ | grid step | solutions merge (within half the window) | $a=0.2$ (SE) | $a=0.4$ (SE) | $a=0.2$, over $s^{1/6}$ |
|---:|---:|---:|---:|---:|---:|
| 0 | 1/128 | 39 of 40, mean distance 18 | 0.816 (0.009) | 0.777 (0.007) | |
| 0 | 1/256 | 14 of 20, shorter window | 0.820 (0.016) | 0.777 (0.013) | |
| 1 | 1/256 | 10 of 10 | 0.904 (0.023) | 0.856 (0.020) | 0.90 |
| 5 | 1/256 | 10 of 10 | 1.249 (0.028) | 1.173 (0.019) | 0.73 |
| 15 | 1/2048 | 12 of 12 | 1.671 (0.065) | 1.604 (0.059) | 0.68 |
| Oracle, $\mu=1$ | 1/64, 1/256, 1/1024 | all | 0.699, 0.661, 0.644 (0.018) | 0.655, 0.639, 0.630 (0.014) | |

* The curves merge also for $\mu=0$, as Theorem 3 predicts. There it takes longest.
* $\Phi(0)\approx0.8$ agrees with $m/\sqrt{n/b}=0.75$ to $0.99$ for the uniform density (OR, section 6).
* $\Phi(s)/s^{1/6}$ falls towards the oracle value on a comparable grid ($\approx0.65$). The oracle value itself still falls slowly as the grid is refined. **It does not confirm $0.52$, and it does not refute it.** This does not affect any proof.

Not tested: the event of Lemma 4 (far too rare), the count itself, any rate.
