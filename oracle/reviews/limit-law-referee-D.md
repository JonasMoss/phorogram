# Referee report D

Scope: `limit-law.md` sections 1 (statements), 3, 6, 7, 8, 9, and `tube-scaling.md` (TS) sections 0 to 6.
Not in scope: sections 2, 4, 5 of `limit-law.md` (used here as given: Theorem 3, Proposition 7, Proposition 8, Corollary 9), TS sections 7 to 11.

**Verdict. No fatal error and no gap that needs a new argument.** Thirteen minor points, each with a repair that I checked. Lemma 12, the main new step, is correct in both regimes.

## 1. Issues

All are minor. "Repair" means a change of wording or constants, and I checked that it suffices.

1. **Upper bound for $f$ on $V_0$ (section 3, used in 7 and 8).** The text only asks $f\ge f_0/2$ on $V_0$. The lower bound in section 7 uses $C_0=4/f_0+2$ and claims $H\ge2f$ on a high bin that meets $G$. That needs $f\le2/f_0$ on $V_0$, not only on $G$. Section 8 also needs an upper bound to pass from $P(V_h\setminus G)$ to $|V_h\setminus G|$.
   *Repair:* require $f_0/2\le f\le2/f_0$ on $V_0$. This holds for small $h_1$ by uniform continuity, and A has it.

2. **Distance to the right end in Lemma 12.** "The distances from $v$ to the ends of $\mathcal P$ are at least $\vartheta/(C_0n)$" is right on the side of the crossing that $v$ comes after, but not on the other. There $X$ has already used up $\varepsilon nz$, so the distance is at least $(\vartheta-nz)/(C_0n)$ with $nz=\kappa_0(nb)^{-3/2}$.
   *Repair:* write $\vartheta/(2C_0n)$, $a_1a_2\ge\vartheta^2/(2C_0^2n^2)$ and $\kappa_0=\eta\vartheta^2/(2C_0^2)$. Then $|z|w/(a_1a_2)\le\eta\lambda_nw$ and the gain is still at least $|z|\eta\lambda_nw$. With the old $\kappa_0$ it is $(1-o(1))$ times that, so nothing breaks.

3. **Tolerance in Theorem 1.** "and for the uniform density also $\tau_n=o((nb)^{-7/2})$" can be read as an alternative. It must be an additional condition: for small $b$ ($nb\ll n^{2/7}$) the second alone would allow $n\tau_n\to\infty$, and Lemmas 5, 6 and Proposition 7 need $n\tau_n\to0$.
   *Repair:* $\tau_n=o(\min\{n^{-7/3},(nb)^{-7/2}\})$ for the uniform density.

4. **Theorem 2 states no tolerance.** *Repair:* $\tau_n=o(n^{-7/3})$. This suffices for A Theorem 4(a), for Lemma 12 at $nb^3\to K$, and in OR Proposition 6, where $n^{3/2}\sqrt{\tau_nB}\le o(n^{7/12})$ for $B\le n^{1/2}$.

5. **"Bounded away from zero" in the paragraph on general sequences.** For the uniform density the right side of (1.1) over $\sqrt{n/b}\,(1+nb^3)^{1/6}$ tends to zero if $nb^3\to\infty$. *Repair:* say "for $f$ not uniform". The uniform case needs no subsequences, since (7.4) covers it directly.

6. **Form of (H).** It is stated for $\int\mathcal F f\,dx$ with a fixed $\eta$. It is used (a) for counts of cells ($\#\mathcal F_0$), and (b) in Lemma 6 for all $k$ with $2^kR\le n^{\delta/8}$ at once, where the errors must be summable in $k$.
   *Repair:* (a) is the same Hoeffding bound with $O(\log n)$ colours and $O(M/\eta)$ cells. (b) take the error $n^{-\delta/16}$ for each of the $O(\log n)$ values of $k$. The exponent is $n^{-\delta/8}M/(2^kR\log n)$, which is a positive power of $n$ as $M\ge n^{\delta}$. Then the total error tends to zero.

7. **Range of $\delta$.** With $b\le Cn^{-1/3}$ TS and Lemma 11 need $M\ge n^\delta$ and $bn^{\delta/2}\to0$. *Repair:* say once in section 3 that $\delta<\frac13$ without loss. Now it appears only inside Lemma 11.

8. **The $o(1)$ in $-\mathcal G+o(1)$ (Lemma 6).** $H_0$ is arbitrary, so the constant $c$ may be huge and the error in $\sum h_0(\cdot-c-at_J)^2$ is not additive. *Repair:* $(x+o)^2\ge(1-\epsilon)x^2-o^2/\epsilon$. As the first sum in $\mathcal G$ is an infimum over $c,a$ and the second sum is tight, one gets $-(1-\epsilon)\mathcal G+\epsilon O_P(1)+o(1)$, which is enough.

9. **$l$ closer than $Rb$ (Lemma 6).** The list of distances starts at $Rb$. An end $l\in[t_0,t_0+R]$ belongs to $k=0$ and has the same bound, since $|l'-l|\ge cRb$.

10. **Unbounded bins on the line (Lemma 6 in section 9).** If the bin that covers $Q$ is unbounded, then $H=0$ on it and it is empty. That is impossible for large $n$, since $Q$ has $\sim R\varepsilon^{-2}\ge n^{\delta'}$ observations. One sentence is missing.

11. **$\mathbb R\setminus G$ when $J_K(f)=\infty$ (section 9).** The good set was chosen so that the integral over the complement is small. For $J_K=\infty$ choose $G\subset[-A,A]$ with $\int_G\sqrt f\,\Phi\ge J_K(f;[-A,A])-1$ and let $A\to\infty$. Countably many $G$.

12. **OR Proposition 6.** As stated it assumes $nb_1^3\to\infty$, so the text should say that the *proof* is quoted. It does say so. In fact nothing in that proof uses $nb^3\ge c$: only $b\to0$ and $B\le n^{2/3}$. The factor $(nb^3)^{-1/6}$ is $n^{-2/3}\sqrt{n/b}$.

13. **TS, last generation.** Different components of $t(V)$ may reach length $<2\varepsilon^2$ at different depths, so at the last depth only some components have cells. The lower half of (0.3) then holds with $c_V$ taken over the components that are left. No effect.

## 2. What I verified, point by point

**1. Lemma 5.** Bias $n\|k_b*f-f\|^2\le nb^2\|f'\|^2=K_nM\|f'\|^2$. Bousquet: $U=Cb^{-1/2}$, $\sigma^2\le C$, $E\le C(nb)^{-1/2}$, so $UE\le C/(\sqrt n\,b)$. **This is not bounded when $b\ll n^{-1/2}$**, but $nt^2/(UE)=\sqrt n$ at $t^2=1/(nb)$. The exponent is $c\min(M,\sqrt n)$, as claimed. Comparison histogram: bias $\le CK_nM$, noise is $M$ independent terms with bounded moments, and Rosenthal has failure $CM^{-p/2}$, which beats the $\sqrt n$ of conditioning because $M\ge n^\delta$. For reflection, $\mathbb Eg$ is the convolution with the even extension, which is in $H^1_{loc}$.

**(3.1) to (3.4).** Re-derived. In (3.4) the middle claim uses $\int\varphi_b(z)(|z|+Rb)\,e(|z|+Rb)\,dz\le C_Rb\,\tilde e(b)$, the last $\int\varphi_b'=0$.

**2. Lemma 6.**
* (3.5) is exact: $\int_J(h_J-g)^2-\int_J(H_0-g)^2=|J|\{(h_J-\bar g_J)^2-(H_0-\bar g_J)^2\}$ and $h_J-\bar g_J=\omega_J/|J|$.
* Units: $n\omega_J^2/|J|=b(\Delta_J\zeta)^2/|J|=f(x_0)(\Delta_J\zeta)^2/h_0$, and $n|J|(\bar g_J-H_0)^2=f(x_0)h_0(\cdot)^2$. The bias enters at order $\varepsilon^{-1}b\tilde e=\sqrt{K_n}\,\tilde e\to0$, in $\pi$ and in $\zeta$ alike.
* **One unit per bin is right.** $\mathbb E(\Delta_J\varphi_\beta*W)^2=h_0-1.128\beta$ ($=h_0-2\beta/\sqrt\pi$) and $\mathbb E(\Delta_J\zeta)^2\approx0.47\beta$. So the net gain is $1-1.6\beta/h_0$ per bin. Quadrature for nine pairs $(\beta,h_0)$ agrees.
* Removing $c$ and $a$ costs at most twice the largest eigenvalue of the covariance, which is at most 1, since $\operatorname{Var}\sum a_J\Delta_J(\varphi*W)\le h_0|a|^2$. The bound is uniform in slope and constant because both are inside the infimum.
* With $R/(3h_0)$ bins the mean is about $R/(3h_0)$, above $R/(10h_0)$. Monte Carlo ($\beta=1$, $h_0=20$): $\Pr(\mathcal G<R/(10h_0))=0.36,\ 0.01,\ 0.00$ for 5, 20, 50 bins.
* Noise of the remaining parts: $\sum_k2^kR(\epsilon2^kR^2)^{-p/2}\to0$ for $p\ge4$. $\zeta^\circ$ is $\varepsilon n\{(F_n-F)-\varphi_b*(F_n-F)\}$, also with reflection (odd extension of the distribution function), so its moments are bounded everywhere. For $2^kR>n^{\delta/8}$ a union over $O(M+2^kR)$ intervals is summable.
* Bias of the remaining parts: Taylor with $\int v\varphi_b=0$ and Cauchy-Schwarz give $\varepsilon n b^{3/2}\Omega(l)$. $b(\varepsilon nb^{3/2})^2=K_n$. Near $x_0$: $\Omega(l)^2\le C_G(|l-x_0|+b)\le C_G|l'-l|$ for $l$ on either side. Far: $\Omega^2\le C\|f'\|^2$, $|l'-l|\ge h_1/2$. So it is $C_G$, independent of $R$, for $l$ anywhere on $[0,1]$ or $\mathbb R$.
* Order of constants: $h_0$ (depends on $f_0$), then $\epsilon\ll f_0/h_0$, then $R$. Uniformity over fits: the bad event is a function of the sample and $x_0$ only, with a supremum over $l,r$.

**3. TS sections 0 to 6 and Lemma 10.**
* Lemma A: exponents $\frac78+\frac18$, factor $2^{-3j/8}$, constant 2 (4 is claimed). $M\ge n^\delta$ enters in (2.4) only.
* Lemma B: all four choices of $K_J$, the case $\sqrt\ell<a$, the last generation (all counts at most $N(J)$ and $\varepsilon^{-1}\sqrt\ell\ge1$), and the independence of $r$ in 4.
* **Lemma C is correct.** At depth $i\ge1$ the final cells have split parents, at most $\Lambda M$, and lie in at most $3\nu M$ depth-zero cells: $k_i=\min(2\Lambda,3\nu2^i)M$. Hölder gives $\eta^{1/2}2^{-i/2}(k_i/M)^{7/8}(2^i/\eta)^{1/8}$, which is the stated term. The sum over $i$ in both cases is right. Nothing requires $\nu\le1$. The envelope event covers all cells at all dyadic $\eta$, so $\mathcal F$ and $u$ may depend on the data.
* Lemma U: scaling of $b$, $a$ and $\eta$ re-derived. It is not used in Theorem 1.
* Theorem D: Lemma D0 (including knots at observations), the three events, (6.3), the sum over blocks, (6.4) and Corollary D. The return times have law $p_k$, via $\sum e^{-j}j^js^j/j!=1/(1-\mathcal T(s/e))$. The constant in front of $S^\circ-m^\circ$ is absolute.
* The quoted inputs (tube lemma, MC Corollary 4, L Proposition 9, estimate (2) of compact-h1-counts.md) say what TS quotes and contain only $\varepsilon$. I did not re-prove them.

**4. Lemma 11.** A (5.1) is a statement in $z=nF$ and contains no $b$ or $T$. I re-derived it. Starting with $\max(\lceil n^{\delta/2}\rceil,\lceil(nw^2V^2/q)^{1/3}\rceil)$ pieces gives $n^{1/2+\delta/4}$. The two parts of PT (2) then hold with failure $C_pn^{-p\delta/4}$, so with $O(n^{-D})$. After multiplication by $\sqrt{b/n}$ the terms are $\sqrt{bn^{\delta/2}}$, $K_n^{1/6}(wqV_S)^{1/3}$, $C\sqrt{w(q+\eta)}$ and $n\sqrt{b\tau_n}\to0$. $\mathrm{TV}_S(k_b*f-f)\le\int_S|k_b*f'-f'|\to0$. $C_*$ is absolute.

**5. (7.1) to (7.3) and the order of limits.** For fixed $G$: $n\to\infty$, $h\to0$, $a\to0$. This is legitimate because $C_\Lambda$ depends on $\Lambda_G$ and not on $h$ (only the upper half of (0.3) enters). Then for fixed $G,\vartheta$: $\eta\to0$ in Lemma 12. Then $\vartheta\to0$, then $G\uparrow$, where only $C_*$ remains. High bins: $nwH_0\le4n\int(H-f)^2/H_0$, in total $O(M)$, relative size $\varepsilon$.

**6. Lemma 12.** I tried to break each step.
* *Zeros.* Between robust crossings $X$ falls continuously through zero. Cutting there leaves $H$ unchanged. $\rho-1\le2\lfloor\rho/2\rfloor$.
* *Sign.* $z=-X/(\varepsilon n)$. For $\Delta>0$ one needs $X<0$: right of the last zero. An observation met while $-\vartheta\varepsilon\le X_-<0$ would lift $X$ above zero and force a later zero. For $\Delta<0$, left of the first zero, the mirror argument works: an observation with $0<X<\vartheta\varepsilon$ has $X_-<0$ and so an earlier zero.
* *Size.* $nz$ runs through $(0,\vartheta)$, and $\kappa_0\lambda_n/n=\kappa_0(nb)^{-3/2}\to0$ in both regimes, even if $\lambda_n\to\infty$.
* *Gain.* $|z|\eta\lambda_nw$ with $w\ge\vartheta/(C_0n)$ gives $c\lambda_n^2n^{-3}=cn^{-4}b^{-3}$. $n^4b^3\tau_n\sqrt{b/n}=(nb)^{7/2}\tau_n$. For $nb^3\le C$ this is at most $Cn^{7/3}\tau_n$. For the uniform density with $nb^3\to\infty$ the second tolerance is exactly what is needed.
* *Weight.* $\Delta(v)=\int g'k$, $k=(y-l)/a_1$ left of $v$ and $(r-y)/a_2$ right of it, so $\int k=w/2$. If $|g'|>2\eta\lambda_n$ on $\mathcal P$, then $g'$ has one sign and $|\Delta|>\eta\lambda_nw$. So the three classes are exhaustive.
* *Cover.* $\mathcal P$ is shorter than $\eta/2$, contains a point of $G$, lies in $V_h$ and meets at most two cells. The cell with the small $|g'|$ contains a point of $G$ or is next to one that does, so it is in $\mathcal F_0$ and $\mathcal P\subset\bigcup\mathcal F$. Different pieces have different counted jumps.
* *Anticoncentration.* $\operatorname{Var}g'(y)\sim f(y)/(4\sqrt\pi\,nb^3)$. The summands have ratio $C(nb)^{-1/2}$ to the standard deviation. The bound for an interval of length $C(\eta+\eta A)$ is uniform in the shift $c_J$. $\lambda_n$ is bounded below when $K_n\le C$, and for the uniform density the shift is exactly zero, so $\lambda_n\to0$ does no harm. A nonuniform $f$ with $nb^3\to\infty$ is not treated here (A covers it).
* *Exponents.* $\nu_0=C\eta^{-1/8}$, and $\frac38-\frac78\cdot\frac18=\frac{17}{64}>\frac14$.

*Numerical check.* Uniform density, reflected pilot, dynamic program on a grid of $G$ cells, $n=100$, $b=0.1$, 4 samples, robustness 0.1. Values divided by $\sqrt{n/b}$:

| $G$ | $m$ | $S$ | $\sum(\rho-1)_+$ |
|---:|---:|---:|---:|
| 5000 | 0.712 | 0.830 | 0.095 |
| 10000 | 0.806 | 0.846 | 0.032 |
| 20000 | 0.846 | 0.846 | 0.000 |
| 40000 | 0.846 | 0.846 | 0.000 |
| 80000 | 0.846 | 0.846 | 0.000 |

So with fine grids no bin has two robust crossings, and $m=S$ in total. Other runs: $\sum(\rho-1)_+$ was 0.02 to 0.03 when $G\lambda_n/n^2$ was about 6 to 7, and 0.13 to 0.18 when it was about 1. That is the scaling of the cut position in the proof. Small samples, so this checks the mechanism and not the limit.

**7. General sequences.** In probability: on a further subsequence with $nb^3\to K\in[0,\infty]$ all almost sure results apply (extend $b_n$ off the subsequence arbitrarily in the same class). Almost surely with $nb^3$ bounded: the null sets come from step 1 of Proposition 7 (the noise pair $(Z^\circ,\pi^\circ)$ has a limit that does not involve $K$), the noise events of Lemma 6, Lemmas 5, 10, 11 (inequalities for each $n$ with $K_n$) and $\#\mathcal F$. All belong to the full sequence $b_n$. The null sets of Theorem 3 are used in the law of the limit, for one $K$ at a time, and never on the sample path. So no null set depends on the subsequence. For $nb^3\to\infty$, $f$ not uniform, this is A Theorem 2(a), which is almost sure for each deterministic sequence.

**8. Section 8.** $S^\circ\le S_{V_h}(u)$, $m-m^\circ\le C_h+m_{[0,1]\setminus V_h}$ and the display are right. $\int_G\sqrt f\,\Phi-\mathcal J\le0$, so for $h\to0$ only $\eta_2$ is left. Corollary D applies with $(G,h)$ as the parameter, since $\Lambda_G$ drops out before the constant is used.

**9. Section 9.**
* Lemma 5 on the line: $\sum_J\mathbb E(\cdot)=1/b$, variances $C(M+M/(nb))$, $p$-th moments $C_p(M+n(nb)^{-p})$. With $nb\ge cn^{2/3}$, Rosenthal suffices.
* The rest of sections 3 to 7 needs only $V_0$ bounded, $f$ bounded, $f'\in L^2$, and total $t$-length $M$. The lower bound does not use Lemma 11.
* **OR Proposition 6 with $o(1)$ in place of 1.** I went through its proof. After division by $n^{2/3}$ the third term of (3.2) is $(nb^3)^{-1/6}\sum_r\sqrt{rQ_r}$. The three parts of $Q$ give $4\int\sqrt f$, $C_f\sum_rre^{-r^2/(32b^2)}\to0$ and $\sum_r\sqrt{rn^{-7/8}}\le Cn^{-3/16}$ for $B\le n^{1/2}$. The terms $n^{7/12}$ and $\sqrt{nQ\log n}$ are $o(n^{2/3})$ over $O(\log n)$ shells. So the display in (b) is right, also at fixed $K$ and for small $K$.
* Beyond $B=\sqrt{nb}$: $\int\sqrt f<\infty$ and monotone tails give $x\sqrt{f(x)}\to0$, so $nP(|X|>B)=o(\sqrt{n/b})$.
* Equivalence: $\sqrt f(f'^2/f)^{1/6}=(f|f'|)^{1/3}$. For monotone tails $\int_r^{2r}(f|f'|)^{1/3}\le(rf(r))^{2/3}\le C\int_{r/2}^{r}f^{2/3}x^{-1/3}$, finite as $f=o(x^{-2})$. On compact sets Hölder. So $J_K<\infty\iff\int\sqrt f<\infty$.

**10. Statement of Theorem 1.** The three regimes, the table, the conditions on $b$ and the almost sure clause match what is proved, with points 3 and 5 above.

## 3. Not verified

* Theorem 3, Propositions 7 and 8, Corollary 9 (the other referee). My conclusions on (7.1), (7.4), section 8 and section 9 depend on them, in particular on positivity, continuity and growth of $\Phi$.
* The tube lemma, MC Lemma 1 to Corollary 4, L Proposition 9, compact-h1-counts.md (2), A main theorem, OR Theorem 3 for $nb^3\to\infty$. I checked that they state what is quoted, not their proofs.
* TS sections 7 to 11.
* The value of $\Phi$ or the limit itself by simulation.
