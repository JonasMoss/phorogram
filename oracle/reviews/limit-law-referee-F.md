# Referee F: second reading of the repairs in limit-law.md (commit 3023049)

**Verdict.** The repairs are correct. All three gaps of report C (G1 to G3), its nine minor points and the thirteen points of report D are repaired. No new error changes a statement or a proof in limit-law.md. What is left there is one wrong citation and seven small wording points.
**Theorem F in theorems.md has to be changed.** As written it includes $K=0$ on the line, which is neither defined nor proved, and it does not say that $m$ is the count of the pilot fit.

Read: the full note, the diff, OR section 3 and Proposition 7, A sections 2, 5, 6 and Theorem 5, MC sections 1 and 4 to 6, L Proposition 5, TS sections 0 to 7. The quoted results were compared with their statements, not proved again.

## 1. Issues that remain

### Must be changed

**F1. theorems.md, Theorem F.** Three points.

* "$nb^3\to K<\infty$" includes $K=0$. Then $K^{-1/6}$ is undefined, and limit-law.md, Theorem 2, has $K\in(0,\infty]$ only.
* In the setting of theorems.md $m$ is the count of the oracle fit. Theorem F never says that the fit is to the Gaussian pilot with bandwidth $b$.
* The tolerance, "for some $\delta>0$" and "$s\to\infty$" are missing.

Replace the paragraph from "**Theorem F" to "no condition on the tails." by:

> **Theorem F (one formula for the bin count of the pilot fit).** Let $g_b$ be the Gaussian kernel estimate with deterministic bandwidth $b\to0$, reflected at both ends on $[0,1]$. Let $m$ be the number of occupied bins of any fit whose loss $\int(H-g_b)^2$ is within $o(n^{-7/3})$ of the infimum, all real knots allowed. (For the uniform density: within $o(\min\{n^{-7/3},(nb)^{-7/2}\})$.) There is a continuous $\Phi:[0,\infty)\to(0,\infty)$, belonging to the Gaussian kernel and independent of $f$ and $b$, with $\Phi(s)\sim\kappa s^{1/6}$ as $s\to\infty$.
>
> * *Compact.* For every density $f\in H^1[0,1]$, the uniform one included, and $b\ge n^{-1+\delta}$ for some $\delta>0$ (and $b\le n^{-\delta}$ if $f$ is uniform)
> $$
> m\sim\sqrt{\frac nb}\int\sqrt f\;\Phi\Bigl(\frac{nb^3f'^2}f\Bigr)dx
> $$
> in probability, uniformly over the fits, and the contents are Borel.
> * *Line.* Let $f\in H^1(\mathbb R)$ be a density, $nb^3\to K\in(0,\infty)$ and $J_K(f)=K^{-1/6}\int\sqrt f\,\Phi(Kf'^2/f)\,dx$. Then $\liminf n^{-2/3}\inf m\ge J_K(f)$ almost surely, without a condition on the tails. If the tails are eventually monotone, $m/n^{2/3}\to J_K(f)$ almost surely, and $J_K(f)<\infty$ if and only if $\int\sqrt f<\infty$.

With this text Theorem F says no more than limit-law.md proves.

**F2. Wrong citation (Theorem 1, line 14).** MC, Theorem 3, is the uniqueness theorem. The constant is in MC, Theorem 1. (The later citation of MC, Theorem 3, under "Large $s$" is right.) Replace "$\kappa$ the constant of the oracle count (MC, Theorem 3)," by

> $\kappa$ the constant of the oracle count (MC, Theorem 1),

### Minor, the proof is right

**F3. Lemma 6, the new error term.** "$\epsilon O_P(1)$" holds for fixed $R$ only. The term is $\epsilon\sum_J(\Delta_J\zeta^\circ)^2/h_0$, which grows like $R$, and $R\to\infty$ is taken later. It is harmless, because its mean is at most $\epsilon CR\beta/h_0^2$. Replace "$f(x_0)(-(1-\epsilon)\mathcal G+\epsilon O_P(1)+o(1))$ for every $\epsilon>0$" by

> $f(x_0)(-(1-\epsilon)\mathcal G+\epsilon\mathcal N+o(1))$, $\mathcal N=\sum_J(\Delta_J\zeta^\circ)^2/h_0$, for every $\epsilon>0$

and after "uniformly in $\beta\in[f_0,1/f_0]$, by scaling." add

> In the same way $\mathcal N\le R/h_0$ with probability tending to one. Take $\epsilon\le\frac1{20}$.

**F4. Lemma 12.** The bound $(\vartheta-n|z|)/(C_0n)\ge\vartheta/(2C_0n)$ needs $n|z|\le\vartheta/2$, and the text asks only for $n|z|<\vartheta$. Replace "as soon as $\kappa_0\lambda_n/n=\kappa_0(nb)^{-3/2}<\vartheta$" by

> as soon as $\kappa_0\lambda_n/n=\kappa_0(nb)^{-3/2}\le\vartheta/2$, that is for all large $n$

**F5. Symbols in the proof of (5.3).** $B$, $\lambda$ and "step 1" come from A, Theorem 5. $f_0$ means $f(x)$ here, but elsewhere in the note it is the lower bound on $G$. $\theta$ is already used in section 2. The tolerance is not stated in (5.3). Replace "For fits of the reflected pilot with $nb^3\to K$," by

> For fits of the reflected pilot with $nb^3\to K$ and $\tau_n=o(n^{-7/3})$,

put before the two bullets

> Notation of A, Theorem 5, and OR, Proposition 7: $x$ is the place of the tilt, $f_0=f(x)$, $\lambda$ the size of the tilt, $B$ the noise constant in A (8.2). $\theta_0\in(0,\frac12)$ is small.

and write $\theta_0$ for $\theta$ in the second bullet (twice).

**F6. Continuity, left side.** Only $[R,2R]$ is treated, and tightness needs both sides. Replace "So the probability of no knot in $Q$ tends to zero, **uniformly in $\mu\in\mathbb R$**." by

> (Each end part has length at least $R/3$.) So the probability of no knot in $Q$ tends to zero as $R\to\infty$, **uniformly in $\mu\in\mathbb R$**. The same holds for $[-2R,-R]$.

**F7. Two meanings of $K$ (line 3).** $K$ is a set of knots also in "$p<q$ in $K$", "off $K$" and $s_K$ (Proposition 7, step 4, and Proposition 8), not only in pairs $(K,u)$. Replace the last sentence of the status paragraph by

> In sections 1 and 3 to 9 $K$ is the limit of $nb^3$. In section 2, in $(K,u)$, $s_K$, "in $K$", "on $K$" and "off $K$" it is a set of knots.

**F8. Constants for the uniform density (section 3).** There $nb^3$ may be unbounded, so constants must not depend on $\sup K_n$. They do not, since $K_n$ occurs only together with $f'$. Replace "$C$ may depend on $f$, $\sup K_n$ and $\delta$." by

> $C$ may depend on $f$, $\delta$ and, if $f$ is not uniform, on $\sup K_n$.

**F9. Shifts (Proposition 8, "Existence").** A shift changes $\theta'$ by a constant. Replace "up to an affine change of $\theta'$ that is the same for all partitions" by

> up to one constant added to both $Y'$ and $\theta'$, which changes no cost

**F10. Status lines.** Once F1 to F9 are done, replace "The repairs have not had a second reading." (limit-law.md) by "The repairs had a second reading by a third referee, whose wording changes are made here." In theorems.md replace "repairs made and not reread" by "repairs reread by a third referee". In handoff.md, priority 3, delete "a second reading of the repairs,".

## 2. The points of special attention

**No knot in a stretch, uniform in $\mu$.** Correct.

* With $\bar\theta'_J=\mu t_J+\Delta_J\overline W/h_0$ the cost of $J$ changes by exactly $(\Delta_J\zeta)^2/h_0-h_0(c-\bar\theta'_J)^2$, and that of an end part by at most $(\Delta\zeta)^2/|\cdot|$. This is the display.
* The comparison is legal: both ends of the gap are knots, and the gap is finite because $K$ is unbounded on both sides.
* $c$ and $\mu$ enter only through $c-\mu t_J$. So the infimum is over all affine sequences and depends on $W$ only. The exceptional event is one event for all $\mu$.
* $|\zeta(t)|\le C(W)\sqrt{\log(2+|t|)}$ and each end part has length at least $R/3$. So the end terms are at most $C(W)\log R/R$, wherever the ends of the gap are.
* The event that $K$ misses a compact set is open for the convergence of closed sets. So the limits of the knot sets are unbounded.
* Simulation of the first two sums (bandwidth 1, 400 paths, $k$ pieces): the probability that they are above $-R/(10h_0)$ is $0.35, 0.08, 0.01, 0.00$ for $k=5,10,20,50$ at $h_0=20$, and $0.42,0.15,0.03,0.00$ at $h_0=10$.

**(5.3) against OR, Proposition 7, and A, Theorem 5.** Correct.

* Step 1: $(B+\sqrt{\varepsilon_0})^2\le2(B^2+\varepsilon_0)$. The window constant is $\lambda$, so $C\lambda^2/K$ in A is $C\lambda$. The bias of the parts is $CK\omega^2/|R|\le CKf'(x)^2+o(1)\le C\varepsilon_0f_0+o(1)$.
* Steps 2 to 4: the slope of $g$ differs from $\lambda\gamma$ by at most $(B+\sqrt{\varepsilon_0})\gamma$, which gives the drift $(B+\sqrt{\varepsilon_0})\lambda^{-1/3}$ in blocks. Step 5: $g'\ge\frac12\lambda\gamma$ for $\lambda\ge4(B+\sqrt{\varepsilon_0})$, say.
* Tilt: $n\gamma^2b^3/f_0\to1$, so the second moment is at most $\exp(C\lambda^5)$. The tilted density is positive, as $f\ge\alpha^2>0$ and $\gamma b\to0$.
* $[0,1]$: $\zeta(0)=\zeta(1)=0$. The kinks of the even extension are at distance at least $\theta$ from $x$, so they enter only for parts with $|R|\ge c\delta$, where the bias part is $o(1)$.
* No circle: section 7 up to (7.4) uses only $\Phi(s)\le C(1+s^{1/6})$, which is proved before positivity.

**Proposition 7.** *Step 2* is right. $u'=\varepsilon^{-1}(H/f-1)$ and its energy on a typical window is $O_P(1)$, so $H/\beta\to1$ on each stretch of fixed length without knots. The slope of $u'$ is then $-(H/\beta)\sqrt{K_n}f'(x_0)/\beta^2\to-\gamma$. *Step 5* is right. For each fixed $x$ Theorem 3 gives a null set $\mathcal N_x$ of paths, and $\{u\ne\tilde u\}\cap\{x_0=x\}$ has conditional probability zero. No joint measurability of $\mathcal N_x$ is used. *Continuity of $f'$ on $G$* does follow from (3.2), by comparing two intervals of radius $|x-x'|$.

**Lemma 12.** Recomputed. One distance is at least $\vartheta/(C_0n)$, the other at least $\vartheta/(2C_0n)$. With $\kappa_0=\eta\vartheta^2/(2C_0^2)$ one has $z^2w/(a_1a_2)\le|z|\eta\lambda_nw$. So the gain is at least $|z|\eta\lambda_nw\ge\kappa_0\eta\vartheta C_0^{-1}\lambda_n^2n^{-3}$, and $\lambda_n^2n^{-3}=n^{-4}b^{-3}$. The number of pieces over $\sqrt{n/b}$ is at most $C(nb)^{7/2}\tau_n$.

**Theorems 1 and 2.** The conditions, tolerances and almost sure clauses agree with sections 7 to 9, apart from F2.

**Section 9.** Correct. $\int_{-A}^A\sqrt f\,\Phi(s)<\infty$ by the growth of $\Phi$ and Hölder. $\sqrt{rQ_r}$ with $Q_r=Cre^{-r^2/(16b^2)}$ gives the new term $re^{-r^2/(32b^2)}$. $\sum_r\sqrt{rn^{-7/8}}\le Cn^{1/4-7/16}=Cn^{-3/16}$. The proof of OR, Proposition 6, needs no lower bound on $nb^3$.

## 3. Check list for the two reports

| Issue | Repaired | Remark |
|---|---|---|
| C G1 (positivity) | yes | F5, notation |
| C G2 (knots, continuity) | yes | F6, left side |
| C G3 (null sets) | yes | |
| C m1 (measurability of $\Gamma$) | yes | $V_\chi(P)$ is continuous in the inner points |
| C m2, m3 (steps 2, 4) | yes | |
| C m4 (two end parts) | yes | $0.81\cdot\frac12\ge0.4$, and $32+$ small is below $50$ at $L_0=5$ |
| C m5, m6 (density at zero, $0.52$) | yes | |
| C m7, m8 ((5.1), $a\le\sqrt{f_0}$) | yes | |
| C m9 (Gaussian kernel) | yes | F2, citation added in the same line |
| D 1 (upper bound for $f$ on $V_0$) | yes | |
| D 2 (distances in Lemma 12) | yes | F4 |
| D 3, 4 (tolerances) | yes | |
| D 5 (uniform density, subsequences) | yes | |
| D 6 (form of (H)) | yes | exponent $n^{5\delta/8}$ for $\eta=n^{-\delta/16}$, $R\le n^{\delta/4}$ |
| D 7 ($\delta<\frac13$) | yes | |
| D 8 ($o(1)$ in Lemma 6) | yes | F3 |
| D 9, 10 ($k=0$, unbounded bins) | yes | |
| D 11, 12 ($J_K=\infty$, OR Proposition 6) | yes | |
| D 13 (TS, last generation) | not changed | report D: no effect on (2.2) |
