# Referee G: Theorem 2(c), section 9(c), Corollary 13, section 10

Text read: `oracle/notes/limit-law.md` at commit 8d8d146.

## Verdict

**No fatal error. No statement of a theorem is wrong.** Theorem 2(c), Corollary 13, Theorem 14 and Theorem 15 are proved, given the quoted lemmas. All repairs that report E demanded are made and right.

One sentence in section 10 is **false** on the range now claimed (the plain estimate, G2). It is not used in a proof. One example is claimed with less than what the theorem needs (G1). The rest is wording.

| | Where | Issue | Class |
|---|---|---|---|
| G1 | Section 10, *Examples* | Case G: (B2) is neither proved nor claimed for the other corrections, and the class is not defined | gap (example only), repaired |
| G2 | Section 10, *Examples* | "The plain estimate fails (B2) if $f$ is positive at a finite end" is false for $nb^2\le C$ | minor, false sentence |
| m1 | Theorem 2 | Header says $K\in(0,\infty]$, (c) has $K=0$ | minor |
| m2 | Section 1, paragraph after Theorem 2 | Claims more than Theorem 14: $nb^3\to\infty$ is not covered | minor, overclaim |
| m3 | (B1) | Norm of the $O(n^{-D})$ error, and its effect in Lemma 12 | minor |
| m4 | Section 9(c) | One-rule.md says its proof uses $nb^3\ge1$. Say where, and why it is not needed. The term $n^{1/2}$ | minor |
| m5 | Corollary 13 | Tolerance missing. Theorems are for full sequences. The almost sure clause can be as strong as in Theorem 1 | minor |
| m6 | Line 4, status, handoff | Meaning of $K$ in section 10, stale status | minor |

## 1. Section 9(c), every estimate

Assume $n^{-1+\delta}\le b$, $K_n=nb^3\to0$. Then $M=1/b\ge n^{1/3}$, $\varepsilon^{-1}=\sqrt{nb}\ge n^{\delta/2}$, $M/\varepsilon=\sqrt{n/b}$, and $\sqrt{b/n}=K_n^{1/6}n^{-2/3}$.

**Lemma 5 on the line.** ✓

* *Pilot.* Bias: $n\|k_b*f-f\|^2\le nb^2\|f'\|^2=K_nM\|f'\|^2$. Noise: mean at most $CM$, Bousquet exponent $c\min(M,\sqrt n)\ge cn^{1/3}$.
* *Histogram.* With $\lambda_J=nP(J)\le Cnb$ the terms $(N(J)-\lambda_J)^2/(nb)$ have means with sum $M$. The variances sum to
$$
\sum_J\frac{\lambda_J+2\lambda_J^2}{(nb)^2}\le\frac M{nb}+CM .
$$
The $p$-th moments sum to at most $C_p\sum_J(\lambda_J^p+\lambda_J)(nb)^{-p}\le C_p\{M+n(nb)^{-p}\}$. The last term is at most one for $p\ge1/\delta$. Rosenthal gives $\Pr(\text{sum}>2M)\le C_pM^{-p/2}\le C_pn^{-p/6}$. This is summable, also after the factor $C\sqrt n$.

**Lemma 6.** ✓ $K_n\to0$ makes the bias part vanish.

* *Noise at far ends.* $\sum_J\mathbb E\sup_J|\zeta^\circ|^p\le C_p(M+n\varepsilon^p)$ over all unit cells of the line, against the threshold $(\epsilon2^kR^2)^{p/2}$. So the infinite union converges, and for $2^kR>n^{\delta/8}$ the failure is $O(n^{-D})$.
* *Unbounded bins.* $Q$ has mass $nP(Q)=R\varepsilon^{-2}\ge Rn^\delta$. So an empty unbounded bin cannot cover it.
* (H) needs $M/R\ge n^c$ only.

**Local limit with $K=0$.** ✓ $\varepsilon^{-1}b=\sqrt{K_n}\to0$. So $\gamma=0$, $\mu=0$ and the bias of $\pi$ is $O(\sqrt{K_n}\,\tilde e(b))$. Theorem 3 and Lemma 4 cover $\mu=0$, since $\Lambda=1+\mu$. The limit is $\Phi(0)$. TS needs $n^{\delta-1}\le b\le n^{-\delta}$ and compact $V$. Both hold.

**Lemma 12.** ✓ $\lambda_n=K_n^{-1/2}\to\infty$. So $o(1)=o(\lambda_n)$, and the anticoncentration is as before.

* *Size of $z$.* $n|z|=\kappa_0\lambda_n/n=\kappa_0(nb)^{-3/2}\to0$ ✓
* *Tolerance.* At most $Cn^4b^3\tau_n$ pieces are lost, which is $C(nb)^{7/2}\tau_n\sqrt{n/b}$. $nb\le n^{2/3}$ gives $(nb)^{7/2}\tau_n\le n^{7/3}\tau_n\to0$ ✓
* *High bins.* $O(M)=o(M/\varepsilon)$ observations ✓

**Lower bound for every $f$.** ✓ Monotone tails are not used. **The case $\int\sqrt f=\infty$ is right:** for each integer $A$ almost surely $\liminf\sqrt{b/n}\,\inf m\ge\Phi(0)\int_{-A}^A\sqrt f$, and $\Phi(0)>0$. No upper bound is needed there.

**Upper bound, PT (1), (2).**

* *Start of the subdivision.* $n^{1/6}$ pieces cost $\sqrt{n^{1/6}\cdot nq}=n^{7/12}\sqrt q$. $n^{7/12}\log n\,\sqrt{b/n}\le n^{-1/12}\log n$ ✓ In Lemma 11 the start with $n^{\delta/2}$ pieces costs $n^{1/2+\delta/4}$, and $n^{\delta/4}\sqrt b\to0$ ✓
* *(2)* does not contain $b$, except through $V_S$, a deterministic number. Deviations of $\sum Y_J$ are $C_p\sqrt n$ in $L^p$, those of $\sum|J|K_J^2$ are $C_pw/\sqrt{\#\text{pieces}}$ ✓
* *A (5.1)* contains only $\min_c\|g-f-c\|_{L^2(J)}$ and $\tau_n$. The bandwidth does not enter ✓

**(3.1) of one-rule.md.** ✓ for all these $b$.

* *Envelope* $Cb^{-1/2}$. *Variance:* $CQ/r$ from $[\frac r2,3r]$. From outside at most $Cb^{-1}e^{-r^2/(4b^2)}\le Ce^{-r^2/(16b^2)}\le CQ/r$, as $r\ge R$ and $b\to0$.
* *Exponents* with $t^2$ the right side of (3.1): $nt^2/\sigma^2\ge cC_D\log n$, and $nt/U\ge n\sqrt{Q/(nb)}\sqrt b=\sqrt{nQ}\ge n^{1/16}$. The same bound holds for $nt^2/(UE)$. $b$ cancels.

**(3.2) divided by $\sqrt{n/b}$, summed over $O(\log n)$ shells.** ✓ line by line:

| Term in (3.2) | after division | sum |
|---|---|---|
| $n^{2/3}Q^{2/3}$ | $K_n^{1/6}Q^{2/3}$ | $\to0$, as $\sum_rQ_r^{2/3}$ is bounded |
| $\sqrt{n/b}\sqrt{rQ}$ | $\sqrt{rQ}$ | $C\int_{\lvert x\rvert>R/4}\sqrt f+\sum re^{-r^2/(32b^2)}+Cn^{1/6-7/16}$ |
| $\sqrt{nQ\log n}$ | $\sqrt{bQ\log n}$ | at most $C\sqrt b(\log n)^{3/2}\to0$ |
| tolerance $n^{3/2}\sqrt{\tau_nr}$ | $n\sqrt{\tau_n}\sqrt{br}$ | geometric in $r$, $bB=\sqrt{K_n}\le1$, so $\to0$ |

**Beyond $B=\sqrt{nb}$.** ✓ $B\ge n^{\delta/2}\to\infty$. $nP(|X|>B)=o(n/B)=o(\sqrt{n/b})$. **$n^{1/2}=o(\sqrt{n/b})$: yes, the ratio is $\sqrt b\to0$.** The failure is $\exp(-cn^{1/2})$.

**Monotone tails** are used for $\mathrm{TV}$ and $\sup$ on shells, for $r\sqrt{f(r/2)}\le4\int_{r/4}^{r/2}\sqrt f$, for $x\sqrt{f(x)}\to0$, and for $\int f^{2/3}|x|^{-1/3}<\infty$. All of this is in the half of the claim where they are assumed ✓

**Contents.** ✓ TS, Corollary D, with spans in $V_h$. The total over $\sqrt{n/b}$ tends to $\Phi(0)\int\sqrt f>0$. What is discarded is at most $C_*\int_{[-R,R]\setminus V_h}\sqrt f$ plus the tail, and both are small. If the integral is infinite this argument fails, and nothing is claimed.

### m1. Header of Theorem 2

Replace "Let $f\in H^1(\mathbb R)$, $nb^3\to K\in(0,\infty]$, $b\to0$, $\tau_n=o(n^{-7/3})$, $J_\infty(f)=\kappa\int(f|f'|)^{1/3}$." by

> Let $f\in H^1(\mathbb R)$ be a density, $b\to0$ and $\tau_n=o(n^{-7/3})$. In (a) and (b) let $nb^3\to K\in(0,\infty]$, with $J_\infty(f)=\kappa\int(f|f'|)^{1/3}$.

and in (c) "Let $n^{-1+\delta}\le b=o(n^{-1/3})$." by

> Let $n^{-1+\delta}\le b=o(n^{-1/3})$ for some $\delta>0$ (the case $K=0$).

### m4. The condition $nb^3\ge1$ in one-rule.md

OR says at the end of its section 3 that the proof of Proposition 6 uses "$b\to0$ and $nb^3\ge1$ only". So 9(c) should say why it may go below. The condition is used only when errors are divided by $n^{2/3}$: $(nb^3)^{-1/6}$ times $\sum\sqrt{rn^{-7/8}}$ and $\sum re^{-r^2/(32b^2)}$ must be small. In 9(c) one divides by $\sqrt{n/b}$ and this factor is gone. Replace "(3.1) there needs only $nQ\ge n^{1/8}$ and holds for these $b$." by

> (3.1) there needs only $b\to0$ and $nQ\ge n^{1/8}$. (3.2) has no condition on $nb^3$: OR uses $nb^3\ge1$ only when it divides by $n^{2/3}$.

and "and $nP(|X|>B)=o(n/B)=o(\sqrt{n/b})$." by

> and $nP(|X|>B)=o(n/B)=o(\sqrt{n/b})$, $n^{1/2}=\sqrt b\,\sqrt{n/b}=o(\sqrt{n/b})$.

## 2. Corollary 13

**Domination.** ✓ $\sqrt f\,(f'^2/f)^{1/6}=(f|f'|)^{1/3}$. Both integrals are finite for monotone tails with $\int\sqrt f<\infty$. Divide by $\sqrt{n/b}\,(1+nb^3)^{1/6}$:

* $K=0$: the right side tends to $\Phi(0)\int\sqrt f$, by continuity of $\Phi$ at $0$.
* $0<K<\infty$: $(1+K)^{-1/6}\int\sqrt f\,\Phi(Kf'^2/f)$.
* $K=\infty$: the integrand tends to $\kappa(f|f'|)^{1/3}$ where $f'\ne0$, and to $0$ where $f'=0$. The limit is $\kappa I(f)$. It is positive, as $f$ is not constant on $\mathbb R$. OR, Theorem 3, gives $m\sim\kappa I(f)n^{2/3}$ with $\tau_n=o(n^{-7/3})$ ✓

All limits are in $(0,\infty)$, so the ratio passes to the limit.

**Subsequences.** ✓ with one remark: (b), (c) and OR are stated for full sequences. Fill the missing $n$ with bandwidths that have the same limit.

**Almost sure clause.** ✓ as stated. It can be as strong as in Theorem 1. For bounded $nb^3$ the statements on the path in section 7, Lemma 5 on the line and the tail bounds hold for the full sequence $b_n$ and do not mention $K$:
$$
\limsup_n\sqrt{b/n}\,m_{\{|x|>R\}}\le C\int_{|x|>R/4}\bigl\{\sqrt f+(\sup_nnb^3)^{1/6}f^{2/3}|x|^{-1/3}\bigr\}dx .
$$
(I checked the table above for $nb^3\le C$: $B\le Cn^{1/3}$, $bB\le C$, nothing else changes.)

### m5. Replacement

> **Corollary 13 (the line at every bandwidth).** Let $f\in H^1(\mathbb R)$ have eventually monotone tails and $\int\sqrt f<\infty$, let $b\to0$, $b\ge n^{-1+\delta}$ for some $\delta>0$, and $\tau_n=o(n^{-7/3})$. Then [display] in probability, uniformly, with Borel contents, and almost surely if $nb^3$ is bounded or $nb^3\to\infty$.

> In general pass to subsequences as in section 7. (Give the other $n$ the bandwidth $(K/n)^{1/3}$, or $n^{-1/2}$ if $K=0$ and $n^{-1/4}$ if $K=\infty$. Then the theorems for full sequences apply.) If $nb^3$ is bounded, fix a path on which the almost sure statements of section 7, Lemma 5 on the line and the tail bounds of (b), (c) hold. They concern $b_n$ and not $K$.

($n^{-1/2}\ge n^{-1+\delta}$ needs $\delta\le\frac12$, without loss.) If the authors prefer the present clause, only the tolerance and the bracket are needed.

## 3. Section 10

### 3.1 The repairs of report E

| E | Made | Right as written |
|---|---|---|
| G1 (some positive slope) | yes | ✓ see 3.4 |
| G2 (strip term, (B3)) | yes | ✓ see 3.2, and G1, m3 below for case G |
| G3 (oscillation of $\nu$) | yes | ✓ $\operatorname{Var}\nu'(y)\le C/(nb^5)=C(\lambda_n/b)^2$, Rosenthal with $nb\ge1$. $\lvert J\rvert\le C\eta b$ in $x$ gives $C_p\eta\lambda_n$. $\nu$ is absolutely continuous, as $k'$ is Lipschitz |
| m1 (PT (1) is inside a cell) | yes | ✓ |
| m2 (strips in Lemma 11) | yes | ✓ |
| m3 ($K=0$, uniform) | yes | ✓ see 3.3 |
| m4 (which $I$) | yes | ✓ |
| m5 ($\sigma_k^2$) | yes | ✓ |
| m6 (definitions) | yes, for compact $k$ | case G is left as "the same corrections", see G1 |
| m7 (plain estimate) | partly | now false for small $b$, see G2 |
| m8 (positivity for $k$) | yes | ✓ |

### 3.2 (B3) and the strip terms

* *(B3) from (B2) for compact $k$.* $\sqrt{C_0b}\cdot C(nb)^{-1/2}=Cn^{-1/2}$. It uses (B2) for $g^\sharp$ too, which holds on the range of Theorem 14 ✓
* *Lemma 6.* $\varepsilon n\cdot Cn^{-1/2}=Cb^{-1/2}$. $n\omega^2/|\cdot|=b(\Delta\zeta)^2/|l'-l|$. So the additional cost is at most $2b\cdot C^2b^{-1}/c_G$, independent of $n$, $b$ and $R$. The gain is $cf_0R/h_0$. Strips are at distance at least $c_G$ from $l'$ ✓ This holds for uniform $f$ with $b\le n^{-\delta}$ too, as (B3) is the only input.
* *Lemma 11, case G, $w=b\log n$.* (B2) gives $n\sqrt w\,C(nb)^{-1/2}=C\sqrt{n\log n}$, and its ratio to $\sqrt{n/b}$ is $C\sqrt{b\log n}\to0$. **This also holds for the uniform density with $b\le n^{-\delta}$** ✓ Root term: $(wqV)^{1/3}\le Cw^{5/6}$, and $n^{2/3}w^{5/6}\sqrt{b/n}=(nb^3)^{1/6}w^{5/6}\to0$ for bounded $nb^3$. For uniform $f$, $V=0$ ✓ PT (2) is nonasymptotic and scale free, so $S$ may shrink with $n$.
* *Mean and noise in (B3), case G.* Mean: $C\sqrt b\,\|f'\|\int e^{-cd^2/b^2}dd=Cb^{3/2}\le Cn^{-1/2}$ if $nb^3\le C$, and $0$ for uniform $f$. Noise: $L^2$ norm on the strip at most $C\log n/\sqrt n$ almost surely (exponents $c\log^2n$ and $\sqrt{nb}\log n$), times $\sqrt{b\log n}$. This is $n^{-1/2}\sqrt b(\log n)^{3/2}=o(n^{-1/2})$ for $b\le n^{-\delta}$ ✓

### 3.3 Range of Theorem 14

* *Bounded $nb^3$, or uniform $f$ with $n^{-1+\delta}\le b\le n^{-\delta}$.* ✓ For uniform $f$ the bias is exactly zero, as $\int_IK_y=1$, so (B2) needs no bound on $nb^3$. In Lemma 12 $c_J$ and the $o(1)$ are zero. The tolerance is that of Theorem 1.
* *Unbounded $I$ with $K=0$.* ✓ Nothing in 9(c) looks at a finite end except Lemma 5 (use (B2)), Lemma 6 and Lemma 11 (the strip terms above, which do not contain $K$). For compact $k$ the terms $re^{-r^2/(16b^2)}$ in OR vanish. $f$ may be positive at the finite end.
* *Kernel list.* ✓ $\int k'^2>0$, symmetry for $\Omega(l)$ and (3.4), $\mathbb E(\Delta_Jk*W)^2=h-O(1)$, variance $B^{-1}\int k^2$ of the slope for large $s$.

### 3.4 Theorem 15, whole proof

I derived it again. **It is correct.**

1. *Lemma 4 for $k$.* $\psi-k*\psi=-\frac12\sigma_k^2$ on $[-L+1,L-1]$. $\lvert\psi''\rvert\le1$ gives $\lvert\psi-k*\psi\rvert\le\frac12\sigma_k^2\le\frac12$ everywhere. $(k*D)''=k''*D$ with $k''\in L^\infty$. $\theta\in C^2$. ✓
2. *(10.1).* Cut a gap that covers $[a,a+4L_0\eta]$ at $a+jL_0\eta$, $j=1,2,3$. Gain at least $0.81\,L_0^3/2$. Cost at most $8\gamma_0^2/L_0$ in the middle and at most $16$ for each end part, or $C_B\log^2L/L$ in original units if its end is beyond $\frac L2$ (then it is at least $\frac L4$ long) ✓
3. *Open set of $\chi$.* $\lvert E(t)-E(t')\rvert\le\lvert t-t'\rvert$, so for a change of size $c'<c$ the slope stays at least $c-c'>0$ and the minimum point stays. Locally constant implies constant on components ✓ The actual $\chi$ is in the set on $\mathcal A_i\cap\mathcal A_j$ ✓
4. *Concavity.* The coefficient is $\|\Pi_P\mathbf 1_e-k*\mathbf 1_e\|^2\le(2\sqrt{\lvert e\rvert})^2$. $\Gamma\ge0$ is finite. The countable exceptional set depends on $W^\perp$ only ✓
5. *Derivative and signs.*
$$
\int_p^q(s_a-\theta')(\Pi_a\mathbf 1_e-k*\mathbf 1_e)=\int_e(s_a-r_a)\mathbf 1_{[p,q]}-\int_ek*(s_a\mathbf 1_{[p,q]})+\int_p^q\theta'\,k*\mathbf 1_e .
$$
The last term does not depend on $a$. So $\int_e\{d-(r_1-r_2)-k*d\}=0$ for all rational $e$, which is (10.2) ✓ (Checked numerically: quartic kernel, 300 random paths, partitions and $e$, finite differences agree to $5\cdot10^{-12}$.)
6. *Titchmarsh.* Only the right end is used. $h=0$ on $(q,\infty)$ gives $z+1\le q$. $z\ge p$, so $J\subset[p,q]$ ✓
7. *$h$ constant on $J$.* $K_1\cup K_2$ is closed and null. Off it $r_1,r_2$ are locally constant, and $h$ is absolutely continuous. A Cantor type function is excluded ✓
8. *$c=0$.* $J\supset(q-1,q)$ with $q\in j+(0,\eta)$ contains two disjoint intervals as in (10.1), shifted by $j$. On $J$, $W=u_1=u_2$ at $t_1,t_2\in K_1$. The heights of $K_2'$ are those of $K_2$, because $u_2+\mu t^2/2$ is affine on gaps. $V_\chi(K_2')\ge\Gamma$ by "Facts". $r_1-r_2'=d-h=-c$ on $J$, and $\int_{t_1}^{t_2}(r_1-r_2')=0$ ✓ The null set is fixed before the knot sets ✓
9. *End.* $h=0$ on $(z,\infty)$ contradicts the right end $z+1$ ✓

Remark 1 ✓. Remark 2, first half: the proof needs only a Lipschitz $k$ and $\lvert(k*D)''\rvert\le C\sup\lvert D\rvert$, and the spike enters with height $2M_0\Lambda\eta^2$ ✓.

### G1. Case G in the examples

The bias bound in the text is for $K_y$ supported within $Cb$, so for strips of width $Cb$. In case G the strip has width $b\log n$. The bound $C\sqrt b\,\|f'\|$ on it gives $Cb^2\log n$, which is more than $C/(nb)$ when $nb^3\asymp1$. So (B2) needs the decay $e^{-cd^2/b^2}$. It is true, but the text asserts only (B3). "The same corrections" is also undefined, since the class above has compact support. Theorem 14 itself is not affected, because (B2) is a hypothesis there. Replace the sentence "In case G the same corrections satisfy (B3): ... is $o(n^{-1/2})$." by

> In case G let $k_y^\sharp$ be the reflected kernel, $d$ the distance from $y$ to the nearest finite end, and suppose $\int_IK_y=1$ and $|K_y(z)-k_y^\sharp(z)|\le\frac Cb\exp\{-c(d^2+(y-z)^2)/b^2\}$. This holds for the division by $\int_Ik_b(y-z)dz$ and for the linear form of the local linear estimate. Then (B1) holds. If $nb^3\le C$, the means of $g$ and $g^\sharp$ differ by at most $C\sqrt b\,\|f'\|e^{-cd^2/b^2}$. This has $L^2$ norm at most $Cb\le C(nb)^{-1/2}$ and integral at most $Cb^{3/2}\le Cn^{-1/2}$. For uniform $f$ the means agree. The noise satisfies (B2) as in Lemma 5, and the noise part of (B3) is $o(n^{-1/2})$.

*Checked.* Division: $k_b(y-z)(a_0^{-1}-1)$ with $a_0\ge\frac12$ and $1-a_0\le Ce^{-d^2/(2b^2)}$. Local linear: $k_b(y-z)\{(a_2-a_1v)/(a_0a_2-a_1^2)-1\}$, $v=(z-y)/b$, with $|a_1|\le Ce^{-d^2/(2b^2)}$ and a determinant bounded below. The reflected term: $(y+z)^2\ge\frac12(d^2+(y-z)^2)$ with the end at $0$. $\int_0^\infty b\,e^{-2cd^2/b^2}dd=Cb^2$ ✓

### G2. The plain estimate

With $f(0)>0$ at a finite end the squared bias of the plain estimate has integral $\asymp f(0)^2b$. (For the quartic kernel $0.048f(0)^2b$ per end.) This is at most $C/(nb)$ **if and only if $nb^2\le C$**. At $nb^3\asymp1$ it fails, which was the case in report E. The range now goes down to $b\ge n^{-1+\delta}$. For $n^{-1+\delta}\le b\le Cn^{-1/2}$ the plain estimate satisfies (B1) and (B2), and for compact $k$ also (B3). So Theorem 14 covers it. In case G (B3) holds as well, since the strip part of the mean is at most $Cb\le Cn^{-1/2}$. If $f=0$ at the finite ends, extend by zero, and the plain estimate satisfies (B2) for all bounded $nb^3$.

Replace "The plain estimate fails (B2) if $f$ is positive at a finite end. That does not show that its count is different." by

> The plain estimate, without correction, has squared bias of order $f(a)^2b$ in the strip at a finite end $a$. So if $f(a)>0$, it fails (B2) when $nb^2\to\infty$. That does not show that its count is different. If $nb^2\le C$, or if $f=0$ at all finite ends and $nb^3\le C$, it satisfies (B1) to (B3) and Theorem 14 applies.

*Case G with $f=0$ at the ends, checked:* the difference from $g^\sharp$ is $\int k_b(y+z)f(z)dz\le C\sqrt b\,\|f'\|e^{-cd^2/b^2}$, as $f(z)\le\sqrt z\,\|f'\|$. So (B2), (B3) follow as in G1.

### m3. (B1) in case G

On an unbounded $I$ the error must be small in $L^1$ as well (it enters $\int g$ in Lemma 6), and Lemma 12 compares means of $g$ over very short pieces. Replace "(in case G up to $O(n^{-D})$)" by

> (in case G up to $O(n^{-D})$ for every $D$, in supremum and in $L^1$)

and add at the end of "*Lemma 12*" in section 10

> In case G take $g^\sharp$ for $g$ on $V_0$. This changes $\Delta(v)$ by $O(n^{-D})$, which is less than $\frac12\eta\lambda_nw$, as $w\ge\vartheta/(C_0n)$ and $\lambda_n\ge n^{-1/2}$.

($\lambda_n=(nb^3)^{-1/2}\ge n^{-1/2}$ for all $b\le1$, so this also covers uniform $f$. The factor $\frac12$ goes into $\kappa_0$.)

## 4. Claims beyond the proofs

* **m2.** The paragraph after Theorem 2 says without restriction that the form of the law, $\kappa$, the criterion and the contents "stay the same" for other kernels, corrections and intervals. For $nb^3\to\infty$ and nonuniform $f$ this is not proved (Remark 3 says so). Replace its first two sentences by

> **Other kernels, other boundary corrections, any closed interval:** Theorems 14 and 15 in section 10, for bounded $nb^3$, and for the uniform density. There the form of the law, $\kappa$, the criterion $\int\sqrt f<\infty$ and the contents stay the same.

* **G2** above is the only false sentence I found.
* "Epanechnikov: just fails. Open." is honest. Remark 3 is right.
* `theorems.md`, Theorem F, does not claim (c), Corollary 13 or section 10. `handoff.md`, line 9, says "at $nb^3\to K$ on the line", which is now less than what is proved.

### m6. Notation and status

Line 4: replace by

> In sections 1 and 3 to 9, and in Theorem 14, $K$ is the limit of $nb^3$. In section 2 and Theorem 15, in $(K,u)$, $s_K$, $K_a$, "in $K$", "on $K$" and "off $K$" it is a set of knots. $K_y$ in section 10 is a kernel.

Status, last two sentences: replace by "Section 10 was read by a fourth (E). Its repairs, Theorem 2(c), section 9(c) and Corollary 13 were read by a fifth (G)", with what is then changed.

## 5. What I did not verify

* TS (Lemmas B, C, Corollary D, E3), A (5.1), MC Lemma 5 and the subdivision bound in compact-h1-counts.md: I read the statements and the places where $b$, $M$ or $\varepsilon$ enters. I did not prove them again.
* Positivity for $k$: I relied on report E for steps 2 to 5 of A, Theorem 5, and checked only which constants see the kernel.
* OR, Theorem 3, for $K=\infty$ is taken as refereed.
* That Lemma 12 "just fails" for Epanechnikov: I did not recompute the exponents.
* No simulation of a count was made. The numerical check covers only item 5 of 3.4 and the constant in G2.
