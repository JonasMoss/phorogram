# Referee report H on `oracle/notes/asymmetric-kernels.md`

**Verdict.** No fatal error. Theorems 1, 2, 3 are correct as far as I can check, given LL, A, OR, PT. Four steps of the written proof do not stand as written, all repairable with the texts below, and Remark 1 is an overclaim.

## Issues

| # | Place | Class | What |
|---|---|---|---|
| 1 | Section 3, Lemma 6 | gap | The division by $|l'-l|$ is missing. "$K_nh\to0$" is false for short parts, and the $\log(1/h)$ in the deep part is then harmful |
| 2 | (E4) and its use in section 4 | gap | $\min(1/h,\sqrt{nh})\ge n^{c\delta}$ is false if $h\to0$ slowly |
| 3 | (K3), proof | gap | Euler and Maclaurin is not a proof near the ends. An exact formula exists |
| 4 | Section 4, (P) and (D) | gap | "is that of a Gaussian kernel estimate" is not a proof. (E1), (E3) give $\|g-f\|_2\to0$ in probability only |
| 5 | Remark 1 | overclaim | "(K1) to (K5) only" is wrong |
| 6 | Section 5, far ends | minor | Union over infinitely many $l$ is not addressed |
| 7 | Theorem 2(b) | minor | "No condition on the tail", but $\int xf'^2<\infty$ is one |
| 8 | (E1), (E2) | minor | Sign, weighted Schur test, $L^2$ convergence not proved |
| 9 | Proposition 7, (H) | minor | (K5) controls $\partial_y$, LL integrates by parts in $z$. Cut at $b\log n$ is too short for tails $e^{-c|v|}$ |
| 10 | Section 5, tail | minor | $I(f)<\infty$ is used and not said. The constant in $Q$ depends on $f$. The $\log n$ term of (3.1) |
| 11 | Section 6 | minor | The finite $h$ width need not be guessed |
| 12 | Table, Theorem 3, Remarks 2, 3 | minor | Wording |

### 1. Lemma 6

In LL the loss of a remaining part is $h\,(\zeta(l')-\zeta(l))^2/|l'-l|$, and $|l'-l|\ge cRh$ only. So a mean of size $\varepsilon nh^2$ costs up to $h(\varepsilon nh^2)^2/(cRh)=K_n/(cR)$, not $K_nh$. This is bounded, and decreases in $R$, so Lemma 6 survives. But with the bound $\varepsilon nh^2\log(1/h)$ of the note for the deep mean the same division gives $K_n\log^2(1/h)/R$, which is unbounded. One must use that the deep part is proportional to $|l'-l|$ inside $V_0$. Also $\int_I e\,dz=0$ exactly, and what is needed is the integral of *each near part*.

**Replace** everything from "Now $K$ is not a convolution" to "all mean parts vanish.)" by:

> Now $K$ is not a convolution. Put $k(z)=\int_IK_y(z)dy$ and $a_l(z)=\int_{y\in I,\,y<l}K_y(z)dy-k(z)\mathbf 1_{z<l}$. Then exactly
> $$e=a_{l'}-a_l+(k-1)\mathbf 1_{(l,l')}.$$
> $a_l$ is the *near part*: it is $-\int_{y>l}K_y(z)dy$ for $z<l$ and $\int_{y<l}K_y(z)dy$ for $z>l$, so $|a_l(z)|\le Ce^{-c|z-l|/s(l)}$. By Fubini and (K3) $|\int a_l\,dz|=|\int_{z<l}(1-k)dz|\le Ch^2$. The last term is the *deep part*. The loss of the remaining part is $h(\zeta(l')-\zeta(l))^2/|l'-l|$ with $|l'-l|\ge cRh$. If $(l,l')\not\subset V_0$, then $|l'-l|\ge c_G$.
>
> * *Near parts, noise.* $\varepsilon^2n\int a_l^2f\le C_f\varepsilon^2ns(l)\le C_f$. For the supremum over $l$ in an interval $\Delta$ of length $h$ use $\varepsilon n\int_\Delta|g-\mathbb Eg|dy$, whose moments are bounded since $\varepsilon nh(ns)^{-1/2}\le C$, and the oscillation of the centered sum of $k(X_i)\mathbf 1_{X_i<l}$ over $\Delta$. All moments are bounded, as in LL.
> * *Near parts, mean.* $\varepsilon n|\int a_lf|\le C_f\varepsilon n\{h^2+h^{3/2}\Omega(l)\}$. The second term is the bias term of LL. The first adds at most $Ch(\varepsilon nh^2)^2/|l'-l|=CK_nh/|l'-l|\le CK_n/R$ to the loss, so at most a constant that does not depend on $R$.
> * *Deep part.* By (K3) $\int_l^{l'}|k-1|f\le C_f\{h^2|l'-l|+h^2\mathbf 1_{|l'-l|\ge c_G}\}$ up to $e^{-c_G/h^2}$. So the mean adds at most $C_GK_nh(1+|l'-l|)\to0$ on $[0,1]$. For the gamma kernel $\int|k-1|\le h^2$ and it adds at most $C_GK_nh$. The noise has variance at most $C_f\{h^3|l'-l|+h\mathbf 1_{|l'-l|\ge c_G}\}$ and terms of size at most $\varepsilon\sup|k-1|$. By Bernstein's inequality it adds at most $C_G(h^2+h\varepsilon^2)\log^2n\to0$, uniformly over $l,l'$, with summable failure.
>
> If $f$ is uniform, $\mathbb Eg=1=f$, the means of the near and deep parts add up to zero, and only the noise is left.

*Checks.* $\varepsilon^2n=1/h$, $h\varepsilon^2n^2h^4=nh^4=K_nh$, $h\varepsilon^2n^2h^3=K_n$. Numerically (beta, $N=h^{-2}=25,400$, $l\in[10^{-4},0.99]$, and gamma, $l\in[10^{-4},100]$): $\int a_l^2/s(l)\le0.24$, $|\int_0^l(1-k)|\le0.50h^2$, $|a_l|\le0.54\,e^{-|z-l|/2s(l)}$. (For gamma $\int_0^\infty(1-k)=h^2/2$ exactly.) The bias term scales as $K_n s(l)^3h^{-3}\Omega^2/|l'-l|$, so ends $l$ near $0$ or $1$ are easier, not harder.

### 2. (E4)

Theorem 1 with $nh^3\to\infty$ and Theorem 2 allow $h=1/\log\log n$. Then $1/h$ is not a power of $n$, and a deviation $(nh)^{-1/2}$ is not excluded almost surely by the exponent $c/h$. OR (3.1) has a second term for exactly this. The conclusion $\|g-f\|_2^2\le C(h^2+\frac1{nh})$ is still true, because $h^2$ then dominates.

**Replace** (E4) and the sentence after it by:

> * (E4) *Bousquet.* The envelope is $\sup_z\|K_\cdot(z)\|_{L^2(S)}\le C/h$ by (K3), as $s\ge h^2$, and the variance is at most $C\sup f$ by Schur's test. For a deviation $t$ with $t^2=\frac{\eta}{nh}+D\frac{\log n}n$ the exponent is at least $c_{f,\eta}\min(D\log n,\sqrt{nh})$. So for every fixed interval $S$ and $\eta>0$, almost surely for large $n$,
> $$\|g-\mathbb Eg\|_{2,S}^2\le\frac C{nh}\Bigl\{\int_S\frac f\sigma+\eta\Bigr\}+C_f\frac{\log n}n .$$
> If $h\log n\to0$ the last term is absorbed by $\eta$.
>
> So $\|g-f\|_2^2\le C_f(h^2+\frac1{nh})$ almost surely for large $n$: if $h\le1/\log n$ then $\frac{\log n}n\le\frac1{nh}$, and otherwise $\frac{\log n}n\le h^2$.

In section 4 add after "as in Lemma 11 above": "The term $\frac{\log n}n$ in (E4) adds at most $C\sqrt{n\log n}=o(n^{2/3})$ bins." In section 3 nothing changes ($nh^3$ bounded, or $h\le n^{-\delta}$). *Checks:* $nt^2/U\mathbb E\ge cnth\ge c\sqrt{nh}$, $nt/U=cnth$, $nt^2/\sup f\ge cD\log n$. The envelope $C/h$ is attained at the ends.

### 3. (K3)

The statement is true. The sketch gives no bound near the ends, where the integrand is not smooth on the scale of the lattice. "Up to tails" for $\sup_y$ is not needed. There is an exact formula.

**Replace** the (K3) part of the proofs by:

> (K3): let $N=h^{-2}$ and $p_N(u;z)=\binom Nuz^u(1-z)^{N-u}$ for real $u$, so $\int_IK_y(z)dy=\frac{N+1}N\int_0^Np_N(u;z)du$. From $\partial_zp_N(u;z)=N\{p_{N-1}(u-1;z)-p_{N-1}(u;z)\}$
> $$\partial_z\int_0^Np_N(u;z)du=N\int_{-1}^0p_{N-1}(u;z)du-N\int_{N-1}^Np_{N-1}(u;z)du .$$
> $Np_{N-1}(v-1;\cdot)$ is the density of Beta$(v,N+1-v)$. The integral is $0$ at $z=0$. So with $V$ uniform on $(0,1)$ and $B$ of law Beta$(V,N+1-V)$ given $V$
> $$\int_IK_y(z)dy=(1+h^2)\bigl\{1-\Pr(B>z)-\Pr(B>1-z)\bigr\},\qquad\Pr(B>z)\le(1-z)^N\le e^{-z/h^2},$$
> as $B$ is stochastically below Beta$(1,N)$. For the gamma kernel, in the same way, $\int_IK_y(z)dy=1-\Pr(\Gamma>z)$, where $\Gamma$ has shape $V$ and scale $h^2$, and $\Pr(\Gamma>z)\le e^{-z/h^2}$. The second bound follows from $\sup_yK_y(z)\le C/s(z)$ (Stirling).

and the last sentence of the statement by "Also $|\int_IK_y(z)dy-1|\le C(h^2+e^{-z/h^2}+e^{-(1-z)/h^2})$ for the beta kernel and $\le e^{-z/h^2}$ for the gamma kernel."

*Checks.* Against quadrature at 45 values of $z\in[10^{-7},0.999]$, $N=7.3,\,100,\,412.7,\,10^4$: difference below $2\cdot10^{-11}$, both kernels, also for non-integer $N$. $s(z)\int K_y(z)^2dy\le0.69$ (beta), $0.52$ (gamma). The bound in the note is true but weaker, and it is what causes the logarithm in issue 1.

### 4. Section 4: (P) and (D) on interior intervals only

**This is legitimate.** In A only Lemma 8(a) uses (P) near the ends. Lemma 1 needs $\|g-f\|_{L^2(I)}\to0$. Lemmas 2 to 5, Proposition 6, Corollary 7, Lemma 8(b), section 6 and section 7 compare between knots inside $V_0$. OR, Theorem 3, does the same on the line, with A, Lemma 8(a), on the rest of $[-R,R]$ and shells beyond. Here Lemma 8(a) is not available up to the ends and is replaced by PT (1), (2), which do not use (P). That works, since $\int_I f/\sigma<\infty$ and since (E2) controls $V_S$ up to the ends. With this and issue 2 Theorem 1 holds for **every** $h\to0$ with $nh^3\to\infty$ and every nonuniform $f\in H^1[0,1]$. The exponent of the claim in brackets, $nh^4\to\infty$ for (P) on all of $[0,1]$, is right when $f(0)>0$ or $f(1)>0$: $\int_Is^{-3}dy\asymp h^{-4}$.

**Replace** "There $(\mathbb Eg)'\to f'$ ... which is (E1), (E3)." by:

> *Bias.* $r_n=|(\mathbb Eg)'-f'|$ is deterministic and tends to zero in $L^2(V_0)$ by (E2). *Noise.* Let $\nu=g'-(\mathbb Eg)'$ and $V_0$ be slightly enlarged. By (K5) with $j=1,2$, $\mathbb E\nu(y)^2+h^2\mathbb E\nu'(y)^2\le C_G/(nh^3)$ on $V_0$. So $\mathbb E\int_{V_0}\sup_{|y'-y|\le h}\nu(y')^2dy\le C_G/(nh^3)\to0$, and $h\ge n^{-1/3}$ for large $n$. One observation changes $\int_{V_0}\min(1,\sup_{|y'-y|\le n^{-1/3}}|\nu(y')|)dy$ by at most $C_G/(nh)$, so McDiarmid's inequality gives $\exp(-c_Gt^2nh^2)$. For $\|\nu\|_{L^2(V_0)}$ Bousquet's inequality has variance at most $C_Gh^{-2}$ and envelope at most $C_Gh^{-3/2}$, so deviations by a fixed $t$ have probability at most $\exp\{-c_{G,t}\min(nh^2,nh^{3/2})\}$. All this is summable, as in A, section 8. This is (P) and (D) on $V_0$, almost surely. A, Lemma 1, needs $\|g-f\|_{L^2(I)}\to0$ almost surely, which is (E1), (E4). A, Lemma 8(a), is not used.

### 5. Remark 1

The proof also uses: $\int_I\partial_yK_y\,dz=0$ and $\partial_y\mathbb EZ_y$ bounded by one and equal to $1+o(1)$ (E2, (3.4)); $\int f/\sigma<\infty$ (energy, E3, Lemma 11); $\int\sigma^2f'^2<\infty$; width at least $h^2$, for an envelope that is a negative power of $n$; for the tail $\sigma(x)=o(x/h)$ with exponentially small mass outside the enlarged shell, and tail bounds for $f$ that follow from $\sigma=\sqrt x$. *Example:* $\sigma(x)=x$ near $0$ with $f(0)>0$ has $\int f/\sigma=\infty$. Then the pilot's energy is of order $\frac1{nh}\log\frac1h$ and Lemma 5 fails as stated.

**Replace** Remark 1 by:

> 1. *Other kernels of this kind.* The local part uses only (K5), so at interior points the density of bins is $\sqrt{n/h}\sqrt{f/\sigma}\,\Phi(nh^3\sigma^3f'^2/f)$ for every such family with local standard deviation $h\sigma$. For the whole count one also needs (K1) to (K4) with $s=h\sigma+h^2$, $\partial_y\mathbb EZ_y=1+O(h^2)$ with $\partial_y\mathbb EZ_y\le1$, $\int f/\sigma<\infty$ and $\int\sigma^2f'^2<\infty$. On an unbounded interval I expect the condition $\int\sqrt{f/\sigma}<\infty$. It is proved here for $\sigma=\sqrt x$ only.

### 6. Section 5, far ends in Lemma 6

True, but the noise must be controlled for all $l$ up to $\infty$ and $\max X_i$ need not be polynomial in $n$. **Replace** "the noise of the near part has variance at most $C_f\sqrt l$, against the length $|l-l'|\ge cl$" by:

> the noise of the near part, with supremum over an interval of length $h$, has $p$-th moment at most $C_p(1+l)^{p/4}$, against the length $|l-l'|\ge cl$. For $l\in[2^k,2^{k+1})$ there are at most $2^k/h+1$ such intervals. So the part exceeds $\eta$ in the loss somewhere there with probability at most $C_{p,\eta}h^{p/2-1}2^{k(1-p/4)}$. Sum over $k$ and take $p$ large: this is summable in $n$, since $h\le Cn^{-1/3}$

*Check:* the event is $\zeta^2\ge c\eta2^k/h$, and $(2^{k/2}h/2^k)^{p/2}\cdot2^k/h=h^{p/2-1}2^{k(1-p/4)}$. The bias bound $CKl^{3/2}\int_{{\rm near}\,l}f'^2/l$ is right, and $\sqrt l\le l$ for $l\ge1$ gives $\int xf'^2$.

### 7. Theorem 2(b)

**Replace** "No condition on the tail." by "No monotonicity is needed." ($\int xf'^2<\infty$ stays. It is used in the energy bound and for far ends when $nh^3$ is bounded, and for $\|g-f\|_2\to0$ when $nh^3\to\infty$. It does not follow from (1.2) and monotonicity: a steep step of width $w$ at $r$ gives $rf(r)^2/w$.)

### 8. (E1), (E2)

(E1) holds with the sign as written. **Delete** "up to sign". Plain Schur gives $Ch^2\|\sigma\|_\infty^2\|f'\|^2$, which is useless on the half-line. **Replace** "By Schur's test" by:

> With $k(y,z)$ the weight, also $\int s(y)|k(y,z)|dy\le Cs(z)^2$. So by Cauchy and Schwarz $|\mathbb Eg-f|^2(y)\le Cs(y)\int|k(y,z)|f'(z)^2dz$, and integration over $y$ gives

(Numerically $\int|k|dy\le0.79\,s(z)$ and $\int s|k|dy\le0.79\,s(z)^2$, both kernels, $N=30,400,10^4$, $z\in[10^{-6},\frac12]$.)

(E2): signs are right. $\int(-\partial_yF_y)dz=\partial_y\mathbb EZ_y=(1+2h^2)^{-1}$ (beta), $1$ (gamma). $\int(-\partial_yF_y)dy\le1$. **Add** at the end of (E2):

> (The map $f'\mapsto(\mathbb Eg)'$ is a contraction of $L^2$ by Schur's test, so it is enough to take $f'$ continuous with compact support. The weight has mass $1+O(h^2)$ in $z$, and mass at most $C\delta^{-1}s(y)$ at $|z-y|>\delta$, because the score $\partial_y\log K_y(Z_y)$ has standard deviation at most $C/s(y)$. So convergence is uniform on compact sets, and far out the $L^2$ norm is small by the bound with $w_S$.)

### 9. Proposition 7 and (H)

**Replace** "By (K5) $(Z^\circ,\pi^\circ)\Rightarrow$" by "By (K5) with $j=0,1$ the pilot's noise differs from that of the kernel $\varphi_b$, $b=h\sigma(x)$, by a process whose supremum over a window has second moment $O(h)$ in the units of $\pi$, as one sees from its variance and that of its derivative in $y$. So $(Z^\circ,\pi^\circ)\Rightarrow$". **Add** to section 3, first paragraph: "In (H) the kernel is cut at distance $h\log^2n$, because (K5) has only an exponential tail." The scaling is right: $\beta=f\sigma$, $\gamma$ unchanged, $\mu=\gamma\beta^{3/2}$, $s=K\sigma^3f'^2/f$, weight $f\cdot(f\sigma)^{-1/2}=\sqrt{f/\sigma}$. $\sigma$ cancels in the oracle limit.

### 10. Tail in (a)

All estimates are right (below). **Add** after "$P(X>B)=o(B^{-1/2})$": "Also $\int_r^{2r}(f|f'|)^{1/3}\le(rf(r))^{2/3}\le Cr^{-1/3}$ by Hölder, so $\int(f|f'|)^{1/3}<\infty$ and the integral in (1.1) is finite." **Replace** "$Q=C\max$" by "$Q=C_f\max$" (the factor $1+\|f'\|_1$ of OR), and "(3.1) holds with $b_r$: the envelope is $Cb_r^{-1/2}$" by "(3.1) of OR holds with $b_r$ in place of $b$, with its second term $C_DQ\log n/(nr)$: the envelope is $Cb_r^{-1/2}$ and the variance at most $CQ/r$".

### 11. Section 6

$B(\frac34,\frac34)=1.6944$. The finite $h$ numbers $1.628$, $1.669$ are computed correctly. But the standard deviation of the beta kernel is known: $h\bigl[(y+h^2)(1-y+h^2)\bigr]^{1/2}/\{(1+2h^2)(1+3h^2)^{1/2}\}$. With it the prediction is $1.656$ at $h=0.1$ and $1.676$ at $h=0.05$. **Replace** the last sentence before the table by "With the exact standard deviation of the kernel in place of $h\sigma$, which is a heuristic for finite $h$, it is $1.66$ at $h=0.1$ and $1.68$ at $h=0.05$." The table agrees with the csv files. Standard errors are those of a ratio with paired samples (I get 0.063, 0.085, 0.055, 0.057). The four ratios are within 1.7 standard errors of these predictions. The last row has 6 samples.

### 12. Wording

* Table: "$h\sigma(y)(1+o(1))$" holds at fixed interior $y$. Add "in the interior. Near the ends it is of order $s(y)=h\sigma(y)+h^2$."
* Theorem 3: at $b=cn^{-1/5}$ reflection has excess risk at least $cb^3=cn^{-3/5}\gg n^{-2/3}$. So replace "makes a difference of leading order" by "changes the order of the risk at this bandwidth. With $b=o(n^{-2/9})$ reflection has the oracle's risk too."
* "Only the weights change" (top): replace by "Only the weight and the argument of $\Phi$ change."
* Remark 2: add "Near $0$ this needs $\int_0f/x<\infty$, for example $f(0)=0$ with $f\in H^1$, since otherwise the energy of the pilot is not $O(1/(nh))$."
* Remark 3: replace "the bias costs $\int\sigma^2f'^2<\infty$" by "the proof then needs $\int\sigma^2f'^2<\infty$. I do not know if this is necessary."

## What I rederived and found right

* **(K1), (K2), (K4).** Mean $(y+h^2)/(1+2h^2)$ and $y+h^2$, standard deviations of order $s(y)$, log-concavity as both parameters are at least one. For the gamma kernel uniformly in $y$: $s\int K_y^2dz\in[0.28,0.59]$ for $y\in[0,10^4]$.
* **(K5), $j=0,1,2$.** True, with error even $O(h\,b^{-1}e^{-c|z-y|/b})$. Beta, $y\in[0.1,0.9]$, all $z$: with $v=(z-y)/b$ the constants for $e^{-|v|/2}$ are at most $1.2,\,1.9,\,3.0$ at $h=0.1$ to $0.01$. Gamma, $y\in[0.1,10]$, $z\le100$: $1.3,\,2.1,\,3.4$. For $|z-y|\ge h^{3/4}$ factors $\log z$ and powers of $1/h$ are beaten by the density.
* **(E1) to (E3).** Including (E3) near the ends: dominated convergence with $h\int_SK_y(z)^2dy\le C/\sigma(z)$.
* **Section 3.** Energy, (3.4), Lemma 11 (one even has $V_S\le\int_S|f'|+o(1)$, as in LL, by $L^2$ convergence), Lemma 12 ($\int\varphi'^2=1/(4\sqrt\pi)$, $c_J$, uniform $f$ with $\lambda_n\to0$, $(nh)^{7/2}\tau_n\to0$), general sequences. For uniform $f$ and $h$ up to $n^{-\delta}$ all bias terms vanish exactly and the exponents are powers of $n$.
* **Theorem 3.** $\mathbb Eg-f=O(h^2)$ up to the ends, $\int1/\sigma<\infty$, so $h^4+\frac1{nh}=o(n^{-2/3})$ if and only if $nh^3\to\infty$ and $h=o(n^{-1/6})$. The transfer is that of OR. A, Theorem 3(c), applies ($f'$ Lipschitz gives $H^2$), and $n^{-1/5}\gg n^{-2/9}$.
* **Theorem 2(a), tail.** $x^{3/4}\sqrt f\to0$. $V_S\le CQ/r$, $P(S)\le CQ$, $\mathbb E\|\xi\|^2_{2,S}\le CQ/(nb_r)$. Exponents at least $c\sqrt{nQ}\ge cn^{1/16}$, whatever $b_r$ is. $n\sqrt r\sqrt{Q/(nh\sqrt r)}=\sqrt{n/h}\,r^{1/4}\sqrt Q$. $D_n\ge\max(\sqrt{n/h},n^{2/3})$. The sums over shells, the terms with $n^{-7/8}$ ($r\le n^{2/3}$), the tolerance, and $nB^{-1/2}\le\sqrt{n/h}+n^{2/3}$. $B$ serves both regimes of $nh^3$.
* **Theorem 2(b).** Follows from the local lower bound on every $G$ and $\inf\Phi>0$, by subsequences of $nh^3$ on one path.
* **Tails.** $\alpha>\frac12$ against $\alpha>1$.

## Not verified

* LL, A, OR, PT, TS and MC themselves. I used their statements and checked only that the steps quoted do not use a convolution kernel or total pilot mass one.
* The simulation was not rerun. I read the beta pilot in `asym.cpp` and recomputed the table from the csv files. No simulation of the gamma kernel, of the argument of $\Phi$, or of the risk.
* Constants in (K5) were checked numerically for the ranges above only. The proof by Stirling was checked by hand to first order.
* The texts in 1 to 4 and 6 are my own proofs. They need a second reader.
