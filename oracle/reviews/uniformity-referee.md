# Referee report on uniformity.md

Read: [uniformity.md](../notes/uniformity.md) completely, [placement.md](../notes/placement.md) section 2, [sharp-risk-lean.md](../notes/sharp-risk-lean.md) up to Lemma 13, [general-pilots.md](../notes/general-pilots.md), section E of [next-plan.md](../notes/next-plan.md), and the Lean files `Loss.lean`, `CV.lean` and `Spline.lean` in `GeneralPilot` for the quoted selection lemma. I assumed that there is an error, rederived every step by hand and recomputed the constants.

**Verdict.** Theorems 1 to 5 and the examples of section 6 are correct. I found no false statement and no wrong constant that matters. The delicate part, step (iii) of Lemma 3 with the choice of $R$ and $A$, is correct as written.

**The most serious point** is Lemmas 1 and 2. They carry $p$, and so the whole constant in Theorem 1, but they are only sketched. They are also stated in one system of units, while Theorem 2 uses them in another. Section 2 below gives a version for both. This is a repair of the text. No constant or exponent changes.

**The result is stronger than stated.** The same proof gives failure on Lipschitz classes. It also gives a better order than $\delta^2$ for every $C^2$ density with a critical point $x_0\in(0,1)$, $f_0(x_0)>0$. See section 7.

## 1. Verdicts

| Part | Verdict | Remark |
|---|---|---|
| Setting and (1) | Correct | $nd^3=1$, variance $f(x)\lvert u\rvert$, jumps $1/T$ |
| Lemma 1 | Correct with a repair | Sketch is right. Details in 2.1 |
| Lemma 2 | Correct with a repair | Sketch is right. Ottaviani needs $A^2\ge32S$. Details in 2.2 |
| (2), (3), the bump, the densities | Correct | Section 3 |
| $f_\sigma$ in the $\delta$-ball, full norm | Correct | Section 3 |
| Reduction to a mean, (4) | Correct | Section 3 |
| Lemma 3, part 1 | Correct | $1.6330>1.5329$ |
| Lemma 3, part 2 (i), (ii), (iii) | Correct | Section 4 |
| Choice of $R$ and $A$, (5), (6) | Correct | Section 4.4 |
| Likelihood ratio and end of proof | Correct | Section 5 |
| Theorem 1 and its corollary | Correct | A convention for the uniform density is missing (P1) |
| Theorem 2 | Correct with a repair | Lemmas 1 and 2 are needed in the units $\ell$, $\lambda\ell$. Section 6 |
| Theorem 3, both parts | Correct | Section 6 |
| Theorem 4 | Correct | One line on $W$ is missing. Section 6 |
| (7), (8) | Correct | The triangle inequality is used in the right direction |
| Theorem 5, parts 1 to 4, and the corollary | Correct | The use of `cv_risk` is justified (P5) |
| Section 6, $\{f_k\}$ | Correct | |
| Section 6, equivalence for (A) | Correct | It can be shortened (P4) |
| Section 6, $\{g_k\}$ and the test | Correct | |
| Section 6, uniform integrability | Correct | |
| Section 7, numbers | Correct up to rounding | P6 |

## 2. Lemmas 1 and 2 in full

Both lemmas should be stated for general units. Fix $\kappa>0$ and let $\ell$ satisfy $n\kappa^2\ell^3=1$. Put
$$
Z(u)=\frac{(P_n-F)[x,x+u\ell)}{\kappa\ell^2}.
$$
Theorem 1 has $\kappa=1$, $\ell=d$. Theorem 2 has $\kappa=\lambda$, $\ell=\lambda^{-2/3}d$. The jumps are $1/(n\kappa\ell^2)=\kappa\ell$. An interval of local length $a$ and mass $q$ has variance $q(1-q)/(n\kappa^2\ell^4)=q(1-q)/\ell$, which is about $f(x)a$. The constants below do not depend on $\kappa$. Only $n_0$ does.

### 2.1 Lemma 1

What is missing: the covariances, the Lindeberg condition, the form of the moment bound, the two sides of $x$, and the fact that $p$ is fixed before the contradiction starts.

*Repair.* Fix $\Gamma,\mathrm{lo},R,\varepsilon,h$ with $\int h'^2<\infty$. Put $c_{\max}=1+\sqrt\Gamma$ and
$$
p=\tfrac12\exp\Bigl(-\frac{\int h'^2}{2\,\mathrm{lo}}\Bigr)\,P\bigl(\sup_{|u|\le R}\sqrt{c_{\max}}\,|W(u)|<\varepsilon\bigr).
$$
Suppose that $n_k\to\infty$, $f_k$, $x_k$ satisfy the hypotheses and the event has probability below $p$ for each $k$.

1. $\sup f_k\le c_{\max}$, because $f_k=1$ somewhere. So $f_k(x_k)\to c\in[\mathrm{lo},c_{\max}]$ along a subsequence. On the window $|f_k-f_k(x_k)|\le\sqrt{\Gamma R\ell}\to0$.
2. *Finite dimensions.* For disjoint intervals $I_1,\dots,I_r$ of the window with masses $q_i$ the covariances of the increments are $(q_i\mathbf 1_{i=j}-q_iq_j)/\ell\to c|I_i|\mathbf 1_{i=j}$. The summands are at most $C\kappa\ell\to0$. So Lindeberg's theorem for triangular arrays gives the Gaussian limit. This includes intervals on both sides of $x$.
3. *Tightness.* For disjoint intervals with counts $N_1,N_2$ a direct calculation gives
$$
\mathbb E(N_1-nq_1)^2(N_2-nq_2)^2\le3nq_1q_2+3n^2q_1q_2\le6n^2q_1q_2 .
$$
With $q_i\le c_{\max}\ell|I_i|$ and division by $(n\kappa\ell^2)^4$, the bound is $6c_{\max}^2|I_1||I_2|\le6c_{\max}^2|I_1\cup I_2|^2$, since $n^2\kappa^4\ell^6=1$. This is Billingsley's criterion for the process $Z(u)-Z(-R)$ on $[-R,R]$. (Take right limits at jumps. This does not change the supremum.)
4. The limit is $\sqrt c\,W$ and is continuous. So convergence in the Skorokhod space gives $\liminf P(\sup|Z-h|\le\varepsilon)\ge P(\sup|\sqrt cW-h|<\varepsilon)$. By the Cameron-Martin formula and symmetry (that is $\cosh\ge1$) the right side is at least $\exp(-\int h'^2/(2c))\,P(\sup\sqrt c|W|<\varepsilon)\ge2p$. This contradicts the choice of the sequence.

The small ball probability on an interval of length $2R$ is at least $e^{-CR}$ for $R\ge1$, with $C$ depending on $c_{\max}$ and $\varepsilon$. For a general continuous $h$ take a smooth $\tilde h$ with $\tilde h(0)=0$, $\|h-\tilde h\|_\infty\le\varepsilon/2$ and use the lemma with $\varepsilon/2$. $\square$

### 2.2 Lemma 2

What is missing: the constant in the comparison with the Poisson process, the condition $A^2\ge32S$ in Ottaviani's inequality, and the threshold on each dyadic block.

*Repair.* Treat $u>0$. The other side is the same.

1. *Poisson comparison.* Let $q$ be the mass of the window and $\Pi$ a Poisson process with intensity $nf$. The density of the sample in the window with respect to $\Pi$ is a function of the count $k$ only. It is
$$
\frac{P(\mathrm{Poi}(n(1-q))=n-k)}{P(\mathrm{Poi}(n)=n)}\le\frac{(2en(1-q))^{-1/2}}{(2\pi n)^{-1/2}e^{-1/(12n)}}\le1.09\sqrt{\frac{\pi}{e(1-q)}}.
$$
For $q\le\frac14$ this is at most $1.36$, so the constant $2$ is correct. (The window on one side has $q\le S\cdot u\ell\le\frac14$.)
2. *Thresholds.* Consider $0\le u\le1/(4S\ell)$. Let $B_0=[0,1]$ and $B_i=[2^{i-1},2^i]$. On $B_i$, $(1+u)^{3/4}\ge2^{3(i-1)/4}$. Put $t_i=\frac A4\,2^{3i/4}$. Then $2t_i\le A(1+u)^{3/4}$ on $B_i$. So it is enough to bound $P(\sup_{u\le2^i}|Z|>2t_i)$ for the Poisson version. In the last block stop at $1/(4S\ell)$.
3. *Ottaviani.* The increments are independent. If $\sup_{u\le2^i}P(|Z(2^i)-Z(u)|>t_i)\le\frac12$, then $P(\sup|Z|>2t_i)\le2P(|Z(2^i)|>t_i)$. By Chebyshev the condition holds if $S2^i/t_i^2\le16S/A^2\le\frac12$, that is $A^2\ge32S$. For $1\le A^2<32S$ the lemma is trivial if $C\ge e^{32cS}$.
4. *Bernstein.* $P(|Z(2^i)|>t_i)\le2\exp\bigl(-t_i^2/(2S2^i+\frac23t_i\kappa\ell)\bigr)$. Since $2^i\le1/(2S\ell)$, $t_i\kappa\ell\le C_SA\kappa\ell^{1/4}\le1$ for $n\ge n_0(A,S,\kappa)$. So the exponent is at least $\frac{A^2}{32(S+1)}2^{i/2}$. The sum over $i\ge0$ is at most $Ce^{-cA^2}$ for $A\ge1$.
5. *Far range.* For $u>1/(4S\ell)$ the event forces $\sup|F_n-F|\ge\frac12\kappa\ell^2A(4S\ell)^{-3/4}$. The Dvoretzky-Kiefer-Wolfowitz inequality gives at most $2\exp(-c_SA^2n\kappa^2\ell^{5/2})=2\exp(-c_SA^2\ell^{-1/2})$. For $\kappa=1$ this is the factor $n^{1/6}$ of the note. $\square$

Neither $x$ nor $f$ enters except through $S$. So the lemma is uniform as claimed.

## 3. The construction in Theorem 1

* *Egorov.* First choose $\lambda_0,\Lambda,\mathrm{lo}$ so that $\{\lambda_0\le|f_0'|\le\Lambda,\ f_0\ge\mathrm{lo}\}$ has positive measure. This is possible because $f_0'=0$ almost everywhere on $\{f_0=0\}$. Then $\tau$ is fixed. The sets where (3) holds with $\rho=\frac1k$ increase to a set of full measure. So $K$ and $\rho$ exist.
* *The bump.* $\int\varphi=0$, $\|\varphi\|^2=\frac23A_0^2$, $\int\varphi'^2=8A_0^2$, $0\le\Phi\le\frac{A_0}2$. All are right.
* *The points.* Among the intervals that meet $K$ take every second one. Between two of them lies a full interval, so the distances are at least $Dd$. Also $M\le\frac1{Dd}+1$.
* *The ball.* $\int(f_\sigma'-f_0')^2=8A_0^2Md\le\frac{\delta^2}2+8A_0^2d$ and $\|f_\sigma-f_0\|_2^2=\frac23A_0^2Md^3\le Cd^2$. The bumps are disjoint, so these are identities up to the bound for $M$. The full norm is below $\delta$ for $n\ge n_0(\delta)$. **The claim is correct.**
* *Positivity.* $f_0$ is continuous, $f_0(x_j)\ge\mathrm{lo}$ and the bumps have height $A_0d$. Zeros of $f_0$ elsewhere do no harm, since $f_\sigma=f_0$ there.
* *Reduction.* $\max a_\sigma/b_\sigma\ge\sum a_\sigma/\sum b_\sigma$ for $b_\sigma>0$. The denominators are at most $(2\int f_0'^2+4)n^{-2/3}$. The constant depends on $f_0$ only. $L_*(f_\sigma)$ is computed at the same $f_\sigma$ as the loss, so the change of the oracle's risk by the bumps is indeed included.
* *Order of the choices.* $\mathrm{lo},\lambda_0,\Lambda,K,\rho$, then $A_0,\varepsilon$, then $R,A,p$, then $\delta$ and $D$, then $n_0$. The densities depend on $R$ through $D$, but the constants in Lemmas 1 and 2 depend on $\int f_\sigma'^2\le2\int f_0'^2+2$ and on $\sup f_\sigma$ only. So there is no circle.

## 4. Lemma 3

### 4.1 Constants

| Quantity | Exact or recomputed | Used in the note |
|---|---|---|
| $\nu_+$, $\nu_-$ | $0.51640$, $0.81650$ | $0.5164$, $0.8165$ |
| Part 1, left and right side over $A_0$ | $1.63299$, $1.53289$ | $>1.63$, $<1.54$ |
| Norm of the part of $f_0$, over $\lvert\lambda\rvert$ | $1.1411+0.1112=1.2523$ | $\le2$ |
| Norm of the noise error, over $\varepsilon$ | $2\sqrt2=2.83$ | $\le4$ |
| $\|P\varphi\|^2$ for $s=1$, over $A_0^2$ | at least $\frac{2}{4\cdot1.25}=\frac25$ | $\frac25$ |
| Gain on $U_j$, over $A_0^2$ | $\frac1{10}\cdot0.56640+\frac1{400}=0.0591$ | $0.056$ |
| Loss from one short piece, over $A_0^2$ | $32/160^2=\frac1{800}$ | $\frac1{800}$ |
| Total | at least $0.0535$ | $0.05$ |

All constants are right. A direct numerical test (800 cases, margins and signs of the errors at random, extreme margins included, an oscillating remainder of size $\frac{|\lambda|}{32}|u|$) gave new root losses of at most $0.520A_0$ and $0.825A_0$. The bounds are $0.566A_0$ and $0.866A_0$.

### 4.2 Steps (i) and (ii)

*(i) Correct.* The bins have length at least one, because $a_j\le0$ and $b_j\ge2$. The window $U_j$ is inside the range of (a). $\Delta_IZ_j$ is centred with $F_0$. So the height is the mean of $f_0$ plus $\Delta_IZ_j/|I|$, with no term from $\sigma$. This is what the note uses. For $s=-1$, $\Phi$ vanishes at both ends of $U_j$.

*(ii) Correct.* $\mathcal P^*$ contains all knots of $\mathcal P$ outside the interiors of the $U_j$. So a piece with both ends in $\mathcal P$ has no knot of $\mathcal P$ inside. This is the only place where empirical heights are used: the charge of the old bin is equal to the charge of the new one. The note should say this here, since it is the reason why Theorem 3.2 is no contradiction.

### 4.3 Step (iii)

I tried the following objections. None succeeds.

* *Pieces with two cuts.* If the ends belong to two windows, the length is at least $D-2.5>R$. So the piece is long. It is assigned once.
* *A short piece whose other end is a knot of $\mathcal P$.* It is within $R+\frac18$ of $x_j$ on the left and $R+2+\frac18$ on the right. This is inside the range of (a). The nearest other bumps end before $-D+2\le-4R-6$ and begin after $4R+8$. So $\Phi_\sigma$ has no increment, and the charge with respect to $f_\sigma$ is at most $(2\varepsilon)^2/a$.
* *Length of a cut piece.* With no knot in $[-\frac14,0]$ the piece to the left of $-\frac18$ has length more than $\frac18$. The same holds on the right.
* *$H$ constant on $I$.* Each piece with a cut lies in one bin of $\mathcal P$. The old loss on $I$ is at least the bias of $I$ for $f_\sigma$. Bumps inside $I$ that do not belong to $J$ are part of $f_\sigma$ on both sides of the comparison.
* *Decrease of the bias.* The bias is superadditive, and cutting $Q$ in two equal halves saves exactly $\frac{a'}4(M_1-M_2)^2$. The three contributions are $\ge\frac{\lambda_0a'}2$, $\le\frac{\lambda_0a'}8$ and $\le\frac{4A_0}{a'}\le\frac{\lambda_0a'}8$. So $|M_1-M_2|\ge\frac{\lambda_0a'}4$, and the decrease is $\frac{\lambda_0^2a'^3}{64}$. The condition $a'\ge R$ holds in the case $a'=\frac{\rho T}4$ for large $n$.
* *Use of (3).* If $a\le\frac{\rho T}2$, all points of $I$ are within $(a+3)d\le\rho$ of $x_j\in K$ for large $n$. If $a>\frac{\rho T}2$, this holds for $Q$.
* *Charges.* One end of each new bin is within $a+3$ of $x_j$, and so is the other. (b) at $j$ applies because $j\in J$. In the case $a'=a$ the total is at most $\frac4a\bigl(2A(4+a)^{3/4}+A_0\bigr)^2\le C(A+A_0)^2a^{1/2}$. In the case $a'<a$ the three bins have length at least $\frac{\rho T}8$ and the total is of order $T^{1/2}$, against $T^3$ for the bias.
* *Changes interact.* The pieces are disjoint, and badness is a property of $H$ on $[0,2]$ of each window. Nothing is counted twice.

### 4.4 The choice of $R$ and $A$ in (5)

$P_\sigma(\text{a})\ge2p$ with $p=c_1e^{-C_1R}$. Here $h=(1-\sigma_j)\Phi$, so $\int h'^2\le\frac83A_0^2$ does not depend on $R$. The failure of (b) has probability at most $Ce^{-c(A-A_0)^2}$. For $A\ge2A_0$ this is at most $Ce^{-cA^2/4}$. It is at most $p$ if $\frac c4A^2\ge C_1R+\log(C/c_1)$. So $A^2=C_2R$ works for all $R\ge1$, with $C_2$ depending on $A_0$, $c$, $C$, $c_1$ and $C_1$ only. Then the left side of (5) is at most $C'R$, with $C'$ independent of $R$, and the right side is $\lambda_0^2R^{5/2}/64$. (5) holds for large $R$, and then for all $a\ge R$. **The choice is correct and not circular.** Write the lower bound $A\ge2A_0$ in the text.

## 5. The event under both laws and the likelihood ratio

* $G_j$ depends on the sample and on $f_0$, not on $\sigma$. Under $f_\sigma$, $Z_j=Z^\sigma+\Phi_\sigma$. On the range of (a) this turns the event into $|Z^\sigma-(1-\sigma_j)\Phi|\le\varepsilon$. So (6) holds under both laws. In fact $|\Phi_\sigma|\le\frac{A_0}2$ everywhere.
* Badness for $s$ at $j$ is defined with $f_0+sd\varphi_j$ on the window. It does not depend on the other signs. So for fixed other signs the mean over $\sigma_j$ is $\frac12[P_+(G_j\cap B_+)+P_-(G_j\cap B_-)]\ge\frac12\int_{G_j}\min(dP_+,dP_-)$ because $B_+\cup B_-$ is everything.
* $f_+=f_-$ outside the bump and both are at least $\frac{\mathrm{lo}}2$ on it. So the laws are mutually absolutely continuous, and $\mathbb E_+\ell^2=(1+\int(f_--f_+)^2/f_+)^n\le e^\theta$ with $\theta=\frac{16A_0^2}{3\,\mathrm{lo}}$. Here $n\cdot4d^2\cdot d\|\varphi\|^2=4\cdot\frac23A_0^2$.
* $P_-(G_j)=\mathbb E_+[\ell\mathbf 1_{G_j}]\ge p$, the truncation costs at most $\frac p2$, and $\min(1,\ell)\ge\ell/k$ on $\ell\le k$ since $k\ge1$. The result $\frac{p^2}{4e^\theta}$ is right.
* Lemma 3 gives a gain that is at least zero for every sample, also if no $G_j$ holds. So taking expectations is allowed.
* Outside randomness: condition on it in (4), which is linear, and not in the supremum.

## 6. Theorems 2 to 5 and section 6

**Theorem 2: correct with a repair.** The rescaling is right: $n(\lambda\ell)^2\ell=n\lambda^2\ell^3=1$, and the slope of $f_1$ in local units is $\pm1$. The gap is that Lemmas 1 and 2 are stated for the unit $d$ and heights $d$. They are needed for $\ell$ and $\lambda\ell$. The jumps are then $\lambda\ell$, and the range of $u$ is $1/\ell$. Section 2 above covers this with $\kappa=\lambda$. The constants do not depend on $\kappa$, so they do not depend on $\delta$. Only $n_0$ depends on $\delta$, which a limit inferior allows. The other checks:

* The middle halves of the quarters have distance $\frac{|I|}{16}$ from the kinks. So (3) holds with $\rho=\frac{|I|}{16}$ and no remainder.
* In the long pieces $\rho T$ becomes $\rho/\ell\to\infty$.
* $\|\psi\|_{H^1}\le\lambda\sqrt{2|I|}\le\frac\delta2$, and the bumps add at most $\frac\delta{\sqrt8}+o(1)$. The sum is below $\delta$.
* Positivity needs $\lambda|I|/4\le\frac12f_0|_I$. This is a condition on $c_1$ for $\delta\le1$. For $\delta>1$ use the unit ball.
* $c_0$ is used for the value of $f_0$ on $I$ and for the constant in the theorem. Rename one.

**Theorem 3: correct.** $\hat g-f=(I-Q_b)(f_0-f)+Q_b(P_n-f)$. The first part has norm at most $b\delta$ and the second has mean square at most $\frac2{nb}$ for $b\le1$. With $b=\delta^{-2/3}d$ the sum is $3\delta^{2/3}n^{-2/3}$. The ball satisfies the hypothesis of Theorem 4 because $\sup f\ge\sup f_0-\sqrt2\,\delta$ and $\int f'^2\le2\int f_0'^2+2\delta^2$. In part 1 the rule is a histogram with empirical heights, since the infimum in the definition of a fit runs over such histograms only. In part 2, $f_0$ is replaced by its cell means, so $\hat s$ is a step function with about $n+1/b$ steps. Its heights are free and can be negative.

**(7) and (8): correct.** For every histogram $H$,
$$
\|\hat H-f\|\le\|\hat H-\hat g\|+\|\hat g-f\|\le\|H-\hat g\|+\sqrt{\tau_n}+\|\hat g-f\|\le\|H-f\|+2\|\hat g-f\|+\sqrt{\tau_n}.
$$
Take the infimum over $H$. The oracle is the comparison, and the direction is right.

**Theorem 4: correct.** Three details to add.

* *The sum of the jumps.* The first and last cell means differ from $1$ and $\sup f$ by at most $\sqrt{2\Gamma d}$. So $\sum|\Delta_i|\ge\eta-2\sqrt{2\Gamma d}\ge\frac\eta2$ for $n\ge n_0(\Gamma,\eta)$.
* *The choice of $W$.* At least $\frac q{8d}-2$ pairs exist, and their spans are disjoint in $[0,1]$. At most $\frac1{Wd}$ of them are longer than $Wd$. With $W=\frac{32}q$ at least $\frac{3q}{32d}-2\ge\frac q{16d}$ remain.
* *The event.* Take $x$ at the left end of $J_i$. All cells have the same width $d$, so $J_{i'}$ starts at an integer offset between $4$ and $W$. There are finitely many paths and no shift is needed. Let $h=0$ on $J_i$, $h=4$ from the start of $J_{i'}$ on, linear between, and $\varepsilon=\frac12$. Then $Z$ varies by at most one on both sets and rises by at least three over the gap. $f(x)\ge1$ and the window lies in $[y,z]$, so Lemma 1 applies with $\mathrm{lo}=1$. The minimum of finitely many $p$ depends on $\Gamma$ and $W$ only. So the bound is uniform in $f$ and in the pair.

The event does not depend on the partition, and the losses on different pairs are integrals over disjoint sets. So one may add.

**Theorem 5: correct.** In part 2 the candidate with $b\in[Bd,2Bd]$ is in the menu, since `cvSpline` uses $2^i\le n^{1/3}$ cells. In part 3, $\|I-Q_b\|\le1$ and convergence at every point give uniform convergence on compact sets. The corollary holds, since $f_n$ is uniform for finitely many $n$ only.

**Section 6.**

* *$\{f_k\}$.* The norm $\sqrt2\,\pi\zeta$ is right. The distances are at most $C2^{i-2l}$ and $2^{-i}$, and the sum is at most $C2^{-l}$. (F) and (A) hold and the set is not relatively compact. Correct.
* *Equivalence for (A).* Correct. See P4 for a shorter proof.
* *$\{g_k\}$.* One period of the sine has squared distance $\frac12-\frac3{\pi^2}=0.196$ from linear functions, times the width. So $\mathrm{dist}(g_k,S_{1/k})\ge c\zeta/k$ and (A) fails. The list has $O(\log n)$ entries, and $k>n^{0.4}$ costs $\frac12\zeta^2k^{-2}\le Cn^{-0.8}$. The rule is uniformly sharp. Correct.
* *Uniform integrability.* $f'^2\le2f_0'^2+8A_0^2$ on the union. Correct.

## 7. A simpler headline and a stronger theorem

**7.1 Headline.** Let $\mathcal C^{1,\alpha}(L,\eta)$ be the set of densities with $\|f\|_{C^{1,\alpha}}\le L$ and $\sup f\ge1+\eta$. Let $\mathrm{Lip}(L,\eta)$ be the set of densities with $|f'|\le L$ almost everywhere and $\sup f\ge1+\eta$.

> *One rule is uniformly sharp on every class $\mathcal C^{1,\alpha}(L,\eta)$ with $\alpha,\eta>0$. For every $L>0$ and all small $\eta$, no histogram rule is uniformly sharp on $\mathrm{Lip}(L,\eta)$.*

The same holds with bounded sets of $H^s$, $s>1$, in place of $\mathcal C^{1,\alpha}$. The first half is Theorem 5.3, since these sets are relatively compact in $H^1$ and the condition on $\sup f$ passes to limits. The second half is the proof of Theorem 2. Let $L\le1$. Take $f_0=1$ on $[0,\frac12]$ and add on $[\frac12,1]$ a zigzag with slopes $\pm\frac L2$ and integral zero, as in the note. Then $\sup f_0=1+\frac L{16}$. All changes are on $[0,\frac12]$, and $|f_\sigma'|\le\lambda(1+2A_0)=161\lambda$ there. This is at most $L$ if $\lambda\le\frac L{161}$. So the $f_\sigma$ are in $\mathrm{Lip}(L,\eta)$ for $\eta\le\frac L{16}$. For $L>1$ use $L=1$. This says in classical terms where uniformity stops.

**7.2 A better order in $\delta$ with the same proof.** Let $\mathrm{lo}>0$ and $m(\lambda)=|\{x:f_0(x)\ge\mathrm{lo},\ |f_0'(x)|\le\lambda\}|$.

**Theorem 2'.** *There are $c,\lambda_*>0$ depending on $f_0$ and $\mathrm{lo}$ such that for $\delta\le1$ the excess in Theorem 1 is at least*
$$
c\,\sup_{0<\lambda\le\lambda_*}\lambda^{2/3}\min\bigl\{m(\lambda),\ \delta^2/\lambda^2\bigr\}.
$$

*Proof.*

1. Finitely many components of $\{f_0>\frac{\mathrm{lo}}2\}$ meet $\{f_0\ge\mathrm{lo}\}$, say $N_0$ of them. One of them, $I$, contains a set $E\subset\{|f_0'|\le\lambda\}$ with $|E|=\mu:=\min\{m(\lambda)/N_0,\ \frac{\delta^2}{32\lambda^2}\}$. If $\mu=0$ there is nothing to prove.
2. Split $E$ at its median into $E_1,E_2$, and each $E_i$ at its median into a left and a right half. Let $g_i\ge0$ have derivative $2\lambda$ on the left half of $E_i$, $-2\lambda$ on the right half and zero elsewhere. One of $\pm(g_1-tg_2)$, $\pm(g_2-tg_1)$ with $0<t\le1$ has integral zero. Call it $\psi$ and let $E_i$ be the part with coefficient one. Put $f_1=f_0+\psi$. Then $\|\psi\|_\infty\le\lambda$, so $f_1\ge\frac{\mathrm{lo}}4$ on $I$ if $\lambda_*\le\frac{\mathrm{lo}}4$. Also $\|\psi\|_{H^1}^2\le2\cdot4\lambda^2\mu\le\frac{\delta^2}4$. On $E_i$, $\lambda\le|f_1'|\le3\lambda$.
3. Use units $\ell=\lambda^{-2/3}d$ and $\lambda\ell$. In local units the slopes on $E_i$ are between $1$ and $3$, so $A_0=240$. Egorov's theorem gives (3) for $f_1$ with $\tau=\frac\lambda{32}$ on a compact $K\subset E_i$ with $|K|\ge\frac\mu4$. The number $\rho$ depends on $\lambda$, but it enters only through $n_0$. By section 2 the constants $R$, $A$, $p$ depend on $f_0$ and $\mathrm{lo}$ only.
4. Let $D=\max(4R+8,\,A_0^2)$, a constant. For large $n$ there are $M=\lfloor\mu/(16D\ell)\rfloor$ admissible points. The bumps cost $8A_0^2\lambda^2\ell M\le\frac{A_0^2\lambda^2\mu}{2D}\le\frac{\delta^2}{64}$. So all $f_\sigma$ are in the $\delta$-ball for large $n$.
5. Each bump costs the rule $c/n$. The sum is at least $c\mu\lambda^{2/3}n^{-2/3}$, and the oracle's risk is at most $Cn^{-2/3}$. $\square$

*Consequences.*

* If $\{f_0'=0,\ f_0>0\}$ has positive measure, take $\lambda$ of order $\delta$. The order is $\delta^{2/3}$. An interval where $f_0$ is constant is not needed.
* If $f_0(x_0)>0$ and $|f_0'(x)|\le C|x-x_0|$ near $x_0$, then $m(\lambda)\ge c\lambda$. Take $\lambda$ of order $\delta^{2/3}$. The order is $\delta^{10/9}$. This includes every $C^2$ density with a mode inside $(0,1)$. The mode need not be nondegenerate.
* $\delta^2$ remains as the general bound, for example if $|f_0'|$ is bounded below.

**7.3 What the method cannot give.** (2) needs bumps whose slope is large compared with the local slope. So this proof gives no more than $\delta^2$ where $|f_0'|$ is of order one. The simulation in the note suggests a smaller exponent. With the largest entry in each row, a fit gives the excess $\kappa^{1.24}$ in the range of the table. I have no proof.

## 8. Points of presentation

* **P1.** The uniform density has $L_*=0$. Say in Theorem 1 that it is left out of the supremum, or that the ratio is infinite there. The finite families do not contain it for large $n$.
* **P2.** Say that $C$ in $\mathbb E_\sigma L_*\le Cn^{-2/3}$ depends on $\int f_0'^2$ only.
* **P3.** In (ii) of Lemma 3 say that this is the step where empirical heights are used.
* **P4.** The converse for (A) is easier than written. The menu has only $b\ge d$. Take $n=b_k^{-3}$ exactly. Then $b_k$ is the finest candidate, every candidate has bias at least $\kappa b_k$, and no lower bound for the variance is needed. The lower bound in the note is also true: a hat function gives $K_b(x,x)\ge\frac3{8b}$, and I computed values between $0.634/b$ and $3.465/b$.
* **P5.** `linPilot_error` gets its bound for $f$ from an existence statement (`density_bound`). `errConst` is increasing in the bound for $f$ and in $\int f^2$. So the quantifiers can be exchanged, as the note says. The constants $A=1$, $D_0=4$ for the splines do not depend on $f$.
* **P6.** The table gives $0.015/0.0039=3.85$, and the text says $3.7$. This is a matter of rounding.
* **P7.** The status table and the list of open problems should be changed after 7.2.

## 9. What I did not check

I did not repeat the simulation of the Gaussian model, since the program is not in the repository. I did not check the expectation about a uniform version of `oracle_tendsto`. I used the selection lemma from its Lean statement and proof. I did not compile it. Billingsley's criterion, the Cameron-Martin formula, Ottaviani, Bernstein and Dvoretzky-Kiefer-Wolfowitz are quoted as standard. The new Theorem 2' in 7.2 has no second reader.
