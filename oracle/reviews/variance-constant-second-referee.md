# Second referee report on `variance-constant.md`

*By an AI agent, 26 December 2026. I read the note line by line, with the [first report](variance-constant-referee.md), and rederived by hand what is new since then. I read [variance-general.md](../notes/variance-general.md) = [V], sections 2 to 7, and the Lean statements `stable`, `close_laws`, `gapLaw_plain`, `gapTo_sum`, `smallGap`, `hasNormalLimit`, `noCritical_of_bounded`, `Shape`, `Flats`. One small computation, section 7. Nobody has checked this report. The new arguments in sections 3 and 5 need a reader.*

## 1. Verdict

**The theorem is correct as stated, for $m^+$ and $m^-$.** I found no wrong statement in the main line and no circle in the order of the choices. One step quotes a Lean theorem outside of its statement (Q1). The repair makes the step shorter. The other points are wording.

**Two simplifications.**

* *Step 6, (a) and (b) become a few lines* (section 3). Between two forced knots on the slopes $f$ is $h$ plus **one constant**. So the best histograms there are the same, exactly. No stability, no "almost every sample". And $\Gamma^+-\Gamma^-$ is small by `smallGap` for a second density without flats. No means are compared, and no Rayleigh variable is needed.
* *The knots next to a flat need no logarithms* (section 4). In the construction $\nu=2$ always, and $t_n=n^{-2/15}$ works.

**One extension, proposed here and read by nobody else:** the density can be $C^\infty$ (section 5). This would answer one of the open questions in section 8 of the note.

| Part | Verdict |
|---|---|
| Theorem 1 with the new $\beta$ | Correct |
| Section 3 for $C^1$ shapes | Correct |
| Step 1 for slopes that begin like $t^\nu$ | Correct. Block count, envelope and exponents are right |
| Steps 2, 3, 5 with the bump of mean zero | Correct after two words (Q2, Q3) |
| Step 6, (a) | True. The proof uses `stable` where it does not apply (Q1) |
| Step 6, (b) | Correct as written. A shorter proof in section 3 |
| Step 6, (c), end of the proof | Correct |
| Case $\alpha=0$ of Proposition 4 | Correct, for both counts |
| Section 5 | Correct |

## 2. Points, by severity

**Q1. `stable` is not used as stated.** *Place:* section 4, step 6, (a), "By `stable` each list of contents between these knots that is best for $f$ is then best for $h$". The Lean theorem is about densities on $[0,1]$ and best histograms of the whole sample. Here the problem is on $[r_k,l_{k+1}]$ with forced counts at both ends, and $f$ restricted to it has not mass 1. Also, for the whole of $[0,1]$ it cannot be used, since $f$ is not near $h$ on the flats: the bump has height $n^{-1/2}$.
*Can it be repaired?* Yes, in two ways. The proof of `stable` works for a part between forced knots. Or use the identity in section 3, which is better, since then nothing has to be stable.

*The other half of (a),* that $l_k,r_k$ are the same for $f$ and $h$, is true as written, but "equality in one of their inequalities has probability $0$" needs a reason, since the events have conditions for all $t$ in an interval. The reason: in local units $W$ falls between observations with a slope of order $\sqrt{N}$, and the bounds in the shape property and in the guards have bounded slopes. So for large $n$ each condition has to be tested only at the observations, from both sides, and at the ends of finitely many ranges. Each equality there has probability $0$, because $h$ is strictly monotone. The parts and the blocks must also be cut at the same places for $f$ and $h$. All this disappears in section 3.

**Q2. The energy between $k_0$ and $k_1$.** *Place:* step 3, after the upper bounds, "$\int w'^2$ is larger by at most $2\theta$ than for the two straight lines to the ends". This is true only for the integral outside of $[k_0,k_1]$. The noise between $k_0$ and $k_1$ is part of $Q_T$ and need not be small. *Repair:* write "$\int_{t_0}^{k_0}w'^2+\int_{k_1}^{t_1}w'^2$". (6) speaks about $I_\gamma$ only, so nothing else changes.

**Q3. Where the $o(1)$ in step 5 comes from.** *Place:* "On $I_\gamma$ this is $0$, up to $o(1)$ from $r$". If $D$ begins outside of $S$, its part there adds $\sqrt{n/p_S}\,\int_{D\setminus S}\phi$. This is $o(1)$ by $\lambda_n^{\nu+2}=o(n^{-1/2})$, the same fact as in step 2. *Repair:* "up to $o(1)$ from $r$ and from the part of $D$ outside of $S$". The slopes change by $o(1)$ too, since $|D|\ge\omega\ell$.

**Q4. Small.**

* *Section 3, first bullet of the proof.* $\rho(n)\le n^{-5}$ gives $\rho<\frac1{100n^2}$ only for $n\ge5$. "For large $n$" is enough.
* *Section 1.* "$\int|\beta|\le1$" holds for every $\beta$ with $\int\beta^2=1$ on $[0,1]$, by Cauchy and Schwarz. It is not a condition.
* *Section 5, (c).* The number $\kappa$ in the class may be different on different flats, and $r$ on different slopes. Say this once. Neighbouring slopes have the same constant, because $r$ is continuous. Section 3 below uses this.
* *Section 5, (b).* Say that the rises have the same relative length $\eta_K$. The bounds $2\delta/\eta_K$ and $2\eta_K+\varepsilon_K$ use it.

## 3. Step 6, shorter

**Definition of the knots.** Define the decoupling blocks in step 1 with $h$, and not with $f$: $W^h=N-nF_h$ with the distribution function $F_h$ of $h$, and the units of $h$. Then $l_k$ and $r_k$ are the *same functions of the data in $\mathcal G$* for $f$ and for $h$.

**Lemma A.** *These knots are also forced for $f$, off an event of probability $Cn^{-9}$.*

*Proof.* On a slope of $h$ we have $f=h+\kappa$. For two chains between the same two end knots, with the same counts there, the costs for $f$ and for $h$ differ by the same number. Namely, $\int(H-f)^2-\int(H-h)^2=-2\kappa\int H+\int(f^2-h^2)$, and $\int H$ is given by the two end counts.
[V, Lemma 3] and the split in the proof of [V, Lemma 6] compare only such chains. So both hold for $f$ with the blocks of $h$. [V, Lemma 5] is used for $f$ itself. Its unit differs from the one of $h$ by a factor $1+O(\rho(n))$, and the guards of a block reach twice as far as needed. $\square$

**Lemma B.** *$\Gamma^\pm(f)=\Gamma^\pm(h)$ for each sample.*

*Proof.* $[r_k,l_{k+1}]$ lies in slopes of $h$ that follow each other without a flat between them. $r$ is constant on each and continuous, so $f=h+\kappa$ on the whole interval. The knots at the ends are forced, with their counts. So by the same identity the best histograms are the same. $\square$

So $\Gamma^\pm$ is one function of the data in $\mathcal G$ for all $f\in\mathcal T(g_n,\rho(n))$. The law of these data is the one for $h$ up to $n\rho(n)$ in total variation. This replaces (a).

**Lemma C.** *$\Gamma^+-\Gamma^-=o(\sqrt n)$ in $L^2$.*

*Proof.* Let $h^*=h+c\sum_k\beta\bigl(\frac{x-a_k}{\ell_k}\bigr)$ with a small $c>0$, so one bump of mean zero over each whole flat $S_k=[a_k,a_k+\ell_k]$. This is a shape that is constant on no interval. It equals $h$ on the slopes, and $P(S_k)$ is the same. So the data in $\mathcal G$ have the same law for $h^*$ and $h$, and $l_k,r_k,\Gamma^\pm$ are the same functions of them. By (3) for $h^*$, and since the greatest number between two knots is at least the least one,
$$
0\le\Gamma^+-\Gamma^-\le m^+(h^*)-m^-(h^*)
$$
off an event of probability $O(n^{-9})$. By `smallGap` and `SmallGap.second_moment` the right side is $o(\sqrt n)$ in $L^2$. $\square$

`smallGap` asks for `Shape`, `IsDomain`, `NoCritical` and no flat interval. $h^*$ is bounded with bounded support, so `noCritical_of_bounded` applies. [V, (8)], the Rayleigh limit and `gapTo_sum` are not needed any more. Then (c) as in the note:
$m^-(h)=\Gamma^-+o(\sqrt n)$ and `hasNormalLimit` for the least count of $h$ give the claim for $\Gamma^-$, and Lemma C gives it for $\Gamma^+$.

*What can be dropped:* all of (a) after its first sentence, and all of (b). Weak point 2 of the note is gone.

*A corollary for free.* By Corollary 3, the envelope and Lemma C, $m^+-m^-=o(\sqrt n)$ in $L^2$ along both sequences. So this density has a small gap at the same $n$ at which the variances differ.

**(b) as written is correct.** I checked it separately. $M_k^+(h)/\sqrt{np_k}$ has the Rayleigh limit with its mean, by the envelope in $L^3$. $M_k^-(h)$ has at most three bins that begin in $S_k$, and $o(\sqrt n)$ others. `gapTo_sum` with `GapTo.mean` gives $\mathbb E(m^+-m^-)/\sqrt n\to\sum\sqrt{p_k}\sqrt{\pi/2}$. The two limits of the means cancel in (3), so $\mathbb E(\Gamma^+-\Gamma^-)=o(\sqrt n)$. The difference is not negative and is bounded by $m^+-m^-$ off the rare event, whose square over $n$ is uniformly integrable, since its mean converges to the one of the limit. The Lean statements are used as stated here.

**End of the proof.** Correct. For bounded continuous $\varphi,\psi_k$
$$
\mathbb E\,\varphi(U)\prod_k\psi_k(V_k)=\mathbb E\Bigl[\varphi(U)\prod_k\mathbb E[\psi_k(V_k)\mid\mathcal G]\Bigr],
$$
and by (7) the inner factors are close to the constants $\mathbb E\psi_k(L_\alpha)$. This is all that is needed. $N(S_k)$ is correlated with $\Gamma$ and with $M_k$, but the *conditional limit law* of $V_k$ does not depend on it, as long as $|N(S_k)-np_k|\le n^{2/3}$. So no correlation is left in the scale $\sqrt n$.

*Uniform integrability.* By Lemma B $U$ depends on $f$, $\alpha$ and $\varepsilon$ only through a total variation of at most $n\rho(n)$, and $\Gamma\le n$, so its second moment changes by $O(n^{-2})$. $V_k$ is bounded in $L^3$ by $C(\alpha)$ for $n\ge n(h,\alpha,\varepsilon)$. This is uniform in $\varepsilon$ in the sense of the double limit: take $\varepsilon_j\to0$ and $n_j\ge n(h,\alpha,\varepsilon_j)$ with any $f_j$. The laws converge to $\Lambda_h$, and the squares are uniformly integrable. So $d_2\to0$. As the $f_j$ are arbitrary, the supremum over $f$ is included.

## 4. Step 1 for slopes that begin with $f'=0$

**Checked.** In units $\ell(t)\asymp(nt^{2\nu})^{-1/3}$ the interval $[t_n,2t_n]$ has $(nt_n^{2\nu+3})^{1/3}$ units. With $M\asymp\log^5n$ we get $t_n\asymp n^{-1/(2\nu+3)}(\log n)^{15/(2\nu+3)}$. About $\nu+1$ parts are enough for the factor 2. Each has $\asymp\log^5n$ blocks, and the end zones take $O(\log^{1/3}n)$ of them. So the good intervals of [V] are really good, and $N\ge M^2$ there by [V, (2)].

* *[V, Lemma 7]* with $u=\log^3n$ gives $Ce^{-c(\log n)^{3/2}}$, and for fixed $n$ a factor $\sqrt n$, for one data set. This is how it is used.
* *[V, Lemmas 5 and 6]* are for each $n$ and each density, with absolute constants, and Lemma 5 assumes nothing outside of its interval. So a density that depends on $n$, a bump elsewhere and an end of $[0,1]$ do no harm.
* *The knots are functions of $\mathcal G$.* The guards of an inner block stay in the part. The count $N(\cdot)$ to the left of $\tau_j$ uses $N(S_i)$, which is in $\mathcal G$. The first decoupling block has to be taken, if there are several.
* *Step 2.* $\int_{D\setminus S}\phi=O(\lambda_n^{\nu+2})+O(\rho\lambda_n)$. The exponent is $\frac{\nu+2}{2\nu+3}=\frac12+\frac1{2(2\nu+3)}$. The change of the cost is $\frac{n^2}{\omega\ell}\bigl[O(n^{-1/2})\,o(n^{-1/2})+o(n^{-1})\bigr]=o(n)$.
* *Envelope.* A piece of length $t$ at the flat has variation $\asymp t^{\nu+1}$, and $(nt)^{-1/2}$ is allowed. Both are equal at $t\asymp n^{-1/(2\nu+3)}$. It holds $\sqrt{nt}=n^{(\nu+1)/(2\nu+3)}$ bins. A dyadic interval at $t$ holds at most $C\sqrt{M(t)\,nt}$, and there are $O(\log\log n)$ of them. So $o(\sqrt n)$ in $L^3$.
* *In $S$.* The condition for a piece of length $\vartheta\varepsilon\ell$ is $\alpha\sup|\beta'|\,\vartheta^{3/2}\le1$, up to the $r$ term. So $\vartheta$ depends on $\alpha$ only, and the pieces in the bump hold $C\sqrt{np_S\varepsilon/\vartheta}$ bins.

**Shorter.** There is a power of $n$ to spare: $t_n=n^{-\theta}$ is allowed for every $\frac1{2\nu+4}<\theta<\frac1{2\nu+3}$. The lower bound for $\theta$ is $t_n^{\nu+2}=o(n^{-1/2})$, the upper one is that the number of units tends to infinity like a power of $n$. In the construction every slope begins at a flat with $\nu=2$: $\psi_K'$ is a $\sin^2$, and $\beta'=\frac{24\pi}{\sqrt5}\sin^2(2\pi t)\cos(2\pi t)$. So $t_n=n^{-2/15}$ does for all slopes. There are $\asymp n^{1/45}$ units, the exceptional probability is at most $C\sqrt n\,e^{-cn^{1/90}}$, and the bins outside of $S$ number $O(\sqrt{n\,t_n\,n^{1/45}})=O(n^{4/9})$ up to logarithms. No $\log^5$, $\log^{15}$ and no $\lambda_n$ are needed. This is also the form in which `Zone.zoneCuts` can be used.

## 5. The density can be $C^\infty$ (proposed)

The note says that a $C^\infty$ density is open, since $\lambda_n^{\nu+2}=o(n^{-1/2})$ needs a power. It needs less. What step 1 and step 2 ask of a slope next to a flat is a window on it, of length $w$ at distance $t$, on which $h'$ varies by at most a factor 2, with
$$
(n\,w^3h'(t)^2)^{1/3}\ge\log^5n\qquad\text{and}\qquad\int_0^{t+w}\bigl|h(a-s)-h(a)\bigr|\,ds=o(n^{-1/2}).\tag{A}
$$

**Claim.** (A) holds if $h'$ begins like $E(t)=e^{-\log^2t}$, up to factors whose logarithm has a derivative of order $\frac1t$.

*Proof.* $E$ has all derivatives $0$ at $t=0$. With $\Lambda=\log\frac1t$ its logarithmic derivative is $\frac{2\Lambda}t$, so $w=\frac{t}{8\Lambda}$ is possible. Choose $t=t_n$ with $n\,w^3h'(t)^2=\log^{15}n$. Then $\Lambda\sim\sqrt{\tfrac12\log n}$, and
$$
\int_0^{t+w}|h-h(a)|\,ds\le C\,t^2h'(t)=C\,t^2\,w^{-3/2}\,n^{-1/2}\log^{7.5}n\le C\,n^{-1/2}\,e^{-\Lambda/2}\,\Lambda^{3/2}\log^{7.5}n .
$$
$e^{-\Lambda/2}=e^{-c\sqrt{\log n}}$ beats every power of $\log n$. $\square$

*Envelope.* Cut $[0,t+w]$ into $O(\Lambda\log^5n)$ pieces of length at least $cw\log^{-5}n$. The variation on each is small enough. They hold at most $\sqrt{nt}\,(\log n)^C=o(\sqrt n)$ bins in $L^3$.

*Changes in the construction.* The derivative of a rise is a multiple of $E(s)E(1-s)$, $0<s<1$, in place of $\sin^2$. The bump is $\beta(t)=c\,\sin(2\pi t)\,E(t)E(1-t)$. It is $C^\infty$ on $\mathbb R$ and odd about $\frac12$, so it has mean zero, and $\int_0^{1/2}\beta>0$. In stage $K$ ask that all derivatives of order at most $K$ of each change are at most $2^{-K-3}\eta$. They are $\delta$ or $n_K^{-1/2}$ times numbers that are fixed before. Then $f\in C^\infty[0,1]$.
In section 3 "piecewise analytic up to the ends" becomes "analytic inside of finitely many pieces, with such ends". Lemma 2 uses strict monotonicity only. `Shape` in Lean asks for finitely many convex or concave $C^2$ pieces with $h'\ne0$ and for a limit of $t|h'|/h$ at each end, and both hold.

I checked these places. I did not go through the whole note again for this class. The statement would then contain the smoothness of `SmoothLargeGap`.

## 6. The rest, checked

**Theorem 1.** $\int\sin^6(2\pi t)\,dt=\frac5{16}$, so $\int\beta^2=1$. $\int|\beta|=0.759$. $\beta\in C^1(\mathbb R)$. With knots $0,\frac12$ the bias on $[0,\frac12]$ is $\alpha^2(\frac12-2\beta_0^2)$, so the cost is as in the note. The laws of the two halves, $\mu'=-s$, $s'=-4I$, $\varphi$, $D$, $D'$ and $k$ are right. $D'$ changes its sign exactly once, since $D(0)=D(\infty)=0$ and $k$ is strictly decreasing. Nothing in the proof uses the form of $\beta$ except $\beta_0\ne0$.

**Section 3.**

* *Shapes.* With $C^1$ and finitely many analytic pieces $g'$ has finitely many zeros on the slopes. Two flats never touch, by continuity. Two slopes may touch, at a maximum or minimum.
* *Lemma 2.* The derivative of the loss is $2H(\bar f_{(p,x)}-\bar f_{(x,q)})$, and it needs only that $f$ is continuous at $x$. $\int H^2\le16$, $h\ge\frac1{16n^2}$, height at most $16n$. In a slope $f$ is $g$ plus a constant, so strictly monotone, also if $g'$ has zeros inside. The bins with a breakpoint inside meet at most $2b_g$ pieces. Correct.
* *Contacts at observations, Corollary 3.* As in the first report. $b_{g_n}$ does not depend on $n$, since a bump adds a fixed number of pieces. The two intervals of $I_\gamma$ each lie in one flat of $g_n$. Corollary 3 speaks about best histograms on $[0,1]$. $M_k$ is a count of such a histogram off the rare event, so it applies.

**The bump of mean zero in steps 2 to 5.**

* $P(S_k)$ and the slopes do not change. The factor in $G_S$ gives $n\operatorname{SS}(G)/(nf_S)=\frac{\alpha^2}\varepsilon\operatorname{SS}(\beta(\frac{t-1/2}\varepsilon))$.
* *Step 3.* A bin that contains the bump has bias exactly $\alpha^2$. If only a part of the bump is in a long bin, the loss against (1) is at most $\frac{\alpha^2\varepsilon}{T\varepsilon}=\frac{\alpha^2}T$. (5) and both upper bounds hold.
* *Lemma 5.* Correct, with the sum $\frac C\kappa\cdot C\kappa^2+C\kappa^{-1/2}\cdot C\kappa$.
* *Step 5.* $\sqrt{n/p_S}\int n^{-1/2}G=\frac\alpha{\sqrt\varepsilon}\int\beta(\frac{t-1/2}\varepsilon)dt\le\alpha\sqrt\varepsilon$. The curve $u$ is the chord up to $o(1)$ outside of a bump that lies in one bin.

**The case $\alpha=0$.** Correct, and it does give both limits with one proof. $\tau=0$, $w_*=0$. The chain of one bin has $\mathcal J\le\theta$, so $\int w'^2\le\theta+o_P(1)$. Step 4 is empty. (7) says that *both* counts have the law $L_0$ on a flat, since the tilt excludes free contacts. Step 6 does not use $\alpha$. For Lean the route by `full_count` in section 7 of the note remains the shorter one, since it exists.

**Section 5.**

* *$\psi_K$.* On a rise of length $\eta_Kc$ in a cell of length $c$, $\psi_K'=\frac2{\eta_K}\sin^2$, which gives the growth $c$ and the bound $\frac2{\eta_K}$. $\psi_K-\kappa-x\in[-\ell_K,0]$. $\psi_K'$ is continuous, also at the ends of the cells and next to an older slope. There $h_K'$ has an isolated zero, which a slope may have. So $h_K$, $\tilde h_K$, $g_K$ are shapes. They stay within $\frac38\eta$ of $1$.
* *$f\in\mathcal T(h_K,\rho_K')$.* The next change is the tilt $\delta_K'(\tilde\psi_K-\int\tilde\psi_K)$, by step (b). The bumps in (c) come later and are smaller than $\delta_K'\ell_K'$ if $n_K$ is large. So $|e|\le2\ell_K'\le\rho_K'$. All later changes are constant on the slopes of $h_K$, since they live on flats that lie in flats of $h_K$.
* *$f\in\mathcal T(g_K,\rho_K)$.* The next change is the tilt of stage $K+1$ on the flats of $g_K$, which are the parts of the flats of $\tilde h_K$ beside the bumps. On the slopes of the bumps nothing changes later.
* *Infinitely many later changes* do no harm: ask that change $j$ is at most $2^{-j}$ times the least earlier product $\delta\ell$, in size and in variation. The variation of $\delta\psi$ is at most $\delta$. The conditions are closed.
* *The limit.* $\sum_K3\cdot2^{-K-3}\eta=\frac38\eta$ bounds $|f-1|$ and the sum of all derivatives. $f'(x)\ne0$ only if $x$ is in a slope of some stage. An interval longer than $\frac1K$ meets a slope of $h_K$, and there $f'\ne0$ up to finitely many points. $q\le(1+\eta)\frac38\eta\le\eta$.
* *Normal limits.* The flats of $h_K$, $\tilde h_K$ have probability at most $\frac2K$, and $L_\alpha$ has a third moment. So $\Lambda$ is near a normal law in $d_2$ by the central limit theorem, also if $p$ is not near $1$. The slope probabilities under $h_K$ and $\tilde h_K$ increase to $q$, up to the uniform change of the density. So both limits are as stated, and $v$ cancels in the difference.

**Order of the choices.** No circle. $\varepsilon_K$ depends on $\tilde h_K$ and $\frac1K$ only, $n_K$ on $\varepsilon_K$ and on the products $\delta\ell$ before it, and $\rho_K$ on $n_K$.

## 7. Computation

A new program, not kept. (1) for the sine bump, by dynamic programming over 105 places for the knots, out to distance 300, with 20,000 paths, and $D(a)$ by quadrature.

| $\alpha$ | 0.5 | 1 | 1.25 | 2 | 4 |
|---|---:|---:|---:|---:|---:|
| Note | 0.471 | 0.530 | 0.539 | 0.495 | 0.430 |
| Here | 0.472 | 0.530 | 0.539 | 0.494 | 0.430 |

$D>0$ on the grid as far as the quadrature error of $10^{-5}$ allows, its maximum is $0.1106$ at $a=0.52$, and $D(6)=0$ up to $10^{-5}$.

## 8. What I did not check

* The proofs of [V, Lemmas 3 to 7], of [mean-constant.md](../notes/mean-constant.md), Corollary 4, and of the envelope (1.1). I read the statements and how they are used.
* The Lean proofs. I read statements only and compiled nothing.
* The parts of steps 2 to 5 that the first report covers, beyond one reading.
* The simulations with samples and the numbers for $v$.
* The $C^\infty$ version beyond section 5.

## 9. List of changes, by importance

1. Step 6, (a) and (b): replace by Lemmas A, B, C (section 3), with $l_k,r_k$ defined by $h$.
2. Q2 and Q3: one phrase each in steps 3 and 5.
3. Step 1: fix $\nu=2$ and take $t_n=n^{-2/15}$, or say that any $\theta$ in the interval works.
4. Q4.
5. If wanted: the $C^\infty$ version. It should be read by someone else first. It does not go together with change 3.

**The weakest point that remains** is again step 5, the count along a curve that depends on the data. It is refereed, and not in Lean in this form.
