# Referee report on `variance-constant.md`

*By an AI agent. I read the note line by line and rederived its steps by hand. I read the cited places in [variance-general.md](../notes/variance-general.md) = [V], [mean-constant.md](../notes/mean-constant.md) (Corollary 4), [limit-theorem.md](../notes/limit-theorem.md) (estimate (1.1)), [cantor-lean.md](../notes/cantor-lean.md) and [cantor-densities.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/cantor-densities.md), and in Lean the statements around `full_count`, `stable`, `near_full`, `gap_ui` and `stair_error`. Two small computations, section 7. Nobody has checked this report. The new arguments in sections 3 and 4 need a second reader.*

## 1. Verdict

**Theorem 1 and Theorem 2 are correct, for $m^+$ and for $m^-$.** The proof of Proposition 6 has one omission (P1) and one claim that is too strong (P2). Both have short repairs. I found no wrong statement in the main line, and no circle in the order of the choices.

**Two simplifications change the result for the better.**

* Theorem 1 holds for **every** $\alpha>0$, by a proof without numerical constants (section 3).
* With a bump of **mean zero** the two variances have exact limits, $\eta$ need not be small, and nothing about $v$ is needed in the comparison (section 4). This also removes weak point 2 of the note and answers its third open question, for the variance.

| Part | Verdict |
|---|---|
| Theorem 1 | Correct. Stronger and shorter in section 3 |
| Lemma 3, Corollary 4 | Correct |
| $f\in\mathcal T(h_K,\rho_K')$ and $f\in\mathcal T(g_K,\rho_K)$ | Correct, also with infinitely many later changes |
| Proposition 5 | Correct. The Lean statements say what is used |
| Section 5, step 1 and (4) | Correct after one line (P3). (4) can be made simpler |
| Step 2 | Correct, except for the range of $N(S)$ (P2). The free choice of $t_0,t_1$ is harmless |
| Step 3 | Correct |
| Step 4, Lemma 7 | Correct |
| Step 5 | One omission (P1). The order of the limits is right |
| End of the proof, section 6 | Correct |

## 2. Points, by severity

**P1. The curve in step 5 is not $w$.** *Place:* "the number of crossings of $W_n$ with a curve ... is within a small error of $\int\rho_\eta(y-w)\,dt$". *What is wrong:* a crossing in Corollary 4 is a crossing of $W_n$ with $u=n(A-F)$. In a bin $D$ that meets the bump, $u$ is not the chord $w$ of $y$, since $F$ contains the bump. On the two intervals of (8), after scaling, the slopes differ by
$$
\frac{\alpha}{\sqrt\varepsilon}\cdot\frac{1}{|D|}\int_D\beta\Bigl(\frac{t-\frac12}\varepsilon\Bigr)dt\ \le\ \frac{\alpha\sqrt\varepsilon}{|D|},
$$
and $u$ makes up for this difference inside the bump. If no knot is in $K$, this happens in the one bin that decides the count. For fixed $\varepsilon$ the difference does not vanish as $n\to\infty$.

*Repair.* A bin that meets the bump and one of the intervals in (8) has $|D|\ge\gamma$. So there the two curves differ by at most $\alpha\sqrt\varepsilon+o(1)$, and their slopes by at most $\alpha\sqrt\varepsilon/\gamma+o(1)$. This tends to $0$ for fixed $\gamma$ and $\varepsilon\to0$, and goes into $\theta$. The $o(1)$ is from $r_n$. $\square$

**P2. The bridge is not uniform over $N(S)\ge\frac12np_S$.** *Place:* step 2, first paragraph. With $P_x=P(a,x)$,
$$
W_n-\lambda=\Bigl(N_x-N_S\frac{P_x}{P_S}\Bigr)+(N_S-nP_S)\Bigl(\frac{P_x}{P_S}-t\Bigr).
$$
The last factor is of order $n^{-1/2}$. If $N_S-nP_S$ has order $n$, the last term has order $\sqrt n$, which is the size of the bridge. Also the bridge then has the scale $\sqrt{N_S}$ and not $\sqrt{np_S}$. *Repair:* ask for $|N_S-np_S|\le n^{2/3}$. This has probability tending to $1$, it is an event in $\mathcal G$, and (5) needs no more, since the variance is nonnegative elsewhere.

**P3. "Off an event" in step 1.** Say what $l_k$ is if there is no decoupling block: take the end of $S_k$. Then $l_k$, $r_k$ and $M_k$ are always defined, and the formula for $m$ holds off an event of probability $O(n^{-9})$. This event is **not** in $\mathcal G$. It need not be, since it enters only as an error of $L^2$ norm $O(n\cdot n^{-4.5})$ in the formula for $m$. Two more words:

* The intervals in [V] have $f$ and $|f'|$ within a factor $2$. A linear piece of $h$ has to be cut into a few such parts. Use the one next to $S_k$.
* $\Pr(\mathrm{Bad}_n)\to0$ is not conditional. So the conditional probability given $\mathcal G$ is small except on a small event in $\mathcal G$. This is what the statement in step 5 allows.

**P4. The variation in the class $\mathcal T$.** The envelope [V, Lemma 1] has a condition on the variation of $f$ on each piece $J$, namely at most $\sqrt{P(J)/n}/|J|$. So step 5 uses "$r$ has variation at most $\rho(n)$", and not only $|r|\le\rho(n)$. It is the only place, and it should be said there. With it the condition holds: a piece of length $\vartheta\varepsilon\ell$ in the bump has variation at most $2\sqrt3\,\alpha\vartheta\sqrt{p_S}/(\ell\sqrt{\varepsilon n})$, and at most $\sqrt{p_S}/(\ell\sqrt{\vartheta\varepsilon n})$ is allowed. So $\vartheta$ depends on $\alpha$ only.

**P5. Small.**

* *Section 5, start.* $\frac12\le g\le2$ should be asked of $h$ with a margin, so that $g_n$ is in the class.
* *Theorem 2.* "$0<\eta\le\eta_0$" is not needed: for larger $\eta$ take the density for $\eta_0$. Section 8 states it in this way already.
* *Section 6.* Say that $\ell_K\to0$, and $\varepsilon_0\le\frac1{100}$.
* *Lemma 7.* A stretch may be on both sides of the long bin, if the last group joined the one before. The bound is the same.

## 3. Theorem 1 for every $\alpha$, without constants

**Claim.** $\operatorname{Var}L_\alpha>2-\frac\pi2$ for all $\alpha>0$, and for every bounded $\tau\ge0$ that is independent of $B$ and not almost surely $0$.

*Proof.* $\operatorname{Var}L_\alpha\ge\mathbb E\operatorname{Var}(L_\alpha\mid\tau)$. So $\tau$ may be a constant. Let $a=\frac12\sqrt\tau$, let $p$ be the density of $|B(\frac12)|$, and $\Delta(x)=\mu(0)-\mu(x)$. By (2) of the note the gain is
$$
D(a)=\int_0^a(\varphi(0)-\varphi)\,p\,dx-A(a)^2,\qquad A(a)=2\int_0^a\Delta\,p\,dx .
$$
$D(0)=0$. Also $D(\infty)=0$: if the curve is always pinned, $L$ is a sum of two independent local times of bridges of length $\frac12$, with variance $2\cdot\frac12(2-\frac\pi2)$. And
$$
D'(a)=2\,p(a)\,\Delta(a)\,k(a),\qquad k(a)=\frac{s(0)-s(a)}{\mu(0)-\mu(a)}+\mu(0)+\mu(a)-2m_0-2A(a).
$$
*$k$ decreases strictly.* This is clear for $\mu(a)-2A(a)$. The quotient is $\int_0^a4I\,/\int_0^as$, and $I/s$ is half of the mean of $l$ under the density proportional to $l\,e^{-l^2-2lx}$. This mean has the derivative $-2\operatorname{Var}(l)<0$ in $x$. So the quotient decreases.
So $D'$ changes its sign at most once, from $+$ to $-$. As $D(0)=D(\infty)=0$, $D>0$ on $(0,\infty)$. $\square$

* The bounds $2.07-12x$, $0.08$ and $e-4e^2$ are not needed, and the best $\alpha$, near $1$, is covered.
* Only $\Pr(\tau>0)>0$ is needed. So recurrence is not needed either.
* The largest gain with a constant threshold is $0.1106$ at $a=0.519$. The value $0.108$ in the note is close to it.

*The proof in the note is correct too.* I checked $\mu'=-s$, $s'=-4I$, the bound for $I$, the formula for $\varphi'$, $\sqrt\pi(4-2\sqrt2)=2.0766$, (2), $A\le2e$ and the last line. $\tau$ depends on $W$ only, which is taken independent of $B$. The law of the local time is right, with the normalization $\Pr(L>x)=e^{-x^2/2}$ for the bridge of length $1$.

## 4. A bump of mean zero

Take $\beta$ Lipschitz on $[0,1]$, zero at the ends, piecewise linear, with $\int\beta^2=1$ and $\int\beta=0$. For example a tent of height $\sqrt3$ on $[0,\frac12]$ and its negative on $[\frac12,1]$.

*$\Pr(\tau>0)>0$ still holds.* With the knots $0$ and $\frac12$ the cost is $2W(\frac12)^2+\frac58\alpha^2$, which is less than $\alpha^2$ if $W(\frac12)^2<\frac3{16}\alpha^2$.

**What becomes simpler.**

1. $g_n=h+n^{-1/2}G$ without a constant. So on the slopes $f$ is $h$ up to $n^{-3}$, and *no lemma of [V] is used for a density that depends on $n$*. Weak point 2 is gone.
2. In (N) the bias is exactly $\alpha^2$. In P1 the correction is exactly $0$ for a bin that contains the whole bump. It stays for a bin that ends inside the bump.
3. **The variance has a limit at $n_K$.** For each $\alpha>0$ and each $h$
$$
\lim_{\varepsilon\to0}\ \limsup_{n\to\infty}\ \sup_{f\in\mathcal T(g_n,\rho(n))}\Bigl|\frac{\operatorname{Var}m^\pm}n-\bigl(qv+p\operatorname{Var}L_\alpha\bigr)\Bigr|=0 .\tag{6'}
$$

*Proof of (6').* Let $M_k$ be the number of **all** bins in $[l_k,r_k]$. Then $m=\Gamma+\sum_kM_k$ off an event of probability $O(n^{-9})$, where $\Gamma$ is a function of $\mathcal G$.

* *Conditional part.* $M_k/\sqrt{np_{S_k}}$ is bounded in $L^3$ by the envelope, uniformly in $\varepsilon$: finitely many pieces next to the bump and two long ones. So the conditional law in step 5 gives also $\mathbb E\operatorname{Var}(M_k\mid\mathcal G)/(np_{S_k})\to\operatorname{Var}L_\alpha$, and $\mathbb E[M_k\mid\mathcal G]/\sqrt{np_{S_k}}$ tends to a constant in $L^2$.
* *The rest.* So $\operatorname{Var}\mathbb E[m\mid\mathcal G]=\operatorname{Var}\Gamma+o(n)$. The law of the data in $\mathcal G$ is the one for $h$, up to $O(n\rho(n))$ in total variation. By `stable`, for $\rho(n)$ small, $\Gamma^-(h)\le\Gamma\le\Gamma^+(h)$ off a small event, and $\Gamma^+(h)-\Gamma^-(h)=o(\sqrt n)$ in $L^2$ by the gap law for $h$.
* *$\Gamma$ for $h$.* For $m^-(h)$ the flats hold $o(\sqrt n)$ bins in $L^2$, and $\operatorname{Var}m^-(h)/n\to qv$ by [V, Theorem 1]. So $\operatorname{Var}\Gamma/n\to qv$. $\square$

**Theorem 2 becomes:** *for every $\eta>0$ and $\alpha>0$ there is such an $f$, with $q\le\eta$, for which $\operatorname{Var}m^\pm/n$ tends to $qv+(1-q)(2-\frac\pi2)$ along one sequence and to $qv+(1-q)\operatorname{Var}L_\alpha$ along another one.* The construction of section 6 has $\varepsilon_K\to0$ already. The difference is $(1-q)(\operatorname{Var}L_\alpha-2+\frac\pi2)>0$. No $\eta_0$ and no $c_0$ are needed, and $v$ cancels. This is the more natural statement.

The proof of the note for a *lower* bound stays valid and is shorter, if this is all one wants.

## 5. What I checked in sections 3 and 4 of the note

**Lemma 3.** Correct. The derivative of the loss is $2H(\bar f_{(p,x)}-\bar f_{(x,q)})$, and $f$ is continuous, so (3) holds. $4\rho<\frac1{25n^2}<\frac1{16n^2}$. Three contacts in one piece have $x_3-x_1\ge\frac2{16n^2}$. There are at most $b_g$ bins with a breakpoint inside, they meet at most $2b_g$ pieces in all, and this gives $4b_g$.

**Contacts at an observation.** Correct. The limit event for $\rho\to0$ is that three points $(X_i,\cdot)$, with heights $\frac{i-1}n$ or $\frac in$, lie on one line. The three heights are never all equal, so given two of the points the third $X_i$ has only one place. The density of the sample is at most $3^n$, which gives uniformity. The comparison with the chord gives $\int|H-H_1|\le2\sup|r-\kappa|\le2\rho(1+\rho)$, so $4\rho$ is enough.

**Corollary 4.** Correct. $F_n-A$ goes up through $0$ once more than down. A contact at an observation is a crossing and a contact, so it adds one to both. A knot at an observation gives one crossing with either count.

**The limit density is in the class.** Correct.

* *Slopes.* All later changes are constant on the slopes of $h_K$ and of $g_K$, also on those of the bumps, as $\psi$ is constant there and later bumps are in later flats.
* *Flats.* The next change is $\delta\,(x+e_1)$ plus a constant for this flat, with $|e_1|\le\ell$. The sum of all changes after it is at most $\delta\ell$ if change $j$ is at most $2^{-j}$ times the least of the earlier products $\delta\ell$. Each change is chosen after these products are known. So $|e|\le2\ell$. The infinite sum does no harm, since the conditions are closed bounds on a uniform limit.
* *Step (b) is needed.* Without it the next change of $h_K$ is a bump without a tilt, and free contacts are possible.

**Proposition 5 and Lean.**

* `full_count`: for a `Shape` without critical ends and all large $n$ there is one event of probability at most $\epsilon$, outside of which **all** best cores that are `Full` have at least $m^+-\epsilon\sqrt n$ bins. `Full` means: no contact inside an occupied bin except at an observation. The list with the added contacts is of this kind: each new bin is occupied, $H$ is the same, and two contacts of one bin are in different gaps. A continuous piecewise linear $h\ge\frac12$ on $[0,1]$ is a `Shape`, and it is bounded, so `noCritical` applies.
* `stable`: for each sample and all close densities, monotone or not. Used as stated.
* `near_full`, `stair_count`, `stair_error` are stated for `NearTo`, which asks for a strictly increasing $f$. So they cannot be cited for $\mathcal T$. The note does not do this. It gives the change, in section 8. The passage to the limit in `full_limit` uses monotonicity only to exclude contacts.
* `gap_ui`: uniform over all events of probability at most $\eta$. Take $\epsilon\le\eta$ in `full_count`. Used as stated.
* *Step 4.* The total variation is at most $n\rho(n)$, and counts are at most $n$. So the second moments change by at most $n^3\rho(n)$.

## 6. What I checked in section 5 of the note

**Step 1.** [V, Lemmas 3 to 7] are statements for each $n$ and each density with good intervals, with constants that depend on neither. In Lemma 5 nothing is assumed outside of the interval. So they apply to $f_n$. The guards of an inner block stay in its slope, so the event is in $\mathcal G$. The heights $W(\tau_j-)$ use $N(S_k)$, which is in $\mathcal G$. The first blocks from the two ends of one slope are different ones for large $n$. Given $\mathcal G$ the samples in the $S_k$ are independent.

**(4).** Correct: the norm $\xi\mapsto(\mathbb E\operatorname{Var}(\xi\mid\mathcal G))^{1/2}$ satisfies the triangle inequality. *Simpler:* let $M_k$ count **all** bins in $[l_k,r_k]$. Then the third term of the formula for $m$ is not there, no tie rule is needed, and $\operatorname{Var}(m\mid\mathcal G)=\sum\operatorname{Var}(M_k\mid\mathcal G)$ up to the rare event. The few bins outside of $S_k$ go into the envelope in step 5.

**Step 2: the ends.** Correct. $t_0$ and $t_1$ depend on the data in $S$, but (6) is uniform over all $t_0$, $t_1$ and all chains between them:

* The noise identity is exact, and what is subtracted depends on $t_0$ and $t_1$ only.
* The error in the bias is at most $2n^{3/2}\|G\|\|r_n\|+n^2\|r_n\|^2=o(n)$ for all chains at once, by the projection.
* A part outside of $S$ is in a bin of length at least $\omega\ell$, because the next knot is behind $a+\omega\ell$. With $\phi=f-f_S'$ the change of $(\int_D\phi)^2$ is $O(n^{-1/2})\cdot o(n^{-1/2})+o(n^{-1})$.

The chain of the best histogram is best among the chains between its own $t_0$ and $t_1$, and the comparison chains in step 3 have their knots in $K$. So no independence and no fixed choice of $t_0,t_1$ is needed.

**Step 3.** (N): $\alpha^2\bigl(1-\frac{(\int\beta)^2}{1+2T}\bigr)$, correct. (Y) and (7): correct. If a part of the bump is on the left of $k_0$, the bin there starts outside of $K$, so it has length at least $T\varepsilon$. The two outer integrals are at least $4y(\frac12)^2-\theta=Z^2-\theta$. (8): correct. In the pinned case the outer energies are at most $Z^2+C\theta$ and at least $Z^2-\theta$, and the excess is the energy of the difference to the straight lines.

**Step 4.** Lemma 7: correct, with $\frac C\kappa\cdot C\kappa^2+C\kappa^{-1/2}\cdot C\kappa\le C\sqrt\kappa$, and with a constant that does not depend on the path. *Independence:* correct. In the scale of the bump the drift of the two bridges is of order $\varepsilon^{3/8}$ over a window of length $\varepsilon^{-1/2}$, so the total variation tends to $0$ (drift squared times length is $\varepsilon^{1/4}$). $4B(\frac12)^2$ has a density and is independent of $\tau$, so $4B(\frac12)^2-\tau$ has no atoms.

**Step 5.** Apart from P1 correct.

* *A curve that depends on the data.* [mean-constant.md](../notes/mean-constant.md), Corollary 4, has the supremum over all curves of energy at most $1$ inside of the error variable. So this is allowed.
* *Item 2 of [V, section 7] is not needed.* The energy of $w_*$ is $0$ or $Z^2<\tau_n\le\alpha^2$. So for $\alpha<1$ the energy is at most $1$, up to $\theta$, without a division. For larger $\alpha$ a fixed number of parts is enough.
* *Fixed $n$ and $r_n$.* Given $N(S)$ the law on each of the two intervals has a bounded density with respect to the Poisson law, and $r_n\le n^{-3}$ changes the sample with probability at most $n^{-2}$.
* *Order.* Given $\zeta$ choose $\gamma$ and $\eta$ first, then $\varepsilon_0$, then for each $\varepsilon\le\varepsilon_0$ a small $\omega$, then $n$. The error of the change of the curve is $C\eta^{-2}\theta$, and $\theta\to0$ with $\gamma,\eta$ fixed. This agrees with the text. $\varepsilon_0$ depends on $\alpha$ and $\zeta$ only, because the limit problem for fixed $\varepsilon$ contains neither $S$ nor $h$.

**End of the proof.** Correct. $\min((x-y)^2,R)$ is bounded and continuous, so its mean for two conditionally independent copies converges with the conditional law. The exceptional event in $\mathcal G$ costs a factor $1-\zeta$.

**$m^+$ and $m^-$.** Both. Corollary 4 is for all best histograms at once, so $M$ is the number of crossings up to a constant in both cases. The slopes give each count its own $\Gamma$, which does not matter for a lower bound.

**Section 6.** The slope of a change is $\delta/\eta_K$, or $n_K^{-1/2}$ times a number fixed before $n_K$. The derivatives are summable, and at almost every point at most one is not zero. So $f$ is Lipschitz and $f'=0$ almost everywhere on $\bigcap F_K$. The slopes have length at most $\sum_K(2\eta_K+\varepsilon_K)\le\frac38\eta$. The last computation is right.

## 7. Computations

New programs, not kept. *(a)* $\varphi$, $A$, $D$ by quadrature on $[0,8]$: the second moment of $L_0$ is $2.000$, $I/s$ and $k$ decrease on the whole grid, $k$ changes sign once, $D>0$, and $D(8)=0$ up to $10^{-6}$. *(b)* Formula (1) by dynamic programming over 83 places for the knots, out to distance 490, with 20,000 paths. The grid is coarser than the one of the note, so $Q_\alpha$ is a little larger and there are fewer pinned paths.

| $\alpha$ | 0.16 | 0.5 | 1 | 1.5 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Tent, note | 0.436 | 0.483 | 0.537 | 0.523 | 0.479 | 0.434 | 0.429 |
| Tent, here | 0.436 | 0.479 | 0.536 | | 0.483 | | 0.429 |
| Tent up and down, mean zero | 0.433 | 0.467 | 0.527 | 0.535 | 0.499 | 0.440 | |

So the table of the note is confirmed, and the bump of mean zero is as good. $\mathbb E\operatorname{Var}(L_\alpha\mid\tau)$ is less than $\operatorname{Var}L_\alpha$ by at most $0.002$, so nothing is lost in section 3.

## 8. What I did not check

* The proofs of [V, sections 3 to 5], of [mean-constant.md](../notes/mean-constant.md), Corollary 4, and of the envelope (1.1). I read the statements and how they are used.
* The Lean proofs. I read statements, and the proofs of `near_full` and `stair_error` only as far as needed to see where monotonicity enters. I did not compile anything.
* The simulations with samples and the numbers for $v$ in section 7 of the note. No theorem uses them.
* (6') was not tested with samples.

## 9. List of changes, by importance

1. P1: one sentence in step 5 on $u=n(A-F)$ against $w$.
2. P2: $|N(S)-np_S|\le n^{2/3}$ in place of $N(S)\ge\frac12np_S$.
3. Theorem 1 for every $\alpha$, with the proof in section 3.
4. The bump of mean zero, and Theorem 2 with two exact limits (section 4).
5. $M_k$ as the number of all bins in $[l_k,r_k]$.
6. P3, P4, P5, and the remark that the energy of $w_*$ is at most $\alpha^2$.

**The weakest point that remains** is step 5: it needs the count along a curve from [V, section 7], which is refereed and not in Lean in this form. In the version of section 4 the proof of (6') is new, and its part on $\Gamma$ should be read by someone else.
