# Referee report B on `variance-general.md`

Scope: Theorem 1 as stated, sections 6 and 7 rederived, sections 8 and 9 read for wrong claims.
Taken as given: Lemmas 1 to 7, Proposition 8, Lemma 9 (the other referee). I checked only that they are used within their hypotheses.
I did not read the other referee's report.

## Verdict

| Statement | Verdict |
|---|---|
| Theorem 1, part 1 ($p=0$), both models | **Correct**, given sections 1 to 5. One line to add (issue 5) |
| Theorem 1, part 2, both models | **Correct after repairs** of Lemma 10 and of one sentence for fixed $n$ (issues 1 to 4). The formulas do not change |
| Section 6, item 3 ($f$ only $C^1$) | **Correct** |
| Lemma 10 | **Not correct as stated.** The last claim (energy) fails in general, and the proof skips two cases. A weaker lemma suffices and is proved below |
| Section 7, count and limit (8) | **Correct** with the weaker lemma |
| Section 7, fixed $n$ | **Correct**, with issue 4 |
| Section 8 | One claim does not follow: Lemma X with Markov's inequality does not give decoupling (issue 6) |
| Section 9 | No wrong claim about the theorem. One stale status line |

No fatal error. Every repair uses tools already in the note.

## Issues

| # | Where | Severity | Issue |
|---|---|---|---|
| 1 | Lemma 10, statement | gap, easy | $\frac1n\int_S(u'-\lambda')^2\to0$ is false in general |
| 2 | Lemma 10, proof | gap, easy | The strip between $\alpha$ and the first knot in $S$ is not treated, and the two cases do not exhaust all situations |
| 3 | Lemma 10, (8a) when $r>\beta$ | gap, easy | With both ends inserted, $\sqrt{\lvert E\rvert G}=o_P(\sqrt n)$ fails |
| 4 | Section 7, fixed $n$, item 2 | gap, one sentence | (8) for $0<p<1$ cannot be carried over from the Poisson model by conditioning |
| 5 | Section 6, item 1 | minor | The windows of radius $h/3$ can leave $S_k$ |
| 6 | Section 8, after Lemma X | gap, outside the theorem | "would be decoupling" and "(C) would weaken to $\sum\sqrt{p_k}<\infty$" do not follow |
| 7 | Section 8, $\chi^2$ sentence | minor | True only if $f$ is comparable on both parts of the bin |
| 8 | Lemma 10, first step | minor | $f\notin L^2$ near $\alpha$ |
| 9 | Section 9, status of [D] | cosmetic | "being written in" is out of date |

**1. The energy claim.** Let $f$ be continuous at $\alpha$ with a nonzero slope on the left, for example $f=4x$ on $[0,\frac12]$ and $f=2$ on $[\frac12,\frac34]$.
The bin across $\alpha$ is $[\alpha-e,\alpha+g)$ with $e,g$ of order $n^{-1/3}$, and its height differs from $a$ by an amount $\delta$ of order $n^{-1/3}$. Its part in $S$ costs
$$
n^2g\,\delta^2\asymp n^2\cdot n^{-1/3}\cdot n^{-2/3}=n .
$$
This is the usual cost of one local unit. It has no reason to vanish:

* *$g>0$.* Right of $\alpha$ the path takes values above and below $W(\alpha)$ at distance $s$, of size $\sqrt s$. Moving a knot from $\alpha$ to such a point gains order $\sqrt s$ and costs order $s$.
* *$\delta\ne0$.* The cost of the bin is $e(\delta+\theta)^2+g\delta^2$ plus a term that depends on $e$ only, with $\theta=a-\bar f_{[\alpha-e,\alpha)}>0$. At $\delta=0$ its derivative in $W(\alpha+g)$ is not zero.

This is an argument about the limiting local problem, not a complete disproof. Simulation (below) does not decide it: the mean of the energy over $n$ falls slowly and is still clearly positive at $n=4000$. In any case the proof in the note does not give the claim.
The claim is not needed. See the replacement after issue 3.

**2. The cases.** The proof treats "$l\in S$ near $\alpha$" and "no knot of $S$ within a fixed $\omega$". The step "no knot of $S$ is near $\alpha$, so $r-\alpha\ge\omega$ for a fixed $\omega$" confuses two limits: $r-\alpha$ may tend to zero slowly.
One has to fix $\omega$, split the event at $\omega$, and let $n\to\infty$ first. Also, if $l\in S$, the curve on $[\alpha,l)$ belongs to a bin across $\alpha$ and is **not** the chord over $[l,b]$. The note says nothing about it.

**3. A bin that contains $S$.** If $l<\alpha$ and $r>\beta$, inserting $\alpha$ and $\beta$ together puts $W(E_2)^2/|E_2|$ into $G$, with $E_2=[\beta,r)$. Then $\sqrt{|E|G}$ contains $|W(E_2)|\sqrt{|E|/|E_2|}$, which is not small when $|E_2|\ll|E|$.
*Repair:* insert $\alpha$ alone, then $\beta$ alone. Inserting $\alpha$ alone gives
$$
n^2|E|(H_0-\bar f_E)^2+n^2(r-\alpha)(H_0-\bar f_{[\alpha,r)})^2\le\frac{W(E)^2}{|E|}+O_P(n),
$$
since $r-\alpha\ge|S|$. So $|E|\,|H_0-\bar f_E|=o_P(n^{-1/2})$, and likewise for $E_2$. Put $e_i=P(E_i)-a|E_i|$. Then $e_i=o_P(n^{-1/2})+|E_i|(H_0-a)$, while $(H_0-a)(r-l)=e_1+e_2+O_P(n^{-1/2})$.
Hence $H_0=a+O_P(n^{-1/2})$ and $e_1,e_2=o_P(n^{-1/2})$. This is what the rest of the proof uses.

**Replacement for Lemma 10.** *For $\omega>0$ let $S_\omega=[\alpha+\omega,\beta-\omega]$. Then*
$$
\sup_{S_\omega}|u-\lambda|\le 2\operatorname{osc}_{2\omega}(W)+o_P(\sqrt n),\qquad \int_{S_\omega}(u'-\lambda')^2\le C_S\operatorname{osc}_{2\omega}(W)^2+o_P(n)\qquad(n\to\infty,\ \omega\text{ fixed}),
$$
*where $\operatorname{osc}_{2\omega}(W)$ is the largest increment of $W$ over distance at most $2\omega$ near $\alpha$ or $\beta$.*

*Proof.* Fix $\omega<|S|/8$. For every $\delta>0$ there are knots within $\delta$ of $\alpha$ and of $\beta$, with probability tending to one (the first step of the note).

* *Knots in $[\alpha,\alpha+\omega)$ and in $(\beta-\omega,\beta]$.* The curve is the chord between the first and the last knot in $S$ (convexity). Compare end values.
* *No knot in $[\alpha,\alpha+\omega)$, or none in $(\beta-\omega,\beta]$.* The argument of the note applies with this fixed $\omega$, since the bin across the end reaches at least $\omega$ into $S$. If one bin contains $S$ use issue 3. $\square$

*Use for the count.* On $S_\omega$ divide into a fixed number of parts, so that each has scaled energy at most one, and apply Corollary 4. The bins that start in the two strips have $L^2$ norm at most $C\sqrt{na\omega}+C$ by Lemma 1, for every shape of $u$ there. Take the limits in the order $n\to\infty$, $\omega\to0$, $\eta\to0$.
For fixed $\eta$ the change from $u$ to $\lambda$ costs $C\eta^{-2}\operatorname{osc}_{2\omega}(W)/\sqrt n$, and the strips cost $C\omega/\eta$ in $\int\rho_\eta$. Both vanish as $\omega\to0$. This gives (8).

*Remark.* A bin across $\alpha$ that reaches far into $S$ is in fact rare. If $P(E)\ne a|E|$ then $D\ne0$ in the split identity for all $x\in S$, so a meeting of $W$ and $u$ inside this bin would give a strict gain. So there is no such meeting. But near $\alpha$ the path crosses any nearly straight curve through $W(\alpha)+o(\sqrt n)$.

**4. (8) given $N=n$.** Item 2 conditions the triple ($U'$, $N(Q^c)$, paths on flat pieces) with a bounded weight. That is right for the limits $L_S$, which are functions of the paths. But $m^+_S$ depends on all data, including $Q$.
That $m_S^+/\sqrt{np_S}-L_S$ is small in probability in the Poisson model does not pass to $N=n$: the available factor is $C\sqrt n$. The note claims (8) for fixed $n$ only if $p=1$.
*Repair:* say that (8) is proved directly for fixed $n$, for every $p$. Lemma 10 uses only that $W/\sqrt n$ has a continuous limit, now a time-changed Brownian bridge. Corollary 4 is applied to parts of $S$ that hold at most half of the data, so conditioning costs a constant factor for the nonnegative error variables. Lemma 1 holds in both models.

**5. Windows near the ends of $S_k$.** For $|i-j|=h$ up to $M_k$ and $i$ near an end of $S_k$, the window of radius $h/3$ leaves $S_k$, where Lemmas 3 to 7 do not apply. *Repair:* for $i<j$ use the problem to the left of the midpoint between them, with a forced knot there, and for $j$ the one to the right.
The first agrees with the full problem at block $i$ unless no decoupling block lies between $i$ and the midpoint. The two halves are independent. The bound $Ce^{-c\sqrt h}N_k$ follows, also for blocks in two different $S_k$. The note does this itself in item 3 of the fixed-$n$ part.

**6. Lemma X is not enough as stated.** It bounds a mean at one point. By Markov's inequality a bin covers $D$ local units around $x$ with probability at most $CD^{-3}$. Two things are then missing.

* *Decay across many intervals.* In an interval with $M_k\approx K$ all candidate blocks fail together if a long bin covers half of it. This has probability at most $CK^{-3}$, but these events for different $k$ are **not** independent, since each depends on the whole sample. So "no decoupling in $u$ consecutive intervals" is bounded by $CK^{-3}$ and not by something that decays in $u$. Lemma 7 uses independence at this point.
* *Decay within one interval.* There the bound is $C|i-j|^{-3}$. The exponent $\frac16$ in Proposition 8 turns it into $|i-j|^{-1/2}$, which is not summable. This one is repaired by higher moments of $m_j$ in Hölder's inequality.

*Repair:* ask in Lemma X for the bound conditionally on the data in the other blocks, or for a mixing version. Otherwise call the consequence "plausible". Theorem 1 is not affected.

**7.** For a fixed bin the mean of the noise at $x$ is $n\bigl(\bar f_{[l,x)}\frac{r-x}{r-l}+\bar f_{[x,r)}\frac{x-l}{r-l}\bigr)$. If the bin reaches into a pole this can be much larger than $nf(x)$. So Lemma X also has to use that the bin is optimal, not only a union over scales.

**8.** If $f\notin L^2$ near $\alpha$, "lowers the bias by a fixed $c_\delta$" should read "by as much as we like, for a suitable fixed partition". The change of the loss in (2) of [G] is still finite.

## Points that hold

* **Section 6, item 3.** On a window of length $O(n^{-1/3})$ at $x_n$ write $f(y)=f(x_n)+f'(x_n)(y-x_n)+\rho(y)$. By uniform continuity of $f'$ on $\overline{S_k}$ the Lipschitz constant of $\rho$ is $o(1)$, uniformly in $x_n$. So $\int_B(f-\bar f)^2=\frac{f'(x_n)^2h^3}{12}(1+o(1))$ uniformly over all bins $B$ in the window. The error is relative also for very short bins.
  The rate tends to one and $u_n''\to-1$ uniformly inside bins. Every step of the window limit in [D] goes through: compactness, null set, optimality, uniqueness. The lower count bound uses the split formula of mean-constant.md, which is stated for $C^1$ with $|f'|\ge c$. Uniformity in the place follows by compactness of $\overline{S_k}$ and continuity of the limit in $(f(x),f'(x))$.
* **The constant.** Blocks have length $b(x)$ in the units at $x$, bounded above and below. The sum over lags is $b(x)\,v\,N_0(x)$, and $N_0/\ell=nf$. The sum over $h$ is dominated uniformly in $r$ by the bounds of item 1.
* **CLT for $U_r$.** $\asymp n^{1/3}$ terms, third moments summing to $O(n^{4/3})=o(n^{3/2})$, variance of order $n$ for large $r$ because $v>0$.
* **Meetings.** At $z=0$ the split identity gives zero for every $f$. With all meetings used, $W-u$ falls strictly inside an occupied bin, so each has exactly one upcrossing by a jump with $-1\le W_--u\le0$, also with knots at observations and either count.
* **(8).** $\Pr(L>x)=e^{-x^2/2}$ with the normalization $\rho_\eta\to\delta_0$ in $dt$. This matches the exact birthday law.
* **Ends and independence.** $U_r$ uses data in sloping pieces only. In the limit $m_S^+$ is a function of the bridge on $S$. The interaction at the ends is real for finite $n$ and only its size $o(\sqrt n)$ is claimed. It is large in practice, see below.
* **Variance.** $U_r$ has a normal limit and convergent variance, so its squares are uniformly integrable. Flat counts have bounded third moments after scaling (Lemma 1). The rest is small in $L^2$. So variances and the covariances (limit zero) converge.
* **Infinitely many flat pieces.** The tail is $C\sqrt n\sum_{k>k_0}\sqrt{p_k}$ in $L^2$ by Minkowski. No independence is needed, and the series of $\sqrt{p_k}(R_k-\sqrt{\pi/2})$ converges in $L^2$.
* **$m^-$.** At most three bins per flat piece have their first observation in it: one entering, one inside, one leaving.
* **Neighbouring flat pieces, edge of the support.** $f$ is not constant near a common end or an edge, so a knot is near it. At an edge $P(E)=0$, $W(E)=0$, and (8a) still works. Unbounded bins are empty and do not meet $S$ in the limit.
* **Fixed $n$.** The weight is at most $C\eta^{-1/2}$ and converges uniformly to a function of $N(Q^c)$. $U'$ is asymptotically independent of $N(Q^c)$ by drift invariance, and the bridges on flat pieces are independent of the counts $N(S_k)$. So flat and sloping parts share the constraint only through counts, and it is invisible to both.
  Cutting at $x_0$, the factor $C(p_1)$, the loss $\sqrt n\cdot n^{-9}$ and the order of limits are right. Means shift by $o(\sqrt n)$, because the squares are uniformly integrable.
* **Consistency.** $p=1$ gives step-counts.md, part 3, with $m^-$ of variance $o(n)$. $p=0$ gives Theorem 4 of variance-clt.md. The table in section 1 is right for step densities, for finite mixtures, and for $1/(x\log^ax)$: (C) needs $\sum_jj^{-a/2}\sqrt{\log j}<\infty$, so $a>2$, and no other partition helps.

## Simulation

$f=4x$ on $[0,\frac12]$ and $f=2$ on $[\frac12,\frac34]$, so $p=\frac12$ and $f$ is continuous at the join. Fixed $n$. The solver is that of `countlaw.cpp` with the exact bias for this $f$ (not certified optimal). On the flat part every meeting of the empirical CDF with the fitted line is counted exactly.
Theory with $v$ between 0.35 and 0.39: $m^-$ between 0.175 and 0.195, $m^+$ between 0.39 and 0.41.

| $n$ | Samples | $\operatorname{Var}m^-/n$ (SE) | $\operatorname{Var}m^+/n$ (SE) | Flat part of $m^+$ (SE) | Birthday law, $n/2$ days | Covariance of the parts$/n$ |
|---:|---:|---:|---:|---:|---:|---:|
| 300 | 4000 | 0.168 (0.004) | 0.357 (0.008) | 0.185 (0.005) | 0.197 | 0.002 |
| 1000 | 2700 | 0.178 (0.005) | 0.385 (0.011) | 0.193 (0.005) | 0.205 | 0.007 |
| 4000 | 800 | 0.180 (0.009) | 0.396 (0.021) | 0.200 (0.010) | 0.210 | 0.008 |

Both formulas fit within two standard errors at $n\ge1000$. In every sample the smallest fit has at most one bin inside the flat piece.

*The ends matter for a long time.* The curve misses $W(\alpha)$ by about $n^{1/3}$, that is $n^{-1/6}$ on the scale $\sqrt n$. A level shift $y$ changes the local time by about $\sqrt y$, so the relative error should decay only like $n^{-1/12}$.
The mean of the flat part is below the birthday mean: 11.4 against 15.0, 22.3 against 27.7, 44.8 against 55.7. The mean square of the difference from the count along $\lambda$, divided by $np$, is about twice the size of the shift when the shift is small, so it tends to zero with it.
In a second design (only 5 local units of slope, the rest flat) the root mean square difference is 0.64 at $n=1000$ (1000 samples) and 0.47 at $n=64000$ (340 samples). The variance ratio of the flat part there is 0.426 (0.021) and 0.477 (0.037), limit 0.429.
In the $n=64000$ runs 44 samples ended with a long bin into the flat part, because I offered no knots far from the join. Their crossings were recounted along that bin.

*Energy of the part $[\alpha,l)$, divided by $n$ (issue 1).* Mean 0.29, 0.22, 0.18 and 90% quantile 0.79, 0.62, 0.51 at $n=300,1000,4000$. Without the pull of the long chord, which is the limiting local problem: 0.082 (0.010) at $n=1000$, 0.046 (0.014) at 16000, 0.053 (0.032) at 64000, with 400, 60 and 40 samples.
So the limit is small if positive. These data neither prove nor exclude zero.

## Rederived and taken on trust

*Rederived:* everything listed above in sections 6 and 7, the reduction of Lemma 10 to $S_\omega$, the count along $\lambda$, the conditioning on $N=n$, the variance and covariance limits, the heuristics of section 8.

*On trust:* sections 2 to 5 of the note. The window limit and $v>0$ in [D]. Corollary 4 and uniqueness in mean-constant.md. The envelopes (1.1) of limit-theorem.md with all moments. Donsker's theorem, local limit theorems for Poisson counts, the CLT for $m$-dependent arrays.

## Second pass

Recheck of the rewritten arguments in my part, as listed in section 10 of the note. I rederived each of them. No new computation.

**Verdict: Theorem 1 is correct, given sections 1 to 5. Issues 1 to 9 are resolved.** Three wording points remain (at the end). Only the first concerns the content of a statement, and that statement is a wish in section 8.

**Erratum to my first report.** The author is right about my replacement for Lemma 10. My bound $\sup_{S_\omega}|u-\lambda|\le2\operatorname{osc}_{2\omega}(W)+o_P(\sqrt n)$ is false.
Example: $W=0$ near $\alpha$, rising to 1 in the middle of $S$, and $W=1$ near $\beta$. Then $\operatorname{osc}_{2\omega}(W)=0$. With $l=\alpha+\omega/2$ the chord is 0 at $l$, but $\lambda(l)=\frac{\omega}{2|S|}$. "Compare end values" overlooked that $\lambda$ is not $W(\alpha)$ at $l$.
The correct step is $|W(l)-\lambda(l)|\le|W(l)-W(\alpha)|+\frac\omega{|S|}|W(\beta)-W(\alpha)|\le\Omega_\omega$. The same error was in my energy bound. The added term is $O_P(\omega\sqrt n)$, so the use I made of the lemma, with $\omega\to0$, is not affected.

| Item | Verdict |
|---|---|
| The extra term in $\Omega_\omega$ | **The author is right** |
| Lemma 10, knots near the ends | Correct, also for $f\notin L^2$ |
| Lemma 10, three cases, (8a), (8b) | Correct |
| Lemma 10, sup and energy bound on $S_\omega$ | Correct |
| Limit (8): strips, energy, fixed width, order of limits | Correct, in both models and for every $p$ |
| Fixed $n$, item 2 | Correct |
| Section 6, item 1 | Correct |
| Section 8, text on Lemma X | Correct |
| Section 8, Lemma X′ | Right idea. As worded it does not say what is needed (a) |

**Knots near the ends.** Since $f$ is not constant near $\alpha$, some finite partition has unequal averages. Formula (6) uses only averages, and the old terms of the two outer parts may be dropped. All parts have length at least a constant depending on $\delta$, so the noise is $O_{P,\delta}(n)$, also for data-dependent outer parts. An unbounded outer part keeps height 0.

**Three cases.**

* *They are exhaustive.* If $l<\alpha$, no knot lies in $[\alpha,\alpha+\omega)$. So the next knot is in $S$ at distance at least $\omega$, or there is none in $S$. If $b>\beta$, the last knot of $S$ is at most $\beta-\omega$. This includes the case that $l$ itself is the only knot in $S$, because $\omega<|S|/8$.
* *Case 2.* From (8b), $|E_1||H_0-a|\le\sqrt{|E_1|/\omega}\,\sqrt{|E_1|G}/n$, and $|E_1||H_0-\bar f_{E_1}|\le\sqrt{|E_1|G}/n$. Both are $o_P(n^{-1/2})$ for fixed $\omega$. In the change on $E_1$ the second factor is $|E_1|(H_1-H_0)+2|E_1|(H_0-\bar f_{E_1})=o_P(n^{-1/2})$. The two ends enter additively, so they do not interact.
* *Case 3.* With $\alpha$ alone inserted, the right part has noise $O_P(n)$ and its old term may be dropped. The linear equation gives $(H_0-a)\bigl(b-l-|E_1|-|E_2|\bigr)=O_P(n^{-1/2})$, and $b-l-|E_1|-|E_2|=|S|$.

**Conclusion of Lemma 10.** $|u-u_1|\le n\int|H-H_1|=o_P(\sqrt n)$. The two lines differ by at most $\Omega_\omega+o_P(\sqrt n)$ at two points at least $\frac34|S|$ apart, so their slopes differ by at most $\frac8{3|S|}(\Omega_\omega+o_P(\sqrt n))$. The cross terms in the energy are $o_P(n)$, because $\Omega_\omega=O_P(\sqrt n)$. The proof uses continuity of the limit of $W/\sqrt n$ and optimality, nothing else. So it holds for fixed $n$.

**Limit (8).**

* *Energy.* The scaled energy is invariant when a part is rescaled to $[0,1]$ with heights divided by the root of its length. The energy of $\lambda$ on a part is $O_P(1/K)$, and $K$ depends on $\zeta$ but not on $\omega$. So $\mathbb ER_K\le C_K$ is uniform in $\omega$. (The constant also depends on $p_S$.)
* *Fixed $n$.* $R$ for one part is a function of the data in that part, which has probability at most $\frac12$. The density of these data given $N=n$, relative to the Poisson model, is at most a constant.
* *Order.* For fixed $\eta$ the errors $\eta^{-2}\Omega_\omega/\sqrt n$, $\omega/\eta$ and $\sqrt{a\omega}$ vanish with $\omega$. The left side of the final comparison does not depend on $\omega$. Then $\eta\to0$ removes $R_K\eta^{1/14}$ for fixed $\zeta$, and $\zeta\to0$ comes last.
* *Bridge.* On $S$ a Brownian bridge minus its chord is again a bridge with the same variance scale, so both models have the same limit.

**Fixed $n$, item 2.** The weighted triple consists of functions of data outside $Q$, as it must. The integral in item 5 is a continuous function of the path on $S$ alone, so its law given $N=n$ comes from the weight. Replacing it by $m_S^+$ uses (8) proved at fixed $n$. No Poisson probability is multiplied by $\sqrt n$.
Uniform integrability comes from the bounded weight for $U'$ and from Lemma 1 at fixed $n$ for $m_S^+$.

**Section 6, item 1.**

* Hölder with third moments turns $n^{-9}$ into $n^{-3/2}$, so $\epsilon_h$ is right.
* One decoupling block between $i$ and $x_m$ is enough. Both problems then have the knot $\tau$ there, and to the left of it they are the same problem. Nothing is needed on the far side of $i$. So the ends of $S_k$ and what lies beyond them play no role.
* The costs of the two half-line problems depend on increments on their own side only. So $D_i^-$ and $D_j^+$ are independent. The windows do not reach $x_m$: there are at least $\frac h2-1\ge r$ inner blocks between, or an end of $S_k$.
* Lemma 5 for a half-line problem has the same proof. The splits are inside a bin that ends at $x_m$ at the latest.
* For given $i$ and $h$ there are at most two $j$. So the variance is at most $Cn^{1/3}N_*\bigl(r\epsilon_r+\sum_{h>4r}\epsilon_{h/3}\bigr)$, and the terms $n^{-3/2}$ sum to a null sequence. $\delta_r$ may depend on $k_0$. That is harmless, since $r\to\infty$ before $k_0\to\infty$.

**Section 8.** The text on Lemma X now says what is true. Given Lemma X′ in the sense of (a), with polynomial decay inside one interval as well, the conclusion follows:

* A stretch of $v$ blocks meets $\sqrt v$ intervals or has $\sqrt v$ blocks in one interval. So $\Pr(j\in A_i)^{1/6}$ is summable if $C'$ is large.
* With $d$ a constant, the end zones cost $C\sqrt n\sum\sqrt{p_k/M_k}$, and the intervals with $M_k<K$ cost $C_K\sqrt n\sum_{q_k<K^3/n}\sqrt{p_k}$. Both are $o(\sqrt n)$ by dominated convergence, because $M_k\to\infty$ for each fixed $k$.

**Wording.**

* (a) *Lemma X′, "decoupling block".* In section 4 this word stands for the event $S_j$, which is local. For $S_j$ the bound is already Lemma 7 and does not help, since $S_j$ forces the knot only together with "no long bin". Lemma X′ should say: *none contains a block with $S_j$ whose point $(\tau_j,W(\tau_j-))$ is a knot of every limiting minimizer, for both data sets.*
  It is also needed for the half-line problems with a forced end knot, which the fixed-$n$ part uses.
* (b) *Remark in Lemma 10, "that is false in general".* My argument for this is a heuristic about the limiting local problem, and the simulation did not decide it. Better: "is not proved, and should fail".
* (c) *Caveats under the simulation.* 55.7 is the exact birthday mean for $n/2=2000$ days, not the limiting formula, which gives 56.0.
