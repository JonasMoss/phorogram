# Referee report: Theorem 8 of free-cuts.md

*By an AI agent.*

**Verdict: correct after the repairs given here.** The theorem is true. The proof in [free-cuts-referee.md](free-cuts-referee.md), section 3, has the right construction and the right order of choices. No step is false in a way that matters. Several steps are only indicated, and one condition is too weak as written (finding 1). All repairs are short.

**A simpler proof is in [section 3](#3-a-self-contained-proof).** It does not use [V], the local time estimates behind it, Fact 2, or the second half of item 4. It proves a little more: $f$ can be $C^\infty$, and as close to $1$ as one likes. It is mine, and nobody has checked it.

"The proof" is section 3 of free-cuts-referee.md. [V] = [variance-general.md](../notes/variance-general.md), [cantor] = [cantor-densities.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/cantor-densities.md), [CG] = [count-gap.md](../notes/count-gap.md).

| Step | Answer |
|---|---|
| Construction, bounds, continuity | Correct |
| $f$ constant on no interval | Condition too weak, repaired (1) |
| Fact 1 | Correct. Some cases are not written (5) |
| Fact 2 | Correct, one reason is imprecise (6) |
| Item 1, choice of $N_K$ | Correct |
| Item 3, use of [V, section 7] | Correct. [cantor, Lemma 3] does not apply as stated (2) |
| Item 4, closeness | Correct, but three steps are missing (3, 4) |
| End | Correct. The sum over later steps is missing (4) |

## 1. Findings

### 1. "The limit is still analytic" does not follow from small sup norms. Severity: gap in the construction, repaired

*Place.* "Construction": "On old gaps it is so small that the limit is still analytic and not constant there."

*Problem.* Every old gap is changed in every later step. A uniform limit of analytic functions on a real interval need not be analytic. It can be constant on a subinterval. No sup norm bound on $[0,1]$ excludes this. The sum $\sum_i\theta_i\varphi_i$ of infinitely many polynomials has the same problem already in one step, and Fact 1 needs that $f_K$ is analytic in the gaps.

*Repair.* For a gap $J$ let $J^*$ be the closed complex disc with the same centre and radius $|J|$. Bound $\theta_i$ such that $\sum_i|\theta_i|\sup_{J^*}|\varphi_i|\le\eta_K$ in step $K$. Take $\sum_K\eta_K<\infty$. Then the sums converge uniformly on $J^*$, and the limit is analytic near $J$. Also ask that $\sum_{j>K}\eta_j\le\frac12\min_J\sup_J|f_K-1|$, over the gaps $J$ of step $K$ or earlier. Then $f-1$ is not zero on $J$. It is zero at the ends of $J$. So it is not constant on $J$, and by analyticity on no subinterval. $\square$

### 2. Item 3 cites [cantor, Lemma 3], which does not cover $f_K$. Severity: wrong citation, repaired

*Place.* "This is [V, section 7], items 1 to 5, as in [cantor, Lemma 3]."

*Problem.* That lemma is for case (b) there: the density is nondecreasing, and condition (C) of [V] holds. $f_K$ is not monotone.

*Repair.* Only the part on one flat interval is needed, and it holds. I read the hypotheses.

* [V, Lemma 10] needs a maximal interval of constancy $S=[\alpha,\beta]$ with positive height, and a limit of $W/\sqrt n$ with continuous paths. It needs neither (C) nor monotonicity. $f_K$ is analytic and not constant in each gap, so each $S$ is maximal.
* All error terms in Lemma 10 are bounded by functions of $W$. So they hold for all minimizers at once.
* [V] is about the line, and here bins partition $[0,1]$. Knots at $0$ and $1$ are then forced. If $\alpha=0$, the first knot is $0$, and this is Case 1. (The same remark is in the [referee report](cantor-referee.md) for [cantor], finding 3.)
* Items 2 to 5 use one property of the partition: no meeting is left inside a bin. The proof asks for it.
* For a lower bound item 1 (strips) can be dropped.
* The limits are functions of the parts of a Brownian bridge on disjoint intervals $S$, each reduced to its own bridge. These are independent.

So the total count, divided by $\sqrt n$, tends in law to $\sum_S\sqrt{p_S}R_S$, uniformly over these minimizers. With the bound $K+2$ in item 1 this gives $(K+1)\sqrt{n_K}$ for large $n_K$.

### 3. Item 4: from sequences to a radius, and the counts that can be lost. Severity: missing arguments, repaired

*Place.* "Hence there is $\delta_K$", and "Also, if minimizers $P_i$ for $h_i$ ...".

* *Radius.* The statement for sequences is for a fixed sample. The radius must serve all densities at once. Suppose there is none. Then there are $h_i\to f_K$ for which the probability of the bad event exceeds the one for $f_K$ by a fixed $\epsilon>0$. By Fatou's lemma the samples that are bad for infinitely many $i$ have a probability that exceeds the one for $f_K$ by at least $\epsilon$. For such a sample a subsequence of the bad minimizers converges to a bad minimizer for $f_K$. This is a contradiction.
* *$P$ may have unused meetings.* Item 3 is about minimizers without unused meetings. The limit $P$ of the $P_i$ need not be one. Let $P^*$ be $P$ with cuts at all its meetings. Item 3 applies to $P^*$. The counts at knots of $P^*$ are those at knots and at meetings of $P$. This is what the sentence is for, and it should be said.
* *Ends of flat intervals.* A knot of $P^*$ at an end of $S$ can be a limit of knots of $P_i$ outside $S$. Each $S$ loses at most two counts in this way. So $(K+1)\sqrt{n_K}$ becomes $(K+1)\sqrt{n_K}-2\#\{S\}$. Choose $n_K$ with $3\#\{S\}\le\sqrt{n_K}$ already in item 3. Then $K\sqrt{n_K}$ is right.
* *Crossing.* $A_{P_i}$ can cross the level inside an empty bin. Then the ends of this bin are knots with the right count. They are close to the meeting, since $A_P$ has positive slope there.

### 4. The order of the choices and the final sum. Severity: missing bookkeeping, repaired

*Order.* $\delta_K$ depends on $N_{K+1}$, which is chosen in step $K+1$. This is not circular. The order is
$$
N_K\to g_K\to n_K\to N_{K+1}\to\delta_K\to g_{K+1}\to n_{K+1}\to\cdots
$$
"All closeness conditions of earlier steps hold" must mean $\sum_{j>K}\|g_j\|_\infty\le\delta_K$ for every $K$. For example $\|g_j\|_\infty\le2^{-j}\min_{i<j}\delta_i$.

*Sum.* Let $\pi_k(h,N)$ be the probability, for samples of size $n_k$ from $h$, that some minimizer for $h$ has a knot or a meeting in $N$. Put $a_K=\pi_k(f_K,N_{k+1}\cup\dots\cup N_K)$, so $a_k=0$. By item 1, $\pi_k(f_K,N_{k+1}\cup\dots\cup N_{K+1})\le a_K+4^{-K-1}$. By item 4, $a_{K+1}\le a_K+4^{-K-1}+4^{-K}$. So $a_K\le\frac53 4^{-k}$ for all $K$. By item 4 for $f$ itself, $\pi_k(f,N_{k+1}\cup\dots\cup N_K)\le a_K+4^{-K}$. Let $K\to\infty$. The union on the left increases. So $\pi_k(f,\bigcup_{j>k}N_j)\le\frac53 4^{-k}$, as claimed.

*What is not claimed.* The gaps and the later changes **do** change the minimizers for the earlier $n_k$ a little, since knots inside old gaps move. The sentence "nothing changes for $n_1$" in free-cuts.md, section 7, is a little too strong. The proof needs only this: with high probability no knot and no meeting for $n_k$ lies in a later gap.

### 5. Fact 1: cases that are not written. Severity: minor

* *Empty first bin.* If $\mu=0$ and the first bin of the run is empty, then the last bin is occupied. It has $A_r=q_r(q_r-2c')=0$, so $c'=\frac{q_r}2\ne0$ and $s_{r+1}$ is inside a gap. Move $s_r$. The jump at $s_{r+1}$ changes. Same contradiction.
* *$s_1$ at an end of a gap.* Add the ends of all gaps to the finite set $C$. Then $s_1,\dots,s_r$ are inside flat intervals and can move both ways.
* *Partitions that are not merged.* The proof is for minimizers in which neighbours of equal height are merged. A further knot of another minimizer is a point $l+\frac jc(r-l)$ of a merged bin. The same holds for all meetings. So there are finitely many places in total.
* *Finitely many places with $F_K(x)-x=y\ne0$.* This needs that $f_K$ is analytic and not constant in the gap. See finding 1.

### 6. Fact 2: the last step. Severity: minor

$P(x')$ is a minimizer for the sample with $x$, but the point $x'$ need not be a meeting for this sample. (If $j$ did not count $x_i$ and $x<x'$, the count is wrong.) This does no harm. $x'=l+\frac jc(r-l)$ still holds for a bin $[l,r)$ of a minimizer for $x$. By Fact 1 there are finitely many such bins, so finitely many such points.
The set $E$ must have positive outer measure, and $x$ must be a point of $E$ that is a limit of points of $E$ and for which Fact 1 holds. Such $x$ exists.

## 2. Attempts to break it

| Attack | Outcome |
|---|---|
| A later gap hits a knot with probability one | Needs a set of possible places of positive measure for a fixed sample. Fact 1 excludes it. The generic $\theta$ is really used here: for a special gap a free bin ($A_0=A_1=0$) could slide |
| A meeting at an observation is lost by a small change | Excluded in flat intervals by Fact 2. In gaps it does not matter |
| The law of the sample changes with $f$ | Included in item 4. It is at most $n_k\delta_K$ in total variation |
| Knots of $P$ in $S$ but in a later gap, so $\bar f\ne1$ | Excluded with probability $1-\frac53 4^{-k}$ (finding 4) |
| Dropping knots in several $S$ at once | Independent operations, as the kept first and last knots separate them |
| Bins of zero length in limits | Impossible. If $f\le\frac32$, occupied bins of minimizers have length at least $\frac1{2n^2}$ (section 3.1) |
| $\sum_S\sqrt{p_S}R_S$ not large with high probability | Mean at least $c/\max\sqrt{p_S}$, variance at most $2-\frac\pi2$. Chebyshev |

## 3. A self-contained proof

> **Theorem.** Let $0<\eta\le\frac12$. There are a density $f\in C^\infty[0,1]$ with $|f-1|\le\eta$ that is constant on no interval, and $n_1<n_2<\cdots$, such that $\Pr\bigl(m^+-m^-\ge k\sqrt{n_k}\bigr)\to1$ for samples of size $n_k$ as $k\to\infty$.

So smoothness does not help in [CG, Theorem 1]. What this $f$ violates is the hypothesis there of finitely many convex or concave pieces.

*New idea.* Look only at minimizers without knots in the middle half $M$ of a flat interval. The best one depends on the data in $M$ only through their number. Given this number, the data in $M$ are independent of its line over $M$. So its free cuts can be counted by hand.

### 3.1 Conventions

Bins partition $[0,1]$. A knot is a place with a count, and at an observation both counts are allowed. Adjacent empty bins are merged. Samples have no ties. All densities have values in $[\frac12,\frac32]$. For a density $g$ with distribution function $G$ the loss of a partition $P$ is
$$
L_g(P)=\sum_B\frac{q_B^2-2q_BG(B)}{|B|},\qquad q_B=\text{share of the observations in }B .
$$
It depends on $G$ at the knots only. $F_n$ is the empirical distribution function, $A_P=\int_0^{\cdot}H$, $D_P=F_n-A_P$. A *meeting* is a point $z$ inside an occupied bin $[l,r)$ with $c$ observations, where $z=l+\frac jc(r-l)$, $0<j<c$, and $j$ observations are to the left of $z$. If $z$ is an observation, either count may be used. A cut at a meeting is free and gives one more occupied bin. Cuts at several meetings are free together.

*Compactness.* The single bin has loss $-1$. An occupied bin of length $h$ gives $L_g(P)\ge\frac1{n^2h}-3$, as $G(B)\le\frac32|B|$. So **occupied bins of minimizers have length at least $\frac1{2n^2}$.** Also $|L_h(P)-L_g(P)|\le2\|h-g\|_\infty$. Hence for a fixed sample, if $h_i\to g$ uniformly and $P_i$ is a minimizer for $h_i$, a subsequence of $P_i$ converges. The counts are then constant, the places converge, and $A_{P_i}\to A_P$ uniformly. The limit $P$ is a minimizer for $g$. Limits of knots and meetings are knots and meetings, and every knot of $P$ is a limit of knots.

*Bad events.* For a density $h$ and a sample size $n$ let $\mathcal B(h)$ be an event of the form "some minimizer for $h$ is bad". Suppose that for almost every sample limits of bad minimizers, as above, are bad. Then
$$
\limsup_{h\to g}\Pr{}_{h}(\mathcal B(h))\le\Pr{}_{g}(\mathcal B(g)). \tag{3.1}
$$
This is Fatou's lemma, as in finding 3. Samples from $h$ and $g$ can be coupled so that they agree off probability $n\|h-g\|_\infty$. (The events are measurable, by the same compactness in the sample.)

### 3.2 The construction

$f_0=1$. In step $K\ge1$ choose a finite set of disjoint closed intervals (*gaps*) inside the flat intervals of $f_{K-1}$, with union $N_K$, and put $f_K=f_{K-1}+g_K$. $g_K$ is zero off $N_1\cup\dots\cup N_K$. For a gap $J=[a,b]$ let $e_J(x)=\exp\bigl(-\frac1{(x-a)(b-x)}\bigr)$. Let $\varphi_{J,i}$, $i\ge1$, be functions $e_J\cdot$polynomial with $\int_J\varphi_{J,i}=0$ that are linearly independent and span all such functions. On each gap, old or new,
$$
g_K=\sum_i\theta_{J,i}\varphi_{J,i},\qquad\theta_{J,i}\text{ independent and uniform in }[-\epsilon_{J,i},\epsilon_{J,i}].
$$
The $\epsilon_{J,i}$ depend on $K$ and are so small that the sums of the polynomials converge uniformly on the disc $J^*$ of finding 1, with a sum of the bounds at most $\eta_K$. So $g_K/e_J$ is analytic near $J$, and by Cauchy's estimate every $C^j$ norm of $g_K$ is as small as we like if $\eta_K$ is small. $\sum|N_K|\le\frac12$.

*Consequences.*

* Every gap has $\int_Jg_K=0$. So $F_K(x)=x$ on the flat intervals of $f_K$, their ends included. $F(x)=x$ on $K_\infty=[0,1]\setminus\bigcup_jN_j$.
* Take $\|g_K\|_{C^K}\le2^{-K}\eta$. Then $f\in C^\infty$ and $|f-1|\le\eta$.
* Take the later $\eta_j$ so small that $f_K-1$ and $f-1$ are zero on no gap. This is possible, since $g_K\ne0$ on the new gaps for almost every $\theta$. $f_K-1$ and $f-1$ are analytic inside each gap and zero at its ends. So they are constant on no subinterval.
* The greatest length of a flat interval of $f_K$ tends to $0$ (3.5). So $f$ is constant on no interval.
* The span of the $\varphi_{J,i}$ is dense in $L^2(J)$ among the functions of mean zero. Functions $e_J\cdot$polynomial are dense in $L^2(J)$, since $e_J>0$ inside $J$. A dense subspace meets the kernel of a continuous linear functional in a dense subset of the kernel.

### 3.3 Finitely many places

**Lemma A.** For almost every $\theta$, for all $n$, almost surely: any two minimizers $H,H'$ for $f_K$ differ by a constant on each gap of $f_K$.

*Proof.* Fix the sample and all $\theta$ but one, $\theta_{J,i}$. The least loss is an infimum of affine functions of $\theta_{J,i}$. So it is concave, and differentiable off a countable set. Where it is, the derivative is $-2\int H\varphi_{J,i}$ for every minimizer. By Fubini's theorem, for almost every $\theta$ all minimizers have the same $\int H\varphi_{J,i}$, for almost every sample, all $J$, $i$ and $n$. By density $H-H'$ is orthogonal on $J$ to all functions of mean zero. $\square$

**Lemma B.** For almost every $\theta$, for all $n$, almost surely the knots and meetings of all minimizers for $f_K$ have finitely many places.

*Proof.* Write $g=f_K$. Inside a gap $G(x)-x$ is analytic and not constant, and it tends to $0$ at the ends. So it takes each value $\pm\frac j{2n}$, $1\le j\le n$, at finitely many places. Almost surely no observation is at such a place, and Lemma A holds.
Call a minimizer *reduced* if neighbours of equal height are merged. Inside the gaps all reduced minimizers have the same finite set of knots, the jumps of $H$ there, by Lemma A. Let $E$ be this set with the observations, the ends of the gaps, $0$ and $1$. Take a reduced minimizer and a maximal run $s_1<\dots<s_r$ of knots not in $E$, with neighbours $s_0,s_{r+1}\in E$. The $s_i$, $1\le i\le r$, are inside flat intervals and are not observations, and $G(s_i)=s_i$. Let $q_i$ and $h_i$ be the share and the length of $[s_i,s_{i+1})$, $c=G(s_0)-s_0$, $c'=G(s_{r+1})-s_{r+1}$. The loss of the run is
$$
\sum_{i=0}^r\frac{A_i}{h_i}-2\sum q_i,\qquad A_0=q_0(q_0+2c),\quad A_r=q_r(q_r-2c'),\quad A_i=q_i^2\text{ otherwise}.
$$
Each $s_i$ can move both ways. So $A_i/h_i^2=\mu$ for all $i$, with one $\mu$.

* *$\mu\ne0$.* Then all $A_i$ have the sign of $\mu$, $h_i=\sqrt{A_i/\mu}$, and $\sum h_i=s_{r+1}-s_0$ determines $\mu$. So $s_0,s_{r+1}$ and the counts determine all $s_i$.
* *$\mu=0$.* Then all $A_i=0$, so the inner bins are empty. No two neighbours are empty. So the first or the last bin is occupied. Let it be the first. (The other case is the same with $s_r$, $s_{r+1}$ and $c'=\frac{q_r}2$.) Then $c=-\frac{q_0}2\ne0$. So $s_0$ is inside a gap, and it is not an observation. As $A_0=A_1=0$, the loss does not change if $s_1$ moves a little. The new partitions are minimizers too. Their height just right of $s_0$ changes, and just left of $s_0$ it does not. This contradicts Lemma A.

There are finitely many choices of $s_0$, $s_{r+1}$ and the counts. So reduced minimizers have finitely many places for knots. All other knots, and all meetings, are points $l+\frac jc(r-l)$ of occupied bins $[l,r)$ of reduced minimizers. $\square$

### 3.4 Flat intervals for a fixed density and large $n$

Fix $K$. Let $\mathcal S$ be the set of flat intervals of $g=f_K$. For $S=[\alpha,\beta]\in\mathcal S$ let $M_S=[u,v]$ be its middle half. For a partition $P$ consider

* **(W1)** $P$ has a knot in $(\alpha,u)$, or there are $s<s'$ in $(\alpha,u)$ with $D_P(s)>0>D_P(s')$. The same holds for $(v,\beta)$.
* **(W2)** $P$ has a knot in $(u,v)$, or $|D_P(u)|$ and $|D_P(v)|$ are less than $C\sqrt{|S|/n}$.

**Lemma C.** If (W1) holds, $P$ has a knot or a meeting in $(\alpha,u)$, and one in $(v,\beta)$.

*Proof.* Let $t=\inf\{x>s:D_P(x)<0\}$. $D_P$ jumps only upwards and is right continuous. So $0\le D_P(t-)\le D_P(t)\le0$. So $s<t<s'$, $t$ is not an observation, and $A_P(t)=F_n(t)$. $A_P$ increases just right of $t$, since $D_P$ becomes negative there. So $t$ is a knot, or it is inside an occupied bin, and then it is a meeting. $\square$

**Lemma D.** As $n\to\infty$ with $g$ fixed, the probability that all minimizers for $g$ satisfy (W1) for all $S\in\mathcal S$ tends to $1$. For each $S$ the upper limit of the probability that some minimizer violates (W2) is at most $c_1/C$. Here $c_1$ is an absolute constant.

*Proof.* Let $Y=\sqrt n(F_n-G)$. It converges in law, uniformly, to $\mathcal B\circ G$ with a Brownian bridge $\mathcal B$. On $S$ this is $\mathcal B$. Fix $S$ and a small $\delta<\frac{|S|}{16}$.

*Step 1: a knot near $\alpha$.* Let $\alpha\ne0$. $g$ is not constant on $(\alpha-\delta,\alpha+\delta)$. So this interval has a finite partition into intervals $J$ on which the means $\bar g_J$ are not all equal. If a bin of height $H_0$ contains $(\alpha-2\delta,\alpha+2\delta)$, insert the ends of all $J$. The loss changes by
$$
\sum_E\Bigl(\frac{Y(E)^2}{n|E|}-|E|(H_0-\bar g_E)^2\Bigr)\le\frac{C_\delta\sup|Y|^2}n-\min_a\sum_J|J|(a-\bar g_J)^2 ,
$$
where $E$ runs over the new bins. The outer ones have length at least $\delta$. This is negative for large $n$, with probability tending to $1$. So then every minimizer has a knot in $(\alpha-2\delta,\alpha+2\delta)$.

*Step 2: if $P$ has no knot in $(\alpha,u)$, then $\sqrt n|D_P(\alpha)|\le r_\delta$, where $r_\delta\to0$ in probability as first $n\to\infty$ and then $\delta\to0$.* If $\alpha=0$ or $\alpha$ is a knot, $D_P(\alpha)=0$. Otherwise $\alpha$ is inside a bin $[l,r)$ with $h_1=\alpha-l\le2\delta$ and $h_2=r-\alpha\ge\frac{|S|}4$. Let $\rho=D_P(\alpha)$, let $\Delta$ be the mean of $g$ on $[l,\alpha)$ minus the mean on $[\alpha,r)$, and let
$$
e=\frac{y_1}{h_1}-\frac{y_2}{h_2},\quad y_1=\frac{Y(\alpha)-Y(l)}{\sqrt n},\quad y_2=\frac{Y(r)-Y(\alpha)}{\sqrt n},\quad\kappa=\frac1{h_1}+\frac1{h_2}.
$$
(If $l$ or $r$ is an observation, $Y$ is taken with the count of the knot.) A cut at $\alpha$ gives heights $H+\frac\rho{h_1}$ and $H-\frac\rho{h_2}$. Their difference is $\rho\kappa=\Delta+e$. The loss changes by $\rho(\rho\kappa-2\Delta)=\frac{e^2-\Delta^2}\kappa$. $P$ is a minimizer, so $|\Delta|\le|e|$ and
$$
|\rho|\le\frac{2|e|}\kappa\le2|y_1|+2|y_2|\frac{h_1}{h_2}.
$$
$\sqrt n|y_1|$ is at most the oscillation of $Y$ within $2\delta$ of $\alpha$, and $\sqrt n|y_2|\frac{h_1}{h_2}\le\frac{16\delta}{|S|}\sup|Y|$. The same holds at $\beta$, if there is no knot in $(v,\beta)$.

*Step 3: (W1).* Let $P$ have no knot in $(\alpha,u)$. Let $t_1$ be its first knot in $S$ to the right of $\alpha$, or $\beta$ if there is none in $(\alpha,\beta)$. Then $t_1-\alpha\ge\frac{|S|}4$, $A_P$ is a line on $[\alpha,t_1]$, and $\sqrt n|D_P|\le r_\delta+n^{-1/2}$ at both ends. $F_n(t)=t+Y(t)/\sqrt n$ on $S$. So on $[\alpha,u)$
$$
\sqrt nD_P(t)=Y(t)-Y(\alpha)-x(t-\alpha)+\sqrt nD_P(\alpha),\qquad|x|\le\frac{8}{|S|}\bigl(\sup|Y|+r_\delta+1\bigr).
$$
Almost surely $\frac{\mathcal B(t)-\mathcal B(\alpha)}{t-\alpha}$ has upper limit $\infty$ and lower limit $-\infty$ as $t\downarrow\alpha$. So for every $c_0$ the variable
$$
\zeta=\sup_{\alpha<s<s'<u}\min\bigl(w(s)-c_0(s-\alpha),\,-w(s')-c_0(s'-\alpha)\bigr),\qquad w=\mathcal B-\mathcal B(\alpha),
$$
is positive. It is a continuous function of the path. Given $\epsilon>0$ choose $c_0$ with $\Pr(|x|>c_0)\le\epsilon$, then $\zeta_0>0$ with $\Pr(\zeta\le\zeta_0)\le\epsilon$ (so at most $2\epsilon$ for $Y$ in place of $\mathcal B$, for large $n$), then $\delta$ with $\Pr(r_\delta>\frac{\zeta_0}2)\le\epsilon$ for large $n$. Off these events $D_P(s)>0>D_P(s')$ for some $s<s'$, for every such $P$ at once. The right end is the same: there one needs $D_P>0$ first and then $D_P<0$ too, and both signs occur arbitrarily close to $\beta$.

*Step 4: (W2).* Let $[l,r)$ be the bin that contains $(u,v)$, $a=\max(l,\alpha)$, $b=\min(r,\beta)$. By step 2 $\sqrt n|D_P|\le r_\delta+n^{-1/2}$ at $a$ and $b$. $A_P$ is a line on $[a,b]$. So $\sqrt n|D_P|\le\operatorname{osc}_SY+r_\delta+n^{-1/2}$ at $u$ and $v$. The limit of $\operatorname{osc}_SY$ is $\operatorname{osc}_S\mathcal B$, with mean at most a constant times $\sqrt{|S|}$. Use Markov's inequality. $\square$

**Lemma E.** For each $C$ there are $\kappa_C>0$, $c_C$, and there is an absolute $a_2$, such that the following holds. Let $c\ge c_C$ observations be independent and uniform in $M=[u,v]$, and let $n|M|/2\le c\le2n|M|$. Let $A$ be a fixed line with $A(u)=-d_1$, $A(v)=\frac cn-d_2$, $|d_1|,|d_2|\le C\sqrt{2|M|/n}$. Let $T$ be the number of $i\in[\frac c4,\frac{3c}4]$ such that $A$ takes the value $\frac in$ at a point $z_i\in(u,v)$ and exactly $i$ observations are to the left of $z_i$. Then $\mathbb ET\ge\kappa_C\sqrt{n|M|}$ and $\mathbb ET^2\le a_2n|M|$.

*Proof.* Let $x_i=\frac{z_i-u}{|M|}$. Then $|cx_i-i|\le n\max|d_j|\le C\sqrt{2n|M|}\le2C\sqrt c$. So for $c\ge c_C$ all $x_i$ exist and are in $[\frac18,\frac78]$. The probability of the event for $i$ is $\binom cix_i^i(1-x_i)^{c-i}\ge\kappa'_Cc^{-1/2}$, by the local limit theorem. Sum over $i$.
For the second moment: the probability that a binomial variable with $N$ trials equals $m$ is at most $a\sqrt{\frac N{m(N-m)}}$, whatever the success probability is (the worst one is $\frac mN$). So the event for $i$ has probability at most $4a/\sqrt c$. Given it, the other $c-i$ observations are uniform in $(z_i,v)$, and the event for $j>i$ has probability at most $2a(j-i)^{-1/2}$, since $c-j\ge\frac c4$. Sum over $i<j$. $\square$

### 3.5 The choices

Choose $C_K$ with $c_1/C_K\le2^{-K}$. This gives $\kappa_{C_K}$. Then choose $\rho_K$ so large that
$$
\kappa_{C_K}\rho_K\ge8K,\qquad\frac{a_2}{\kappa_{C_K}^2\rho_K^2}\le2^{-K}.
$$
**These numbers depend on $K$ only.** Now the order is $N_K\to g_K\to n_K\to N_{K+1}\to\delta_K\to g_{K+1}\to\cdots$. Let $\pi_k(h,N)$ be as in finding 4, and let $\mathcal S_K$ be the set of flat intervals of $f_K$.

1. *$N_K$.* (i) $\pi_k(f_{K-1},N_K)\le4^{-K}$ for all $k<K$. (ii) $\sum_{S\in\mathcal S_K}\sqrt{|S|}\ge\rho_K$ and $|S|\le\frac1K$ for all $S\in\mathcal S_K$.
   *This is possible.* Cut the flat intervals of $f_{K-1}$ into small equal cells, and place one gap in each cell, uniformly at random and independently of the sample. Fix the cells so small that (ii) holds: $\sum|S|\ge\frac12$, so $\sum\sqrt{|S|}\ge\frac1{2\max\sqrt{|S|}}$. Then let the length of the gaps tend to $0$. For each sample the finite set of Lemma B is hit with probability tending to $0$. By dominated convergence and Fubini's theorem some placement satisfies (i).
2. *$g_K$.* As in 3.2, with a generic $\theta$, and with $\sum_{j>i}\|g_j\|_\infty\le\delta_i$ for all $i$, for example $\|g_K\|_\infty\le2^{-K}\min_{i<K}\delta_i$.
3. *$n_K>n_{K-1}$.* So large that for $f_K$ and $n=n_K$: (W1) holds for all minimizers and all $S\in\mathcal S_K$ with probability at least $1-2^{-K}$. For each $S\in\mathcal S_K$, (W2) with $C=C_K$ fails for some minimizer with probability at most $2\cdot2^{-K}$, and $\frac12n|M_S|\le N(M_S)\le2n|M_S|$ fails with probability at most $2^{-K}$. $n_K|M_S|\ge2c_{C_K}$. (Lemma D and the law of large numbers.)
4. *$\delta_K$, after $N_{K+1}$.* For every density $h$ with $\|h-f_K\|_\infty\le\delta_K$: $\pi_k(h,N)\le\pi_k(f_K,N)+4^{-K}$ for all $k\le K$ and $N=N_{k+1}\cup\dots\cup N_{K+1}$, and for $N=N_{k+1}\cup\dots\cup N_K$. The bounds of item 3 hold for $h$ with $2^{-K}$ more. $n_K\delta_K\le4^{-K}$.
   *This is possible by (3.1).* $N$ is closed. A minimizer violates (W1) if it has no knot in the open interval and no pair $s<s'$. Limits inherit both, since knots of a limit are limits of knots, and since $A_{P_i}\to A_P$ uniformly. ($s,s'$ can be taken off the observations, as $D_P$ is right continuous.) The violation of (W2) is a closed condition too.

### 3.6 End of the proof

Fix $k$, $n=n_k$, and samples from $f$. $\|f-f_k\|_\infty\le\delta_k$.

*Later gaps.* As in finding 4, off an event of probability $\frac53 4^{-k}$ no minimizer for $f$ has a knot or a meeting in $\bigcup_{j>k}N_j$. Call this $\Omega_1$. Let $\Omega_2$ be the event that all minimizers for $f$ satisfy (W1) for all $S\in\mathcal S_k$. $\Pr(\Omega_2^c)\le2\cdot2^{-k}$.

*The restricted problem.* Let $\mathcal P^0$ be the set of partitions with no knot inside any $M_S$, $S\in\mathcal S_k$. Let $\mathcal G$ be the $\sigma$-field of the data outside $\bigcup M_S$ and of the numbers $N(M_S)$. The set $\mathcal P^0$, with its allowed counts, and the loss on it are functions of $\mathcal G$. Let $Q$ be a minimizer of $L_f$ on $\mathcal P^0$, chosen as a function of $\mathcal G$.

> **Claim.** On $\Omega_1\cap\Omega_2$, $Q$ is a minimizer for $f$ among all partitions.

*Proof.* Take any minimizer $P$ for $f$. By Lemma C and free cuts there is a minimizer $P^+$ that has knots in $(\alpha,u)$ and in $(v,\beta)$ for every $S\in\mathcal S_k$. All its knots are knots or meetings of $P$. On $\Omega_1$ none is in a later gap. So $F(x)=x$ at all knots of $P^+$ in $S$. Let $a<u$ and $b>v$ be its first and last knot in $S$. The loss on $[a,b]$ is $\sum\frac{q_i^2}{h_i}-2\sum q_i$. By Cauchy and Schwarz $\sum\frac{q_i^2}{h_i}\ge\frac{(\sum q_i)^2}{\sum h_i}$. So dropping all knots strictly between $a$ and $b$ does not raise the loss. Do this for all $S$. The result is in $\mathcal P^0$ and is still a minimizer. So the minimum over $\mathcal P^0$ is the minimum over all partitions. $\square$

*Free cuts of $Q$.* For $S\in\mathcal S_k$ let $c=N(M_S)$, and let $T_S$ be the number of $i\in[\frac c4,\frac{3c}4]$ such that $A_Q$ takes the value $F_n(u)+\frac in$ at some $z_i\in(u,v)$ that is not an observation, and exactly $i$ observations in $M_S$ are to the left of $z_i$. $Q$ has one bin over $(u,v)$. So all these $z_i$ are meetings of $Q$, and on $\Omega_1\cap\Omega_2$
$$
m^+-m^-\ge\Bigl(m(Q)+\sum_ST_S\Bigr)-m(Q)=\sum_ST_S .
$$

*Counting.* Call $S$ *good* if $\frac12n|M_S|\le c\le2n|M_S|$, and $|D_Q(u)|$, $|D_Q(v)|$ are less than $C_k\sqrt{|S|/n}$. This is determined by $\mathcal G$. If $S$ is not good, then $\Omega_1\cap\Omega_2$ fails, or the bound for $c$ fails, or the minimizer $Q$ violates (W2). So $\Pr(S\text{ not good})\le C2^{-k}$ with an absolute $C$. By Markov's inequality, with probability at least $1-2C2^{-k}$ the good $S$ have $\sum_{\rm good}\sqrt{|S|}\ge\frac12\sum_S\sqrt{|S|}\ge\frac{\rho_k}2$.
Given $\mathcal G$, the observations in the $M_S$ are independent with density proportional to $f$ on $M_S$. $f_k=1$ there and $|f-f_k|\le\delta_k$. So their joint law is within $2n\delta_k\le2\cdot4^{-k}$ of that of uniform variables. For uniform variables Lemma E applies to each good $S$, with $|S|=2|M_S|$, and the $T_S$ are independent given $\mathcal G$. On the event above
$$
\mathbb E\Bigl[\sum_{\rm good}T_S\Big|\mathcal G\Bigr]\ge\frac{\kappa_{C_k}\sqrt n}{\sqrt2}\cdot\frac{\rho_k}2\ge\frac{\kappa_{C_k}\rho_k}4\sqrt n\ge2k\sqrt n,\qquad\operatorname{Var}\Bigl(\sum_{\rm good}T_S\Big|\mathcal G\Bigr)\le a_2n .
$$
By Chebyshev's inequality the sum is less than half its mean with probability at most $\frac{4\cdot16\,a_2}{\kappa_{C_k}^2\rho_k^2}\le64\cdot2^{-k}$. So
$$
\Pr\bigl(m^+-m^-<k\sqrt{n_k}\bigr)\le C2^{-k}\to0 .\qquad\blacksquare
$$

*Used without proof:* Donsker's theorem, the behaviour of a Brownian bridge near a point, the local limit theorem for binomial variables, Fubini, Fatou. Nothing from other notes.

*For Lean.* The hard points are Donsker's theorem in Lemma D and the random $\theta$ in Lemma A. The final count (Lemma E) needs only binomial estimates.

## 4. What I checked and found right

I derived each of these again.

* The loss depends on $F$ at the knots only. The formulas for $A_0$, $A_i$, $A_r$, and $A_i/h_i^2=\mu$ at stationary knots.
* Fact 1, both cases, also for runs that pass over a gap without a knot in it. The contradiction with [cantor, Lemma 2] for $\mu=0$.
* [cantor, Lemma 2] and its proof. It needs bounded $\varphi_i$ of mean zero and a small cube, and not a monotone density. One null set of $\theta$ serves all $n$.
* Fact 2, with finding 6.
* Item 1: possible for all $k<K$ at once. The number of gaps is fixed first, then their size tends to $0$.
* Item 3: I followed the statement and the proof of [V, Lemma 10] and items 1 to 5 there.
* Item 4: semicontinuity for closed $N$, also for $N$ that contains old gaps.
* End: $P$ with $m^+$ bins uses all its meetings. Dropping knots keeps the mean height. At most three bins or counts per $S$ are lost. $K_P\ge k\sqrt{n_k}$ and $3\#\{S\}\le\sqrt{n_k}$ give $m^+-m^-\ge(k-1)\sqrt{n_k}$ with probability at least $1-2^{1-k}-\frac53 4^{-k}$. This is convergence in probability to $\infty$ along $n_k$.
* $f$ is continuous as a uniform limit, $\int f=1$, and $\frac12\le f\le\frac32$ if $\sum\|g_K\|_\infty\le\frac12$.

**Computed** (a script, not kept in the repository; it is a check of plausibility and not part of a proof).

* The split formula in Lemma D, step 2, and $|\rho|\le2|e|/\kappa$: 20,000 random cases, no violation, error $10^{-13}$.
* Dynamic programming on a grid for one density with a single smooth gap $[0.4,0.6]$, with $30$, $30$, $12$ samples:

| $n$ | Greatest $n\cdot$(restricted minimum minus minimum) | Mean of $\sqrt n\lvert D(\alpha)\rvert$ without a knot in $(0.3,0.4)$ | Share with (W1) at $\alpha$ |
|---:|---:|---:|---:|
| 100 | 0.082 | 0.26 | 0.67 |
| 400 | 0.015 | 0.13 | 0.80 |
| 1600 | 0.012 | 0.067 | 0.83 |

  This fits Lemma D and the claim in 3.6. The first column is not zero, because the grid does not contain the exact meetings and because (W1) can fail.
* Lemma E: $\mathbb ET/\sqrt c$ is about $0.42$ for the exact line at $c=400,1600,6400$, and about $0.06$ for a line shifted by $c^{-1/2}$. Both are stable in $c$.

## 5. What I could not check

* [mean-constant.md](../notes/mean-constant.md), Corollary 4, which item 3 uses through [V]. I read its statement and followed its use. I did not prove it again. The proof in section 3 does not need it.
* The size of $n_k$. No proof gives a bound.
* The claim for a given fat Cantor set, or for all large $n$. Both stay open.
* Nobody but me has checked section 3.
