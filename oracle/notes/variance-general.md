# Variance and limit law of the bin count for general densities

Target: Theorem C of [theorems.md](theorems.md).

**Status.** Written proof. Refereed by two other agents ([A](../reviews/variance-general-referee-a.md): sections 1 to 5, [B](../reviews/variance-general-referee-b.md): Theorem 1, sections 6 to 9). Both found Theorem 1 correct and asked for repairs. The repairs ([section 10](#10-new-arguments-since-the-first-referee-reports)) were reread by both referees and found correct. **What Lean has.** The same limits for every tame density, flat pieces included ([`normalLimit_tame`](../lean/TameBins/NormalAudit.lean), see [normal-limit.md](normal-limit.md)). *Not in Lean:* condition (C) itself, which allows countably many pieces, and the Poisson model.
[Section 9](#9-assumed-heuristic-open) lists what is quoted. Main input: [variance-clt.md](variance-clt.md), written [D].

## 1. Result

Setting and $m^\pm$ as in [general-densities.md](general-densities.md), written [G]. $n$ is fixed. The Poisson model has $N\sim\text{Poisson}(n)$ observations.

**Condition (C).** Up to a null set for $f$, $\{f>0\}$ is, for some decomposition, a countable union of disjoint bounded intervals $S_k$ of two kinds. With $p_k=P(S_k)$:

* *sloping*: $f\in C^1(\overline{S_k})$, and $f$ and $|f'|$ are positive and each varies by at most a factor 2 on $S_k$. Put
$$
f_k=\inf_{S_k}f,\qquad g_k=\inf_{S_k}|f'|,\qquad q_k=\frac{g_k^2|S_k|^3}{f_k}\le p_k,
$$
* *flat*: $f$ is constant on $S_k$, and $S_k$ is a maximal interval of constancy,

and
$$
\sum_{\text{sloping}}\sqrt{p_k\log(2/q_k)}+\sum_{\text{flat}}\sqrt{p_k}<\infty. \tag{C}
$$

Let $p=\sum_{\rm flat}p_k$. The flat pieces are the same in every admissible decomposition, since a sloping piece meets an interval of constancy in a null set. So $p$ is a property of $f$. ($q_k\le p_k$ because $g_k|S_k|\le\sup f-\inf f\le f_k$.)

**Theorem 1.** Let $v\in(0,\infty)$ be the constant of [D, Theorem 4]. Under (C), for fixed $n$ and in the Poisson model:

1. If $p=0$, then for $m=m^\pm$
$$
\operatorname{Var}m\sim v\,n,\qquad \frac{m-\mathbb Em}{\sqrt n}\Rightarrow N(0,v).
$$
2. In general, with independent standard Rayleigh variables $R_k$ (tail $e^{-x^2/2}$), independent of the normal variable,
$$
\frac{m^+-\mathbb Em^+}{\sqrt n}\Rightarrow N\bigl(0,(1-p)v\bigr)+\sum_{\rm flat}\sqrt{p_k}\,\bigl(R_k-\sqrt{\pi/2}\bigr),\qquad
\frac{\operatorname{Var}m^+}n\to(1-p)\,v+p\Bigl(2-\frac\pi2\Bigr),
$$
$$
\frac{m^--\mathbb Em^-}{\sqrt n}\Rightarrow N\bigl(0,(1-p)v\bigr),\qquad \frac{\operatorname{Var}m^-}n\to(1-p)\,v .
$$

**Which densities.**

| Density | (C) |
|---|---|
| $C^1$ on a compact interval, $f>0$, $f'\ne0$ | Yes, finitely many $S_k$ |
| Normal, logistic, exponential, Laplace, Cauchy, Student, Pareto, lognormal, all Gamma, all Beta except the uniform | Yes (Lemma 2) |
| Uniform, step densities with finitely many pieces, or with $\sum\sqrt{p_k}<\infty$ | Yes, $p=1$ |
| Any finite mixture on disjoint intervals of the above | Yes |
| Tail $1/(x\log^ax)$ | Exactly for $a>2$ (proof below). (T) needs only $a>3/2$ |
| $C^1$ on a compact interval, $f>0$, $\{f'=0\}$ a null Cantor set with gaps $G_i$ | No if $\sum\sqrt{\lvert G_i\rvert}=\infty$, since each $S_k$ lies in one gap |

**Comparison with (T).** (C) implies (T): $w_k\le2p_k$, and $\sum p_k^{1/2}<\infty$ gives $\sum p_k^{2/3}<\infty$. **It is strictly stronger**, by the tails with $\frac32<a\le2$. So Theorem C "under a condition no stronger than (T)" is not reached.
I found no counterexample under (T). [Section 8](#8-the-missing-lemma) states what is missing.

*Proof for $1/(x\log^ax)$.* Let $E_j=[2^j,2^{j+1}]$, so $P(E_j)\asymp j^{-a}$. If $a>2$, cut each $E_j$ into a bounded number of $S_k$. Then $|f'|\asymp f/x$ and $|S_k|\asymp x$, so $q_k\asymp p_k\asymp j^{-a}$, and the sum is of order $\sum_jj^{-a/2}\sqrt{\log j}<\infty$.
If $a\le2$, take any decomposition. Far out there are no flat pieces, and $f(2x)<\frac12f(x)$, so each $S_k$ meets at most two of the $E_j$. Hence $\sum_j\sqrt{P(E_j)}\le\sum_j\sum_{k:S_k\cap E_j\ne\emptyset}\sqrt{p_k}\le2\sum_k\sqrt{p_k}$, and the left side is infinite. $\square$

*Why $1/2$.* A stretch on which $n$ observations cannot see the slope and which holds $\nu$ observations has a count of size $\sqrt\nu$, with a standard deviation of the same size. Without any decoupling these add linearly, so they are harmless when $\sum\sqrt{np_k}=O(\sqrt n)$. The logarithm pays for bins that jump across a whole $S_k$.

**Lemma 2.** Let $\{f>0\}$ be an open interval $I$, up to a null set. Let $f$ be $C^1$ with $f'\ne0$ on $I$ except at finitely many points. Let $z\in[-\infty,\infty]$ run through these points and the two ends of $I$, and on each side of $z$ inside $I$ let $f$ and $|f'|$ be monotone near $z$.
Let $E_j$, $j\ge j_0$, be the part of $I$ on this side of $z$ with $2^{-j-1}\le|x-z|\le2^{-j}$ (or $2^j\le|x|\le2^{j+1}$ if $z=\pm\infty$), with $j_0$ so large that no other exceptional point is met. Let $\Lambda_j=\sup_{E_j}(|\log f|+|\log|f'||)$. If
$$
\sum_{j\ge j_0}\sqrt{P(E_j)}\,(1+j+\Lambda_j)<\infty\quad\text{for each }z\text{ and side},
$$
then (C) holds.

*Proof.* Away from the points $z$ finitely many $S_k$ suffice. $E_j$ splits into at most $C(1+\Lambda_j)$ intervals $S$ on which $f$ and $|f'|$ vary by at most a factor 2, by monotonicity. There $\log(2/q)\le C(1+\Lambda_j)+3\log^+(1/|S|)$ and $P(S)\le e^{\Lambda_j}|S|$.
If $|S|\ge e^{-2\Lambda_j-2j}$ then $P(S)\log(2/q)\le C\,P(S)(1+j+\Lambda_j)$. Shorter ones have $P(S)\log(2/q)\le Ce^{-(\Lambda_j+j)/2}$. By Cauchy–Schwarz the sum over the intervals in $E_j$ is at most $C\sqrt{P(E_j)}(1+j+\Lambda_j)+Ce^{-cj}$. $\square$

*Named densities.* Power behaviour at a finite point or in a tail: $P(E_j)\le C2^{-\delta j}$, $\Lambda_j\le Cj$. Normal and exponential tails: $P(E_j)\le e^{-c2^{j}}$, $\Lambda_j\le C4^j$. Lognormal: $P(E_j)\le e^{-cj^2}$, $\Lambda_j\le Cj^2$. Modes, poles and boundary zeros of the named densities are of power type, and a finite nonzero limit of $f$ or $f'$ at an end is harmless.

## 2. Notation and plan

$W=N-nF$ (centered count). Multiply the loss by $n^2$. A bin $B$ of length $h$ costs
$$
\frac{W(B)^2}{h}+n^2\int_B(f-\bar f_B)^2 . \tag{1}
$$
For sloping $S_k$ let
$$
\ell_k=\Bigl(\frac{f_k}{ng_k^2}\Bigr)^{1/3},\quad N_k=nf_k\ell_k,\quad M_k=\frac{|S_k|}{\ell_k}=(nq_k)^{1/3},\qquad N_k\ge M_k^2,\quad N_kM_k=n|S_k|f_k\le np_k . \tag{2}
$$
*Local units:* length $\ell_k$, height $\sqrt{N_k}$ for $W$, cost $nf_k$. The rate of the process is $\lambda\varepsilon^{-2}$ with $\varepsilon=N_k^{-1/2}$, $1\le\lambda\le2$. The bias $b(B)$ of a bin of length $h$ satisfies
$$
\frac{h^3}{12}\le b(B)\le\frac{h^3}3,\qquad b(B)\ge b(B_1)+b(B_2)+\frac{h_1h_2(h_1+h_2)}4 \tag{3}
$$
for a split of $B$ into $B_1,B_2$ of lengths $h_1,h_2$. (Split identity of [G]: the gain is $\frac{h}{h_1h_2}D^2$ with $|D|\ge h_1h_2/2$.) Splitting never raises the bias, for any $f$.

**Plan.** Let $M_k>\log n$ be the *good* sloping intervals, cut into blocks of bounded length. (i) In every block a knot is forced with probability at least $p_0$, **with the same $p_0$ for all $k$, $n$, $f$**. (ii) So blockwise Efron–Stein bounds the variance of their total count by $Cn\sum_{\rm good}p_k$.
(iii) Everything else has a count of $L^2$ norm $o(\sqrt n)$, by (C), except flat pieces. (iv) On finitely many fixed $S_k$ the local limit of [D] applies.

*Limiting minimizers.* On the line the infimum of the loss need not be attained by bounded bins. Example (referee A): $n=2$, mass $0.999$ uniform on $[0,1]$ and an exponential tail of mass $0.001$ from 1, observations $0.5$ and $6$. The bins $[0,1)$, $[1,r)$ have loss (without $\int f^2$) tending to $-0.749$ as $r\to\infty$, and one common bin gives at best $-0.167$.
So knots may lie in $[-\infty,\infty]$. An unbounded bin has height 0 and cost $n^2\int f^2$ (that is 0 if $\int f^2$ is dropped). **It may be occupied, and then counts as one bin.** Knots at observations may use either count. Merge adjacent empty bins, so there are at most $2N+1$ bins.
The contribution $\frac{c}{nh}(\frac cn-2p)$ of an occupied bin tends to $+\infty$ as its length $h\to0$, to $0$ as $h\to\infty$, and is bounded below. So the class is compact along bounded loss, minimizers exist, and their extreme counts are $m^\pm$. These are the *limiting minimizers*.

*Counts.* Bins are charged to the place of their first observation. The rule of [D] for ties is used: extreme count, then lexicographically first. It respects factorization at common knots.

*Sample size.* Lemmas 5 to 9 are for $n\ge n_0$, an absolute constant. Smaller $n$ are absorbed in $C$.

**Lemma 1 (envelope, quoted: (1.1) in [limit-theorem.md](limit-theorem.md), refereed).** If $J$ is an interval with $n|J|\operatorname{Var}_J(f)^2\le P(J)/|J|$, there is $Y_J$, a function of the data in $J$, that bounds the number of bins with first observation in $J$ for all limiting minimizers, and $\|Y_J\|_q\le C_q\sqrt{nP(J)}$ if $nP(J)>4$. Otherwise $Y_J=N(J)$.
Hence, in $L^2$ and for both models,
$$
\|m_J\|_2\le C\sqrt{np_k(1+M_k)}\ \ (J=S_k\text{ sloping}),\qquad \|m_J\|_2\le C\sqrt{np_k}\ \ (J=S_k\text{ flat}),\qquad \|m_J\|_3\le C\sqrt{N_k}\ \ (J\subset S_k\text{ of length }O(\ell_k),\ N_k\ge1). \tag{4}
$$
*Proof of (4).* Pieces of length $\ell_k/2$ satisfy the hypothesis, by (2). There are at most $2M_k+1$ of them. Use Minkowski and Cauchy–Schwarz. If $nP(J)\le4$, $\|N(J)\|_2\le C\sqrt{nP(J)}$. For fixed $n$ split pieces of probability above $\frac12$ first. The comparison behind $Y_J$ is between the first and last knot in $J$, so $f$ outside $J$ is irrelevant, and it never uses $N=n$. So (1.1), stated there for $N=n$, holds in the Poisson model too. $\square$

## 3. A forced knot when $f'$ varies by a factor 2

[D, Lemma A] compares constants $\frac1{12}$ and so needs $f'$ almost constant. The next version does not. All statements are in local units, with $1\le|f'|\le2$ after scaling, sign arbitrary.

Constants, all absolute, chosen in this order:
$$
s=\tfrac14,\ M=4;\quad C_1>204;\quad B_1;\quad R;\quad B_0=M+2+\tfrac{3R}8;\quad\rho,\ \gamma;\quad p_0,\ K_0;\quad D_0;\quad n_0 .
$$
($B_1$, $B_0$, $D_0$ appear in section 4.) In this proof $C$ does not depend on $R$.

**Shape.** With $W,t$ measured from $(\tau,W(\tau-))$, for both $W(t\pm)$:

* (a) $W\ge\min(C_1|t|,M)$ and $W\le M+1$ for $0<|t|\le1$, and $W(\tau)=\varepsilon$,
* (b) $-s(1+\rho)-\gamma\le W\le M+1$ for $1\le|t|\le1+\rho$,
* (c) $|W+s|t||\le\gamma$ for $1+\rho\le|t|\le R$.

**Lemma 3.** Let $\tau$ have the shape property. Every cheapest chain of knots from a knot in $[-R,-2]$ to one in $[2,R]$ contains $T=(0,0)$, that is $\tau$ with its left count.

*Proof.* Suppose not. Let $-a_0,b_0$ be the last knot $\le-1-\rho$ and the first $\ge1+\rho$. *Inside* knots have $|t|<1$, *ring* knots $1\le|t|<1+\rho$. The **comparator** has knots $-a_0,-(1+\rho),T,1+\rho,b_0$, where $\pm(1+\rho)$ is dropped if it is closer than $\gamma$ to the outer knot. By (c) its noise is at most $s^2(a_0+b_0)+C\gamma$.
Its bias to the right of $T$ is at most $b[0,1+\rho]+b[1+\rho,b_0]+C\gamma$. The derivative of $b$ in an end point is at most $4h^2$.

*Case 1, no inside knot.* A bin $[-a,b]$ with $a,b\ge1$ contains $0$. Its ends are ring knots or $-a_0,b_0$. From a ring knot $b$ to $b_0$ the chain rises by at least $-s(1+\rho)-\gamma+sb_0-\gamma$ in absolute value, so its noise there is at least $s^2(b_0-b)-C(\rho+\gamma)$. So the comparator has at most $s^2(a+b)+C(\rho+\gamma)$ more noise.
By (3) its bias is lower by at least $\frac{ab(a+b)}4-C(\rho+\gamma)\ge\frac{a+b}4-C(\rho+\gamma)$. Since $s^2=\frac1{16}<\frac14$ and $a+b\ge2$, the comparator is cheaper.

*Case 2, inside knots.* By (a) their heights are positive. Let $P$ be the highest, with height $y>0$. By Cauchy–Schwarz the noise from $P$ to $(b_0,W(b_0))$ is at least
$$
\frac{(y+sb_0-\gamma)^2}{b_0+1}\ge s^2(b_0-1)+sy-C\gamma(1+y).
$$
The bias on the right is at least $b[1+\rho,b_0]-C\rho$, and the comparator has at most $\frac{(1+\rho)^3}3$ more. So the chain exceeds the comparator by at least $sy-s^2-\frac13-C(\rho+\gamma)(1+y)$ on each side. Hence $y<\frac52<M$, and by (a) every inside knot has $|t|\le a_*$, where $C_1a_*\le y$.

*Step (i): the neighbours are low.* Repeat with $|t|\le a_*$. The noise on the right is at least $\frac{(y+sb_0-\gamma)^2}{b_0+a_*}\ge s^2b_0+sy-Ca_*-C\gamma$, and the bias at least $b[0,1+\rho]+b[1+\rho,b_0]-C(a_*+\rho)$. The errors in $a_*$ are at most $\frac s2y$, since $a_*\le y/C_1$ and $C_1>204$. So each side exceeds the comparator by at least
$$
\tfrac s2y+\text{extra}-\sigma,\qquad \sigma=C(\rho+\gamma),\qquad\text{extra}\ge0 .
$$
Optimality gives $y\le C\sigma$ and extra $\le2\sigma$ on both sides. The extra terms are:

* If the last inside knot is followed by $b_0$, the bin crosses $1+\rho$, and (3) gives extra $\ge\frac14(b_0-1-\rho)-C\sigma$. So $b_0\le1+C\sigma$, and the height there is $-sb_0\pm\gamma\le-\frac s2$.
* Let it be followed by a ring knot at $c$ with height $-sc+z$, and suppose $z\ge\frac s2$. By (b) and $s(1+\rho)<\frac12$, $z\le M+2$. With $D=b_0-c>0$, possibly very small,
$$
\frac{(sc-z)^2}c+\frac{(sD+z)^2}D=s^2b_0+z^2\Bigl(\frac1c+\frac1D\Bigr)\ge s^2b_0+\frac{z^2}{1+\rho} .
$$
  The true noise from $P$ over $c$ to $b_0$ is at least $\frac{(y+sc-z)^2}{c+a_*}+\frac{(sD+z-\gamma)_+^2}D$. Apply the identity with $z-\gamma$ for $z$. The first square then changes by at most $C(y+\gamma+a_*)$, as $z$ is bounded, and $1/D$ occurs in no error term. So extra $\ge\frac{(z-\gamma)^2}{1+\rho}-C(a_*+y+\gamma)\ge\frac{s^2}{16}$, which is impossible for small $\sigma$. Hence $z<\frac s2$ and the height is at most $-sc+\frac s2\le-\frac s2$.

So the right neighbour of the inside knots is $(b',-h')$ with $1\le b'\le2$, $\frac s2\le h'\le1$. The left one is $(-a',-h)$ with the same bounds.

*Step (ii): replace all inside knots by $T$.* The noise on the right falls by at least
$$
\frac{(y+h')^2}{b'+a_*}-\frac{h'^2}{b'}\ge\frac{2yh'}{b'+a_*}-h'^2a_*\ge\frac s3y-a_* ,
$$
and the bias rises by at most $16a_*$. The same holds on the left. The total saving is at least $2y\bigl(\frac s3-\frac{17}{C_1}\bigr)>0$ for $C_1>204$. This also covers the single inside knot $(0,\varepsilon)$, where $a_*=0$ and $y=\varepsilon$. So the chain was not cheapest. $\square$

*Remark.* The same proof works with any fixed factor $\Lambda$ in place of 2, with $M$ and $C_1$ depending on $\Lambda$.

*Numerical check.* Exact shortest paths over about 900 candidate knots satisfying (a) to (c) with (a) nearly sharp, $R=8$, $f'$ switching between 1 and 2 at random places at random frequencies, 150 cases per row, $\rho=0.005$, $\gamma=0.0005$. $T$ was forced, with a strict margin, in all cases for $C_1=5,30,300,3000$, and also for $C_1=300$, $\gamma=0.02$. For $C_1=1$ in 58 of 150.

**Lemma 4 (probability, Poisson model).** There are absolute $p_0>0$, $K_0$ such that for $N_k\ge K_0$ any interval of length $\frac14\ell_k$ whose $R\ell_k$-neighbourhood lies in $S_k$ contains an observation with the shape property with probability at least $p_0$.

*Proof.* [D, Lemma B]. It uses only $\frac12\le\lambda\le2$: at most one such observation per interval by (a), the Mecke formula, a submartingale for the start on either side (probability $\ge c\varepsilon$ each), then Donsker's theorem and a tube around a piecewise linear path. After the time change $\int\lambda$ the tubes come from a compact family, so the bound is uniform in $\lambda$. $\square$

## 4. Decoupling in good intervals

Let $d=d_n=D_0(\log n)^{1/3}$. *Good:* sloping with $M_k>\log n$. Then $N_k\ge\log^2n$. Cut good $S_k$ into blocks of length $(2R+4)\ell_k$. *Inner* blocks are those at distance more than $2d\ell_k$ from the ends of $S_k$. $\mathcal J$ is the ordered set of all inner blocks.

**Lemma 5 (no long bins).** In both models, for $D_0$ large, with probability at least $1-Cn^{-9}$ no bin of a limiting minimizer contains an interval of length $d\,\ell_k$ in a good $S_k$. **No assumption on $f$ outside $S_k$ is used.**

*Proof.* With probability $1-Cn^{-9}$ all intervals $I\subset\mathbb R$ satisfy
$$
W(I)^2\le C\bigl(nP(I)\log n+\log^2n\bigr). \tag{5}
$$
Let a bin of height $H_0$ contain $Q\subset S_k$ of length $d\ell_k$. Insert the points that cut off the outer quarters of $Q$, and the midpoint. The two middle parts $Q_1,Q_2$ have length $\frac d4\ell_k$. The outer parts $B'$ contain a quarter of $Q$, so $nP(B')\ge\frac d4N_k\ge\log n$. On a part $E$ of the bin the change of cost is exactly
$$
\frac{W(E)^2}{|E|}-n^2|E|\,(H_0-\bar f_E)^2 . \tag{6}
$$
*Middle parts.* Their noise is at most $Cnf_k\log n$. Their old terms sum to at least $\frac12n^2|Q_1|(\bar f_{Q_1}-\bar f_{Q_2})^2\ge cd^3nf_k$. If $H_0\ge4f_k$ they also sum to at least $\frac18n^2d\,\ell_kH_0^2$.

*An outer part.* Its noise is at most $Cn\bar f_{B'}\log n$.

* If $\bar f_{B'}\le16f_k$ this is at most $C nf_k\log n$, a small part of $cd^3nf_k$ for $D_0$ large.
* If $\bar f_{B'}>16f_k$ and $H_0\le\frac12\bar f_{B'}$, the old term of $B'$ in (6) is at least $\frac14n\bar f_{B'}\cdot nP(B')\ge\frac d{16}N_k\,n\bar f_{B'}$, which is larger than the noise since $N_k\ge\log^2n$.
* If $\bar f_{B'}>16f_k$ and $H_0>\frac12\bar f_{B'}\ge8f_k$, the middle parts save at least $\frac1{32}n^2d\ell_k\bar f_{B'}^2\ge\frac d2N_k\,n\bar f_{B'}$, using $\bar f_{B'}\ge16f_k$. This is again larger.

Each outer noise is a small fraction of the saving, so the middle parts can pay for both. So the total change is negative. If the bin is unbounded, then $H_0=0$, occupied or not. (6) holds for its bounded parts, and an unbounded $B'$ keeps height 0 and does not change. $\square$

**Decoupling blocks.** For $j\in\mathcal J$ let $S_j$ be the event: an observation $\tau_j$ in the central interval has the shape property, $|W|\le B_0$ in the block, and outside the block outward increments are at most $B_1+s'$ at distance $s'$, up to distance $2d$.

**Lemma 6.** On $S_j$ and the event of Lemma 5, every limiting minimizer has the knot $(\tau_j,W(\tau_j-))$.

*Proof.* If no knot lies in $[2,R]$ (from $\tau_j$), a bin contains it. By Lemma 5 this bin lies inside $S_k$ and within the range of the guards. Split it at the midpoint of $[2,R]$, at distances $A_1,A_2\ge\frac{R-2}2$ from its ends. As in [D, Lemma C] the difference of height and chord is at most $2B_0+B_1+2\min(A_1,A_2)<\frac12A_1A_2$, since one can take $B_0=M+2+\frac{3R}8$. So the split gains, by (3). The same holds in $[-R,-2]$. Apply Lemma 3. $\square$

**Lemma 7.** In the Poisson model the probability that none of $u$ consecutive blocks of $\mathcal J$ satisfies $S_j$ is at most $Ce^{-c\sqrt u}$. The same holds for blocks that satisfy it for the data and for the data with one other piece of the line resampled.

*Proof.* [D, Lemma D]: guards truncated at $\sqrt u$ blocks fail beyond with probability at most $Cue^{-c\sqrt u}$, and blocks $2\sqrt u+1$ apart are independent trials with success probability at least $p_0/2$. Guards stay inside their own $S_k$. Consecutive blocks of $\mathcal J$ may lie in different $S_k$. $\square$

*For fixed $n$* the same bound holds for one data set with an extra factor $O(\sqrt n)$. Lemma 6 is deterministic, and (5) is Bernstein's inequality in both models.

## 5. The variance bound

For a set $\mathcal K$ of good intervals let $Y_{\mathcal K}=\sum m_j$ over the inner blocks $j$ in $\mathcal K$.

**Proposition 8.** In the Poisson model $\operatorname{Var}Y_{\mathcal K}\le C\,n\sum_{k\in\mathcal K}p_k+C$, with an absolute $C$.

*Proof.* There are finitely many good $S_k$, because $p_k\ge q_k>n^{-1}\log^3n$. Use Efron–Stein with these independent pieces: each inner block, and each *gap*, that is each maximal interval outside the inner blocks (it may contain infinitely many bad $S_k$, flat pieces, poles, whatever). Resample piece $i$. Let $A_i$ be the set of inner blocks from the nearest block on the left of $i$ that is decoupling for both data sets to the nearest on the right, both included. If there is none on a side, $A_i$ extends to the end of $\mathcal J$ there.
Off an event of probability $Cn^{-9}$, Lemma 6 and factorization show that the two minimizers agree outside $A_i$. On that event use $m\le N$. The total error is $O(1)$, as there are at most $n$ blocks. Write $|i-j|$ for the number of inner blocks strictly between $i$ and $j$. If $j\in A_i$, none of these is decoupling for both data sets. By Lemma 7, Hölder and (4),
$$
\bigl\|Y-Y^{(i)}\bigr\|_2\le\sum_{j\in\mathcal K}\Pr(j\in A_i)^{1/6}\,\bigl(\|m_j\|_3+\|m_j^{(i)}\|_3\bigr)\le C\sum_je^{-c\sqrt{|i-j|}}\sqrt{N_{k(j)}} .
$$
Square, use Cauchy–Schwarz and sum over $i$. Two gaps are separated by at least one inner block, so at most two gaps and three blocks $i$ have a given distance from $j$. So $\sum_ie^{-c\sqrt{|i-j|}}\le C$, and
$$
\operatorname{Var}Y_{\mathcal K}\le C\sum_{j}N_{k(j)}+C\le C\sum_{k\in\mathcal K}M_kN_k+C\le Cn\sum_{k\in\mathcal K}p_k+C .\qquad\square
$$

This is the bound "a region $R$ contributes at most $CnP(R)$", for regions made of good intervals. **What lies between them does not matter**, since only counts in $\mathcal K$ are compared.

**Lemma 9 (the rest).** Let $Z$ count the bins with first observation outside $\mathcal J$ and outside the flat pieces. Then $\|Z\|_2=o(\sqrt n)$, in both models.

*Proof.* End zones of good $S_k$ have length $O(d)$ in local units, so by (4) and (2) they contribute at most
$$
C\sum_{\rm good}d\sqrt{N_k}\le C\sum_{\rm good}d\sqrt{\frac{np_k}{M_k}}\le C\,\frac{(\log n)^{1/3}}{(\log n)^{1/2}}\sqrt n\sum_k\sqrt{p_k}=o(\sqrt n).
$$
For the others $nq_k=M_k^3\le\log^3n$, so $\log(2/q_k)\ge\frac12\log n$ for large $n$. By (4) they contribute at most
$$
C\sqrt n\sum_{k:\,q_k\le n^{-1}\log^3n}\sqrt{p_k(1+\log n)}\le C\sqrt n\sum_{k:\,q_k\le n^{-1}\log^3n}\sqrt{p_k\log(2/q_k)} .
$$
Every $q_k$ is positive, so the sum tends to zero by (C) and dominated convergence. $\square$

This is the only place where (C) is used for sloping pieces.

## 6. The limit in the Poisson model, $p=0$

Fix finitely many sloping $S_k$, $k\le k_0$. They are good for large $n$, with $M_k\asymp n^{1/3}$. For fixed $r$ let $m_j^{(r)}$ be the count in block $j$ for the problem on the blocks $j-r,\dots,j+r$ with forced end knots, and $U_r=\sum m_j^{(r)}$ over inner blocks with $k\le k_0$ whose window lies in $S_k$.

1. *Truncation.* Lemma 3 and the proof of Lemma 6 hold for a window problem without Lemma 5, because its bins stay in the window. With Lemma 7 and (4), $\|m_j-m_j^{(r)}\|_2\le\epsilon_r\sqrt{N_k}$, where $\epsilon_h=C(e^{-c\sqrt h}+n^{-3/2})$. The last term comes from Lemma 5 and Hölder. Let $D_j=m_j-m_j^{(r)}$ and let $N_*$ be the largest $N_k$, $k\le k_0$. Then $|\operatorname{Cov}(D_i,D_j)|\le C\epsilon_rN_*$ always.

   Let $i<j$ be separated by $h>4r$ inner blocks. Let $x_m$ be a block boundary with at least $\frac h2-1$ inner blocks on either side of it up to $i$ and $j$. Consider the problems on $(-\infty,x_m]$ and on $[x_m,\infty)$ with a forced knot at $x_m$, and let $D_i^-$, $D_j^+$ be the same differences with $m_i$ taken from the left and $m_j$ from the right problem. The windows of radius $r$ do not reach $x_m$. So $D_i^-$ and $D_j^+$ depend on disjoint data and are independent.
   A block between $i$ and $x_m$ that decouples the full problem decouples the left problem too, because cutting the line only removes guard conditions, and Lemma 5 holds for the left problem with the same proof. So $m_i$ agrees in both problems unless there is no such block, and $\|D_i-D_i^-\|_2+\|D_j-D_j^+\|_2\le C\epsilon_{h/3}\sqrt{N_*}$. Hence $|\operatorname{Cov}(D_i,D_j)|\le C\epsilon_{h/3}N_*$, also near the ends of $S_k$ and for blocks in different $S_k$.
   There are $O(n^{1/3})$ blocks and $N_*=O(n^{2/3})$, so for fixed $k_0$
$$
\limsup_n\frac1n\operatorname{Var}\Bigl(\sum_jD_j\Bigr)\le\delta_r,\qquad\delta_r\to0 . \tag{7}
$$
2. *CLT for $U_r$.* For fixed $r$ it is a sum of $\asymp n^{1/3}$ variables with dependence range $2r$ and third moments $O(N_k^{3/2})$. So it is asymptotically normal as soon as its variance is of order $n$, by the classical theorem for $m$-dependent arrays.
3. *Variance of $U_r$.* Let $x_n\to x\in\overline{S_k}$. The window problem at $x_n$ converges to the Brownian window problem with the parameters $f(x),f'(x)$: $f'$ is continuous, so by (1) the bias of a bin is $\frac1{12}n^2f'(x)^2h^3(1+o(1))$ in physical length $h$. The scaled counts converge jointly in law to local times, with uniformly integrable squares by (4).
   This is [D, section 8], in the direct form of [variance-referee-b.md](../reviews/variance-referee-b.md), issue 7, which is stated for arbitrary places $x_n$. So $\operatorname{Cov}(m_j^{(r)},m_{j+h}^{(r)})/N_k$ converges uniformly in the place of $j$, to a function of $f(x),f'(x),r,h$. As $r\to\infty$ the sum over $h$ tends to the integrated covariance of $\mu$. By Brownian scaling this is $v\,nf(x)\,dx$ for the blocks in $dx$. Hence
$$
\lim_{r\to\infty}\lim_{n\to\infty}\frac{\operatorname{Var}U_r}n=v\sum_{k\le k_0}p_k .
$$
4. *Conclusion.* $m=U_r+\sum_jD_j+Y_{\{k>k_0\}}+Z+(\text{blocks near ends})$. The last term has $L^2$ norm $O_r(n^{1/3})$. By (7), Proposition 8 and Lemma 9 the terms after $U_r$ have variance at most $\bigl(2\delta_r+C\sum_{k>k_0}p_k+o(1)\bigr)n$. Let $n\to\infty$, then $r\to\infty$, then $k_0\to\infty$. $\square$

## 7. Flat pieces and fixed $n$

### Flat pieces

Let $S=[\alpha,\beta]$ be flat with height $a$ and probability $p_S$.

Let $\lambda$ be the line from $(\alpha,W(\alpha))$ to $(\beta,W(\beta))$. For $0<\omega<|S|/8$ let $S_\omega=[\alpha+\omega,\beta-\omega]$ and
$$
\Omega_\omega=\sup\bigl\{|W(x)-W(y)|:|x-y|\le2\omega,\ x\text{ within }2\omega\text{ of }\alpha\text{ or }\beta\bigr\}+\frac{\omega}{|S|}\,|W(\beta)-W(\alpha)| .
$$
$W/\sqrt n$ converges to a time-changed Brownian motion (Poisson model) or bridge (fixed $n$), with continuous paths. So $\Omega_\omega/\sqrt n$ is small in probability if first $n\to\infty$ and then $\omega\to0$. **Nothing else about the model is used in Lemma 10**, so it holds for fixed $n$ as well.

**Lemma 10.** Let $u=nA-nF$ for a limiting minimizer. For fixed $\omega$, as $n\to\infty$,
$$
\sup_{S_\omega}|u-\lambda|\le\Omega_\omega+o_P(\sqrt n),\qquad\int_{S_\omega}(u'-\lambda')^2\le C_S\,\Omega_\omega^2+o_P(n).
$$

*(An earlier version claimed this on all of $S$. Near an end that is not proved, and it should fail: the bin across $\alpha$ should reach about one local unit into $S$ and cost order $n$ there.)*

*Proof.* *Knots near the ends.* Let $\delta>0$. $f$ is not constant on $(\alpha-\delta,\alpha+\delta)$, so this interval has a fixed finite partition into intervals $J$ whose averages $\bar f_J$ are not all equal. If a bin of height $H_0$ contains $(\alpha-2\delta,\alpha+2\delta)$, insert this partition. By (6) the cost changes by at most
$$
-n^2\min_c\sum_J|J|(c-\bar f_J)^2+O_{P,\delta}(n)<0\quad\text{for large }n,
$$
since all parts have length bounded below. This needs no $f\in L^2$. So with probability tending to one there are knots within $2\delta$ of $\alpha$ and of $\beta$, for every $\delta$.

*Choice of $l$ and $b$.* Let $l$ be the first knot in $[\alpha,\alpha+\omega)$. If there is none, let $l$ be the last knot before $\alpha$. In the second case $l\to\alpha$ in probability. Define $b$ in the same way at $\beta$. Put $E_1=[l,\alpha)$ if $l<\alpha$ and $E_2=[\beta,b)$ if $b>\beta$, otherwise empty, and $e_i=P(E_i)-a|E_i|$.
Let $H_1$ be the height of the chord over $[l,b]$. The claim is
$$
e_i=o_P(n^{-1/2}),\qquad H_1=a+O_P(n^{-1/2}),\qquad n^2\int_l^b(H-H_1)^2=o_P(n). \tag{8a}
$$

*Case 1: $l,b\in S$.* Then $e_i=0$, and the third term is zero by strict convexity, since the chord has no bias.

*Case 2: at least one of them is outside $S$, and there is a knot in $S$.* Let $l<\alpha$. The next knot $r\in S$ has $r-\alpha\ge\omega$. Let $H_0$ be the height of $[l,r)$. Inserting the knot $\alpha$ does not gain, so by (6)
$$
n^2|E_1|(H_0-\bar f_{E_1})^2+n^2(r-\alpha)(H_0-a)^2\le G,\qquad G=\frac{W(E_1)^2}{|E_1|}+O_P(n). \tag{8b}
$$
$G$ may be much larger than $n$, since $l$ depends on the data. But $\sqrt{|E_1|G}\le|W(E_1)|+O_P(\sqrt{n|E_1|})=o_P(\sqrt n)$, because $l\to\alpha$. So $|E_1||H_0-\bar f_{E_1}|$ and $|E_1||H_0-a|$ are $o_P(n^{-1/2})$, and hence $e_1$ is.
From $H_0(r-l)=a(r-l)+e_1+O_P(n^{-1/2})$ and $r-l\ge\omega$ we get $H_0=a+O_P(n^{-1/2})$. The other end is symmetric, with the last knot of $S$, which is at most $\beta-\omega$ if $b>\beta$. Then $H_1=a+O_P(n^{-1/2})$ in the same way.
Replace all knots strictly between $l$ and $b$ by the chord. On $E_1$ the cost changes by
$$
n^2|E_1|\,(H_1-H_0)(H_1+H_0-2\bar f_{E_1})=n^2\,O_P(n^{-1/2})\cdot o_P(n^{-1/2})=o_P(n),
$$
and $n^2|E_1|(H_i-a)^2=o_P(n)$ for $i=0,1$. The same holds on $E_2$. By optimality $n^2\int_l^b(H-a)^2\le n^2\int_l^b(H_1-a)^2+o_P(n)$. $H$ has mean $H_1$ on $[l,b]$, so the difference of these integrals is $n^2\int_l^b(H-H_1)^2$.

*Case 3: no knot in $S$.* One bin $[l,b)$ contains $S$, and $H_0=H_1$. Insert $\alpha$ **alone**. The right part has length at least $|S|$, so its noise is $O_P(n)$, and
$n^2|E_1|(H_0-\bar f_{E_1})^2\le\frac{W(E_1)^2}{|E_1|}+O_P(n)$. As before $|E_1||H_0-\bar f_{E_1}|=o_P(n^{-1/2})$. Then insert $\beta$ **alone** (instead of $\alpha$), to get the same for $E_2$. (Both at once would put $W(E_2)^2/|E_2|$ into the bound for $E_1$, which is useless if $|E_2|\ll|E_1|$.) So $e_i=|E_i|(H_0-a)+o_P(n^{-1/2})$, and
$$
(H_0-a)(b-l)=e_1+e_2+O_P(n^{-1/2})\ \Longrightarrow\ (H_0-a)\,|S|=O_P(n^{-1/2}).
$$
This gives (8a).

*Conclusion.* Let $u_1$ be the curve of the chord over $[l,b]$. On $S\cap[l,b]\supset S_\omega$ it is a line, and by (8a) and Cauchy–Schwarz $|u-u_1|=o_P(\sqrt n)$ and $\int(u'-u_1')^2=o_P(n)$ there. If $l<\alpha$ then $u_1(\alpha)=W(l)+n(H_1-a)|E_1|-ne_1=W(\alpha)+o_P(\sqrt n)$.
If $l\in[\alpha,\alpha+\omega)$ then $u_1(l)=W(l)$, and $|W(l)-\lambda(l)|\le\Omega_\omega$ (the last term of $\Omega_\omega$ is the change of $\lambda$ over distance $\omega$). The same holds at $\beta$. So the two lines differ by at most $\Omega_\omega+o_P(\sqrt n)$ at two points at least $\frac34|S|$ apart, with $S_\omega$ between them. This bounds the difference of values and of slopes on $S_\omega$. $\square$

**Count.** *For every density*, $m^+$ uses every meeting of $W$ and $u$: at a meeting $z=0$ in the split identity (1) of [G], so a knot there costs nothing. Then $W-u$ falls strictly inside an occupied bin, so the bin has exactly one upcrossing by a jump with $-1\le W_--u\le0$. So the number of bins with first observation in $S_\omega$ equals the number $\Sigma$ of these jumps in $S_\omega$ up to 2.

*Limit law.* The argument is the same in both models. Scale $W,u,\lambda$ by $\sqrt{np_S}$ and $S$ to $[0,1]$, marked by a bar. Limits are taken in the order $n\to\infty$, $\omega\to0$, $\eta\to0$.

1. *Strips.* The bins with first observation in $S\setminus S_\omega$ have $L^2$ norm at most $C\sqrt{na\omega}+C$ by Lemma 1, whatever the curve is there.
2. *Energy.* Fix $\zeta>0$. By Lemma 10 $S_\omega$ can be divided into a number $K=K(\zeta)\ge2$ of equal parts such that each has scaled energy at most 1, except with probability $\zeta$ in the limit $n\to\infty$, $\omega\to0$: the energy of $\lambda$ is spread evenly, and the rest is at most $C\Omega_\omega^2/n+o_P(1)$.
3. *Fixed width.* Apply [mean-constant.md](mean-constant.md), Corollary 4, on each part, for all curves of energy at most 1 at once. With $\rho_\eta$ the mollifier there,
$$
\Bigl|\frac{\Sigma}{\sqrt{np_S}}-\int_{\bar S_\omega}\rho_\eta(\bar W-\bar u)\,dt\Bigr|\le R_K\bigl(\eta^{1/14}+n^{-1/2}/\eta\bigr),\qquad\mathbb ER_K\le C_K .
$$
   For fixed $n$ the error variable of each part is nonnegative and depends on at most half of the data, so conditioning on $N=n$ costs a constant factor.
4. *Change of curve.* Replacing $\bar u$ by $\bar\lambda$ costs at most $C\eta^{-2}\Omega_\omega/\sqrt n+o_P(1)$, and $\bar S_\omega$ by $[0,1]$ at most $C\omega/(\eta|S|)$. Both vanish for fixed $\eta$ as $n\to\infty$, $\omega\to0$.
5. $\int_0^1\rho_\eta(\bar W-\bar\lambda)\,dt$ is a continuous function of the path on $S$. Its limit is the same integral for a standard Brownian bridge, in both models. As $\eta\to0$ it tends to the local time at 0. Last let $\zeta\to0$.

So in the Poisson model and for fixed $n$, for every $p$,
$$
\frac{m^+_S}{\sqrt{np_S}}\Rightarrow L_S=\text{local time at }0\text{ of a standard Brownian bridge},\qquad \Pr(L_S>x)=e^{-x^2/2}, \tag{8}
$$
and $m_S^+/\sqrt{np_S}$ differs from the integral in item 5 by a term that is small in probability, $n\to\infty$ first, then $\eta\to0$. $L_S$ is a standard Rayleigh variable, and a function of the bridge of $W$ on $S$.

For $m^-$ drop all knots between the first and the last one in $S$. This is free, since they lie on one line. So $m^-_S\le3$. Squares are uniformly integrable, by Lemma 1 with exponent 3.

**Assembly.** $m^+=U_r+\sum_{\text{flat},k\le k_0}m^+_{S_k}+\text{rest}$. The flat pieces with $k>k_0$ have $L^2$ norm at most $C\sqrt n\sum_{\text{flat},k>k_0}\sqrt{p_k}$. The rest is as in section 6. $U_r$ uses only data in sloping pieces, so it is independent of the paths on the flat ones, and the limits (8) are functions of $W$ on disjoint intervals. This proves the Poisson version of Theorem 1.
**There is no interaction at the ends of a piece in the limit**: by Lemma 10 the curve is tied to $\lambda$ up to $o_P(\sqrt n)$ inside $S$, and the strips hold few bins. For finite $n$ the interaction is large. The curve misses $W(\alpha)$ by about $n^{1/3}$, and a level shift $y$ (scaled) changes a local time by about $\sqrt y$, so the relative error should decay only like $n^{-1/12}$ (referee B, heuristic).

**Simulation (referee B).** $f=4x$ on $[0,\frac12]$, $f=2$ on $[\frac12,\frac34]$, so $p=\frac12$. Fixed $n$, standard errors in brackets. With $v$ between 0.35 and 0.39 the theorem gives 0.175 to 0.195 for $m^-$ and 0.39 to 0.41 for $m^+$.

| $n$ | Samples | $\operatorname{Var}m^-/n$ | $\operatorname{Var}m^+/n$ | Covariance of the two parts of $m^+$, over $n$ |
|---:|---:|---:|---:|---:|
| 300 | 4000 | 0.168 (0.004) | 0.357 (0.008) | 0.002 |
| 1000 | 2700 | 0.178 (0.005) | 0.385 (0.011) | 0.007 |
| 4000 | 800 | 0.180 (0.009) | 0.396 (0.021) | 0.008 |

*Caveats.* The fits are not certified optimal, $v$ is known only from simulation, and the mean of the flat part is still 20% below the birthday value at $n=4000$ (44.8 against 55.7, the exact mean for 2000 days). The table does not separate $2-\frac\pi2$ from $v$.

### Fixed $n$

(8) and Lemma 1 hold for fixed $n$ directly, for every $p$. **(8) is not obtained by conditioning the Poisson statement**: $m_S^+$ depends on all data, so small probabilities would be multiplied by $\sqrt n$. Only the paths on the flat pieces are conditioned below. If $p=1$ this is all, since the bridges on different $S$ are independent of each other and of the counts $N(S_k)$. Otherwise let $S_1$ be sloping.

1. *Drift invariance.* By (5) of [D] the limit of $m_j^{(r)}$ is a function of the bridge of $W$ on its window. So $\operatorname{Cov}(m_j^{(r)},N(\text{window}))=o(N_k)$, uniformly in $j$, and $\operatorname{Cov}(U_r,N)=o(n)$. With item 2 of section 6 applied to linear combinations, $(U_r-\mathbb EU_r)/\sqrt n$ and $(N-n)/\sqrt n$ are asymptotically independent normal.
2. *Main term.* Let $Q\subset S_1$ be an interval of probability $\theta$ and $U'$ the part of $U_r$ whose windows miss $Q$. Given $N=n$, the law of $(U',N(Q^c),\text{paths on flat pieces})$ has the weight $\Pr(N(Q)=n-N(Q^c))/\Pr(N=n)$. It is bounded by $C\theta^{-1/2}$ and converges uniformly to a function of $(N(Q^c)-\mathbb EN(Q^c))/\sqrt n$.
   This variable is asymptotically independent of $U'$ and of the bridges in (8). So the limit law is not changed. By the last statement after (8), used at fixed $n$, the paths may be replaced by the counts $m_{S_k}^+$. The bounded weight preserves uniform integrability of squares. $U_r-U'$ uses data of probability at most $2\theta$ for large $n$, so conditioning costs a constant factor and $\mathbb E[(U_r-U'-c)^2\mid N=n]\le C\theta n+o(n)$.
3. *Variance of the rest given $N=n$.* $Z$ and the flat pieces with $k>k_0$ are sums of envelopes, each on data of probability at most $\frac12$. For $Y_{\{k>k_0\}}$ and $\sum D_j$ cut at the midpoint $x_0$ of $S_1$. Let $Y^L$ be the same sum for the problem on $(-\infty,x_0]$ with a forced knot at $x_0$, over blocks further than $\log^3n$ blocks from $x_0$, and $Y^R$ likewise.
   By Lemmas 6 and 7, $Y=Y^L+Y^R$ up to these blocks, except with probability $O(n^{-8})$ (after conditioning $O(n^{-7})$, and there $m\le n$). The omitted blocks have $L^2$ norm $O(n^{1/3}\log^3n)$. Proposition 8 and (7) hold for the restricted problems, with the same proof. $Y^L$ uses data of probability at most $1-\frac{p_1}4$, so $\mathbb E[(Y^L-\mathbb EY^L)^2\mid N=n]\le C(p_1)\operatorname{Var}Y^L$.

So for fixed $n$ the decomposition holds with the same limits, first $n\to\infty$, then $\theta\to0$, $r\to\infty$, $k_0\to\infty$. Limit law and second moments agree with the Poisson model. Convergence of second moments around the Poisson means gives $\mathbb E[m\mid N=n]-\mathbb Em=o(\sqrt n)$ and the variance. $\blacksquare$

## 8. The missing lemma

To replace (C) by (T), or by nothing, one needs for the *middle and small* intervals $\mathcal B_n=\{k:M_k\le\log n\}$
$$
\operatorname{Var}\sum_{k\in\mathcal B_n}m_{S_k}=o(n)\quad\text{and the same decoupling across them.} \tag{9}
$$
Their expected number of observations is $n\sum_{\mathcal B_n}p_k=o(n)$, so (9) follows from the heuristic bound $CnP(R)$. Two separate things are missing.

**Lemma X (wanted).** *There is an absolute $C$ such that for every density, every $n$ and every fixed point $x$ in an interval with $nP\ge1$ on which $f$ varies by a factor 2: if $[l,r)$ is the bin of the minimizer that contains $x$, then the noise of a split at $x$,*
$$
\frac{r-l}{(x-l)(r-x)}\bigl(W(x)-\operatorname{chord}_{[l,r]}W(x)\bigr)^2,\qquad\text{has mean at most }C\,nf(x).
$$
For a bin fixed in advance on which $f$ is comparable to $f(x)$ this is a $\chi^2_1$ variable times about $nf(x)$. The union over all scales of $l$ and $r$ costs an iterated logarithm. If the fixed bin reaches into a pole the mean can be much larger than $nf(x)$, so Lemma X must also use that the bin is optimal. Lemma 5 deals with both by asking $M_k>\log n$.

**Lemma X alone would not weaken (C).** With Markov's inequality it bounds the probability that a bin covers $D$ local units around one $x$ by $CD^{-3}$. In an interval with $M_k\approx K$ all blocks fail to decouple with probability at most about $K^{-3}$. But these failures depend on the whole sample, so for different $k$ they are not independent, and nothing decays in the number of consecutive intervals. Lemma 7 and Proposition 8 need that decay.

**Lemma X′ (wanted, enough for this step).** *There are absolute $K$, $C$ such that, in the Poisson model, among any $u$ consecutive intervals with $M_k\ge K$ the probability that none contains a block with $S_j$ whose point $(\tau_j,W(\tau_j-))$ is a knot of every limiting minimizer, for the data and for the data with one other piece resampled, is at most $C(1+u)^{-C'}$, with $C'$ a large absolute constant. The same holds for the half-line problems of section 6.*
(For the local event $S_j$ alone this is Lemma 7, which does not help without Lemma 5.)
A version of Lemma X conditional on the data in the other intervals would be one way to it. Given Lemma X′, sections 4 and 5 would treat all $k$ with $M_k\ge K$ and (C) would weaken to $\sum\sqrt{p_k}<\infty$, at least if the same decay holds between the blocks inside one interval. I consider this plausible. It is not proved.

**The rest, $\sum p_k^{1/2}=\infty$.** For $1/(x\log^ax)$ with $\frac32<a\le2$ there are about $n^{1/a}\ge\sqrt n$ shells with $O(1)$ observations each. A forced knot at the scale of single observations is needed there. Lemma 4 does not give it, since it needs $N_k\ge K_0$. I expect it to hold: with $X_1\ll X_2\ll X_3$ far out in the tail, the knot before $X_2$ sits exactly at $X_2$.

**Oscillating $f$.** If $f$ oscillates at a scale where one oscillation is worth less than one unit of noise, a single split gains nothing, but many together may pin the curve. Then the right block is not determined by any single split, and forced knots as in section 3 are the wrong tool. This is the obstacle to a proof for *every* density with $f'\ne0$ almost everywhere.

**One-observation route.** By the Clark–Ocone formula $\operatorname{Var}m=\int nf(y)\,\mathbb E\bigl(\mathbb E[D_ym\mid\mathcal F_{y-}]\bigr)^2dy$ in the Poisson model, with $D_ym$ the effect of an extra observation at $y$ and $\mathcal F_{y-}$ the data to the left. $D_ym$ itself has size $N_0^{1/4}$, which is why [D] rejects the plain inequality. But its conditional mean should be $O(1)$, since averaging over the future smooths the level.
A bound $\mathbb E(\mathbb E[D_ym\mid\mathcal F_{y-}])^2\le C$ for all densities would give $\operatorname{Var}m\le Cn$ with no condition at all. Not proved.

## 9. Assumed, heuristic, open

**Quoted**

| Input | Source | Status there |
|---|---|---|
| Probability of the shape, guards, truncation (Lemmas B, C, D) | [D], sections 3, 4 | refereed, repairs reread |
| Window limit, universal $v$, drift invariance (5), $v>0$ | [D], sections 6, 8, for arbitrary places also [variance-referee-b.md](../reviews/variance-referee-b.md), issue 7 | refereed, repairs reread |
| Envelopes (1.1) | [limit-theorem.md](limit-theorem.md), section 1 | refereed |
| Jump counts against fixed width (Corollary 4), Brownian uniqueness | [mean-constant.md](mean-constant.md) | refereed |
| Split identity, cutting | [G], section 2 | refereed |

[D, Lemma A] is not used. I found no error in [D].

**Attacked**

| Possible failure | Outcome |
|---|---|
| Order of constants in Lemma 3 | $M$ is absolute. $R$ depends on $M,B_1$, and $C_1$ on neither. $B_0$ grows like $\frac38R$, against $\frac12A_1A_2\sim\frac{R^2}8$ |
| A bin from a good interval into a pole or an empty region | Lemma 5, three cases. The noise unit there can be much larger, but then the old bin is much worse |
| Infinitely many bad intervals between two good ones | One piece in Efron–Stein. Only counts in good blocks are compared |
| Constants depending on $k$ | None. After scaling only the factor 2 enters |
| $\log n$ against (C) | Used only for $q_k\le n^{-1}\log^3n$, where $\log n\le2\log(2/q_k)$ |
| $\mathbb Em$ of larger order than $n^{2/3}$ | Cannot happen, as (C) implies (T) |

**Heuristic only.** The bound $CnP(R)$ for arbitrary regions. Theorem C under (T) or weaker.

## 10. New arguments since the first referee reports

Reread by the referees since ("Second pass" in both reports). Everything else, also after the second pass, is a change of wording.

| Passage | New |
|---|---|
| Section 7, Lemma 10 | Statement on $S_\omega$ only, three cases, ends inserted one at a time. The proof follows referee B, with one correction: the error needs the term $\frac\omega{\lvert S\rvert}\lvert W(\beta)-W(\alpha)\rvert$, because $\lambda$ also moves between $\alpha$ and the first knot in $S$. The step "knots near the ends" now uses averages of $f$ only, so $f\notin L^2$ is allowed |
| Section 7, limit law | Strips, energy on finitely many parts, order $n\to\infty$, $\omega\to0$, $\eta\to0$. Proved at fixed $n$ and in the Poisson model alike |
| Section 7, fixed $n$, item 2 | Conditioning is applied to $U'$, $N(Q^c)$ and the paths, not to the flat counts |
| Section 6, item 1 | Half-line problems with a forced knot at a midpoint, in place of windows of radius $h/3$ |
| Section 2 | Compact class with knots at $\pm\infty$ and occupied unbounded bins |
| Section 1 | Proof for $1/(x\log^ax)$. Lemma 2 on the interval $\{f>0\}$ |
| Section 3, step (i) | Exact identity for a ring knot |
| Section 8 | Lemma X no longer claimed to be enough. Lemma X′ added |
