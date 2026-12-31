# Oracle bin counts for step densities

Companion to [the count law](count-law.md). Lean verifies the
bound $m^-\le2k-1$ and, for the uniform density, the exact law of $m^+$ with its mean,
variance and their limits, and the joint law of the contents of the bins; the rest is a written proof. See
[Formalization](#formalization).

## Statement

Let $f=\sum_{j=1}^k c_j\mathbf 1_{J_j}$ on $[0,1]$ with consecutive intervals
$J_j$, heights $c_j>0$ and $c_j\ne c_{j+1}$. Put $p_j=c_j|J_j|$. For $n$ iid
observations let $m^-\le m^+$ be the extreme occupied counts among minimizers of
$L=\int(H-f)^2$ over interval partitions, defined as limits when the tolerance
decreases to zero if the infimum is not attained.

**Theorem.**

1. $m^-\le 2k-1$ on every sample, and $\Pr(m^-\ge k)\to1$.
2. For the uniform density ($k=1$), $m^-=1$ and for every $n$
$$
\Pr(m^+=r)=\frac rn\prod_{i=1}^{r-1}\Bigl(1-\frac in\Bigr),\qquad 1\le r\le n .
$$
   So $m^++1$ has the law of the first repeated birthday with $n$ days. Moreover
   $\mathbb E\,m^+=Q(n)=\sum_{r=1}^n\prod_{i<r}(1-i/n)$, Ramanujan's function, and
   $\operatorname{Var}m^+=2n-Q(n)-Q(n)^2$.
3. In general, with independent standard Rayleigh variables $R_j$,
$$
\frac{m^+}{\sqrt n}\Rightarrow\sum_{j=1}^k\sqrt{p_j}\,R_j ,
$$
   with convergence of all moments. Hence
$$
\mathbb E\,m^+\sim\sqrt{\frac{\pi n}2}\sum_j\sqrt{p_j},\qquad
\operatorname{Var}m^+\sim\Bigl(2-\frac\pi2\Bigr)n .
$$

The limiting variance is the same for every step density.

## 1. Setup

Write $P_n(t)$ for the left count divided by $n$, $F$ for the CDF and $Z=P_n-F$.
Observations are almost surely distinct and avoid the jumps, 0 and 1.

**Closure.** At a knot placed on an observation allow either the left or
the right count. Each such partition is a limit of ordinary ones with the same
counts, by moving the knot slightly to the right. Conversely, take partitions with
bounded loss and merge adjacent empty bins, which changes nothing. There are at most
$2n+1$ bins, and an occupied bin of width $h$ gives $\|H\|_2^2\ge1/(n^2h)$, so
occupied bins cannot collapse. Limits therefore exist in the enlarged class with
unchanged occupied counts. So the minimum is attained there, and $m^\pm$ are the
extreme counts of its minimizers. "Partition" now means this class.

**Energy.** Let $A(t)=\int_0^tH$. It is the linear interpolation of the
empirical CDF at the knots, and
$$
L=\int_0^1(A'-F')^2 .
$$

**Free knots.** Adding a knot where $A$ meets the empirical CDF leaves $A$, hence
$L$, unchanged. So $m^+$ is the largest number, over minimizing curves $A$, of bins
obtained by cutting at every meeting.

**Straight pieces.** Suppose $s<t$ are knots in one closed $J_j$. By
Cauchy-Schwarz $\int_s^t(A'-c_j)^2$ is at least its value for the chord, with
equality only if $A$ is the chord. So for a minimizer all knots in a closed piece
lie on one line. After deleting knots at which $A$ does not bend, each closed
piece contains at most two knots.

**Proof of the bound $m^-\le2k-1$.** Delete the intermediate knots in each closed
piece. This costs nothing. What remains is at most one bin inside each piece,
and bins with a jump in the interior. The latter are disjoint, so there are at most
$k-1$ of them. $\square$

## 2. Uniform density and birthdays

Zero loss forces $A(t)=t$, so the free knots are the solutions of $P_n(t)=t$. At
$t=i/n$ this asks for exactly $i$ observations to the left. Let $N$ be a Poisson
process with rate one. Given $N(n)=n$, its points divided by $n$ are the sample, and
$m^+$ is the number of integers $i\in\{1,\dots,n\}$ with $N(i)=i$.

These integers form a renewal process with $u_i=\Pr(N(i)=i)=e^{-i}i^i/i!$.
Its generating function is $1/(1-T(s/e))$ with $T=ze^T$, so the
generating function of the steps is $T(s/e)$. By Lagrange inversion the sum of $r$ steps is $n$ with probability
$\frac rn e^{-n}n^{n-r}/(n-r)!$. Divide by $u_n$:
$$
\Pr(m^+=r)=\frac rn\,\frac{n!}{n^r(n-r)!},
$$
which is the claim. Among $n$ days, no repeat in the first $r$ draws followed by
a repeat has the same probability. Hence $\Pr(m^+\ge r)=\prod_{i<r}(1-i/n)$. Since
$r\Pr(m^+\ge r)=n\Pr(m^+=r)$, summing over $r$ gives
$\mathbb E\,m^+(m^++1)=2n$ and the variance. Finally
$\Pr(m^+\ge x\sqrt n)\to e^{-x^2/2}$. $\square$

### Bins are trees

*(Lean, [`bins_are_trees`](../lean/StepCounts/TreeLaw.lean). No human has read this.)*

Among the best partitions for the uniform density there is exactly one whose edges include the edges of all others. This holds for every sample in $[0,1)$. Call it the *finest* one. It cuts at every $j/n$ with exactly $j$ observations below, and it has $m^+$ bins.

In a map $g$ of $\{1,\dots,n\}$ to itself, follow any point: it ends on a cycle. The points on cycles are the roots. The tree of a root holds the points whose first point on a cycle it is.

**Theorem.** *Take $n\ge1$ uniform observations. The contents of the bins of the finest best partition, from left to right, have the joint law of the sizes of the trees of a uniformly random map of $\{1,\dots,n\}$ to itself, listed in uniformly random order. They are $k_1,\dots,k_r\ge1$ with sum $n$ with probability*
$$\frac{n!}{n^n}\prod_{i=1}^r\frac{k_i^{k_i-1}}{k_i!}.$$

*Proof.* Let $c_x\in\{0,\dots,n-1\}$ be the cell of width $1/n$ that holds observation $x$. The $n^n$ assignments $c$ are equally likely. Cut at the meetings, the times $j\ge1$ with exactly $j$ observations in the first $j$ cells. A bin with $k$ observations then covers $k$ cells, and inside it there is no meeting before its end. Let $E(k)$ be the number of assignments of $k$ labels to $k$ cells that meet only at the end.

Give each observation $x$ the number $b(x)$ of its bin. For a given $b$ the bins can be filled independently of each other, so there are $\prod_iE(|b^{-1}(i)|)$ assignments with this $b$.

For maps, list the roots in some order and let $b(x)$ be the number of the tree of $x$. For a given $b$ there are $r!\prod_iT(|b^{-1}(i)|)$ pairs of a map and a list. Here $T(k)$ is the number of rooted trees on $k$ labelled points, and $r!$ counts the permutations of the roots. A map with $r$ roots has $r!$ lists, so a random list gives each $b$ the weight $\prod_iT(|b^{-1}(i)|)/n^n$.

It remains to see that $E=T$. Sum over all $r$ and all $b$. Both sums are $n^n$, and in both the term $r=1$ is the factor for $n$ itself. The terms with $r\ge2$ contain only factors for smaller sizes. So $E(n)=T(n)$ by induction on $n$.

For the formula, $E(k)=k^{k-1}$ by the case $r=1$ of the count in Lean ([`meet_counts`](../lean/StepCounts/Meetings.lean)), and $n!/\prod_ik_i!$ of the $b$ have the sizes $k_i$. $\square$

The proof also gives Cayley's formula $T(k)=k^{k-1}$ ([`rooted_card`](../lean/StepCounts/TreeCount.lean)). The shapes of the trees play no part: only the numbers $n^n$ and the product form are used.

**Consequences.**

* The number of bins has the law of the number of points on cycles, which is the birthday law of part 2 (Lean, [`bins_count_trees`](../lean/StepCounts/TreeLaw.lean)).
* The first bin holds $k$ observations with probability $\binom nk k^{k-1}(n-k)^{n-k}/n^n$. For fixed $k$ this tends to $e^{-k}k^{k-1}/k!$, the Borel law, which is the law of the total size of a critical Poisson family tree (Lean, [`first_bin_law`, `first_bin_borel`](../lean/StepCounts/TreeLaw.lean); the family tree is not in Lean).
* The order is random, so the first bin is like a bin picked at random. Hence the same number is the mean share of bins with $k$ observations (Paper, not refereed).

**Flat pieces of other densities.** Let $f$ be constant on an interval, and allow only partitions with edges at both ends of it. Given that it holds $N\ge1$ observations, the finest best partition has inside it the law above with $n=N$ (Paper, not refereed). *Proof.* With both ends fixed, the least loss inside is attained exactly when all edges lie on the chord of the empirical distribution function. Given $N$, the observations inside are independent and uniform. $\square$
Without the fixed edges this is false in general: the best edges are near the ends of the piece and not at them, and the line is not the chord. Then only the number of bins is known, in the limit, by part 3.

## 3. The fitted CDF is within $O(1/n)$ of one chord per piece

Let $w$ be the smallest $|J_j|$, $\delta$ the smallest jump and $\Delta$ the
largest difference of two heights. Let $L_*$ be the minimum and
$\rho=2L_*/\delta^2$. Knots at the jumps give $L_*\le\sum_j(\Delta_{J_j}Z)^2/|J_j|$.
By Hoeffding $nL_*$, hence $n\rho$, has exponential tails uniformly in $n$. Work
on $\rho<w/4$, whose complement has probability $O(e^{-cn})$.

**Every jump has a knot within $\rho$.** If a bin extends more than $\rho'$ on both
sides of a jump, with $\rho'<w$, its loss is at least
$\delta^2\rho'/2$, the loss of the best constant on the interval of radius $\rho'$ around the jump.
In particular $m^-\ge k$ with probability tending to one: the knots 0, 1 and those near
the jumps are separated by at least $w/2$, and each separation contains an observation.

**One piece.** Let $J=[a,b]$ have height $c$. Choose knots $\alpha,\beta$ of the
minimizer within $\rho$ of $a$ and $b$. If a knot $v$ with a bend lies strictly between them,
take $\alpha$ to be the last knot at or before $a$ if it qualifies, and
otherwise the first knot in $J$. Treat $\beta$ symmetrically. Then at most
two bends $v_1\le v_2$ lie strictly between, both in $J$.

Let $\varphi$ be the difference between $A$ and its chord over $[\alpha,\beta]$.
Its values at the bends are $d_1,d_2$. Put $\ell_1=v_1-\alpha$, $\ell_2=\beta-v_2$.
Merging the bins gives the chord, so optimality and $\int\varphi'=0$ yield
$$
0\ge\int\varphi'^2-2\int\varphi'f=\int\varphi'^2-2\int\varphi'(f-c).
$$
Here $f-c$ vanishes on $J$, is at most $\Delta$ in size, and lives on lengths
at most $\rho$ in the first and last bin. With $e=\Delta\rho$,
$$
\frac{d_1^2}{\ell_1}+\frac{d_2^2}{\ell_2}\le\int\varphi'^2
 \le 2e\Bigl(\frac{|d_1|}{\ell_1}+\frac{|d_2|}{\ell_2}\Bigr).
$$
With one bend this gives $|d_1|\le2e$. With two, let $\ell_1\le\ell_2$ by symmetry.
Completing squares, $(|d_1|-e)^2/\ell_1\le 2e^2/\ell_1$, so $|d_1|\le(1+\sqrt2)e$.
Deleting only $v_2$ is the one-bend case on $[v_1,\beta]$ and moves $A(v_2)$ by at
most $2e$. Hence $|d_2|\le(3+\sqrt2)e$. In all cases $|\varphi|\le5\Delta\rho$.

Let $\nu$ be the largest number of observations within $\rho$ of a jump. The
chord over $[\alpha,\beta]$ has slope at most $2/w$ and its ends are on the
empirical CDF. So on $J$, outside the $\rho$-neighbourhoods of its ends, $A$
differs from the chord $\lambda_J$ of the empirical CDF over $J$ by at most
$$
K/n,\qquad K=C(1+n\rho+\nu),
$$
where $K$ has exponential tails uniformly in $n$. Those neighbourhoods
contain at most $\nu$ observations and contribute at most $\nu+1$ meetings each. $\square$

## 4. A bounded shift does not change the number of meetings

Condition on the numbers $N_j$ of observations in the pieces. The samples in the
pieces are then independent and uniform. Take one piece, rescale it to $[0,1]$
and write $N$ for its size and $W(t)=N(t)-Nt$. By section 3 the scaled curve is
$Nt+g(t)$ with $|g|\le K$, and $g$ is linear between at most two bends, hence
monotone on each of three intervals. Let $M_g$ be the number of gaps between
observations in which $W$ meets $g$.

**Lemma.** For fixed $K$, $\sup_g|M_g-M_0|=o_P(\sqrt N)$ over all such $g$.

*Statistics.* For a constant $\theta$ let $M_\theta(s)$ count the gaps up to time
$s$ meeting $\theta$. For an interval $I$ let $V_I(s)$ count observations up to time $s$
with $W\in I$ just before, plus those with $W\in I$ just after. A meeting of
$\theta$ in gap $i$ is the event of exactly $i$ observations before
$(i-\theta)/N$. By the local limit theorem its probability at $i\sim N\tau$ is
$(1+o(1))/\sqrt{2\pi N\tau(1-\tau)}$. For $V_I$ the Beta density gives the same with the factor
$2|I|$. To the right of an event the remaining observations are again
uniform, so joint probabilities at $q$ increasing times $\tau_1<\dots<\tau_q$ are
asymptotically
$$
(2\pi N)^{-q/2}\bigl[\tau_1(\tau_2-\tau_1)\cdots(1-\tau_q)\bigr]^{-1/2}
$$
times the factors $2|I|$. By Stirling they are bounded by a constant times this
once all index gaps exceed a constant depending on $K$. The other index choices
contribute a smaller order.

*Consequences.* Taking $q=2$ and dominated convergence, all second moments and
cross moments of $M_\theta(s)$, $M_0(s)$ and $V_I(s)/(2|I|)$ have the same limit after
division by $N$. Hence their differences are $o(\sqrt N)$ in $L^2$ for each $s$. Taking $q=4$,
increments over $[s,s+\eta]$ have fourth moment at most $C_KN^2\eta^2$. A mesh of
width $\eta\to0$ and monotonicity in $s$ make the differences $o_P(\sqrt N)$ uniformly in $s$.

*Sandwich.* Fix $\eta>0$ and cut $[-K,K]$ into cells $I=[\theta,\theta+\eta]$. Since
$g$ has three monotone parts, $[0,1]$ splits into at most $3(2K/\eta+2)$ intervals on
which $g$ stays in one cell. In a gap inside such an interval $W$ decreases
continuously. If it meets exactly one of $g$ and $\theta$, then $W$ is in $I$ at the
start or the end of the gap. So the two counts differ there by at most the
increment of $V_I$, plus one for each cut. Sum over the intervals:
$$
|M_g-M_0|\le 2\eta M_0+o_P(\sqrt N),
$$
uniformly in $g$. Since $M_0=O_P(\sqrt N)$, let $\eta\to0$. $\square$

## 5. Conclusion

By sections 3 and 4, letting the bound on $K$ grow slowly,
$m^+=\sum_jM_0(J_j)+o_P(\sqrt n)$. The at most $k-1$ joining bins are included in the error.
Given the $N_j$, section 2 applies to each piece: the $M_0(J_j)$ are
independent birthday counts with $N_j$ days, up to one. Since $N_j/n\to p_j$, this proves
the limit law.

*Moments.* Let $G_\kappa$ be the number of gaps on which $W$ comes within
$\kappa$ of zero, summed over pieces. The moment bounds in section 4 give
$\mathbb E\,G_\kappa^{2q}\le C_q\kappa^{2q}n^q$ for $1\le\kappa\le\sqrt n$, and this is trivial
for larger $\kappa$. Since $m^+\le C(1+K)+G_K$, summing over integer values of $K$ and
using its exponential tails gives $\mathbb E(m^+)^q\le C_qn^{q/2}$ for all $q$.
This is the needed uniform integrability. A standard Rayleigh variable has mean
$\sqrt{\pi/2}$ and variance $2-\pi/2$, and $\sum_jp_j=1$. $\blacksquare$

## Formalization

The files are in [StepCounts](../lean/StepCounts). They use the partitions and occupied counts of the
[count development](../COUNT-LEAN.md) with the loss $\int(H-f)^2$ for a general $f$.
`oracleCounts f X` is the set of counts attained by partitions arbitrarily close to optimal.

| Result | Lean name |
|---|---|
| Any partition can be thinned to at most $2k-1$ occupied bins, on its own knots, without raising the loss | `step_thin` |
| `oracleCounts` contains some $m\le2k-1$, for every sample and all heights | `step_oracle_count` |
| Uniform, sample avoiding multiples of $1/n$: $m^+=\#\{i\le n:P_n(i/n)=i/n\}$ | `uniform_greatest` |
| $\Pr(m^+=r)=r\,(n)_r/n^{r+1}$ for $1\le r\le n$, with $(n)_r=n!/(n-r)!$ | `uniform_oracle_law` |
| $\Pr(m^+\ge r)=(n)_r/n^r$, the probability of $r$ distinct birthdays among $n$ days | `uniform_oracle_tail`, `uniform_oracle_birthday` |
| Uniform, every sample in $[0,1)$: one best partition has all edges of all best partitions | `exists_finest` |
| It has $m^+$ bins, almost surely | `finest_greatest` |
| Its contents in order have the joint law of the tree sizes of a random map in random order | `bins_are_trees` |
| The same law as a formula | `bins_law` |
| Its number of bins and the number of points on cycles have the same law | `bins_count_trees` |
| The law of the first bin, and its limit | `first_bin_law`, `first_bin_borel` |
| $\mathbb E\,m^+=Q(n)$ | `uniform_oracle_mean` |
| $\mathbb E\,m^+(m^++1)=2n$ | `uniform_oracle_second` |
| $\operatorname{Var}m^+=2n-Q(n)-Q(n)^2$ | `uniform_oracle_variance` |
| $\mathbb E\,m^+/\sqrt n\to\sqrt{\pi/2}$ | `uniform_oracle_mean_tendsto` |
| $\operatorname{Var}m^+/n\to2-\pi/2$ | `uniform_oracle_variance_tendsto` |

The Lean proof of the law replaces the Poisson process by counting. Splitting the
assignments of $n$ labels to $n$ cells at the $r$-th meeting reduces the claim to Abel's
binomial identity, `abel_sum`. The limits follow from
$Q(n)/\sqrt n\to\int_0^\infty e^{-x^2/2}\,dx$, by dominated convergence.

Not formalized: $\Pr(m^-\ge k)\to1$ and part 3, which includes the mean and variance for $k\ge2$.

Build and audit with

```text
# From the repository root
lake build StepCounts
lake env lean oracle/lean/StepCountsCheck.lean
```

The build was tested in an isolated copy with the same sources and Lake configuration and a
matching cached mathlib. The audit reports only `propext`, `Classical.choice` and `Quot.sound`.
For a fresh checkout see [COUNT-LEAN.md](../COUNT-LEAN.md).

## Checks

[steps.cpp](../sim/countlaw/steps.cpp) solves the problem over all observations, the
jumps and $4n$ grid points. Heights: $(1/2,3/2)$ on halves for $k=2$, and
$(1.2,0.4,1.4)$ with jumps at 0.25 and 0.6 for $k=3$.

| $k$ | $n$ | Samples | Largest $m^-$ (bound) | Mean $m^+$ (SE) | $\sum_j\mathbb EQ(N_j)$ | $\operatorname{Var}m^+/n$ (SE) | $m^+-\sum_jM_0(J_j)$: mean, SD |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 100 | 3000 | 3 (3) | 16.46 (0.11) | 16.46 | 0.363 (0.009) | -0.03, 2.05 |
| 2 | 400 | 1200 | 3 (3) | 34.68 (0.38) | 33.58 | 0.426 (0.017) | -0.04, 2.47 |
| 2 | 1600 | 200 | 3 (3) | 65.52 (1.62) | 67.82 | 0.329 (0.033) | 0.13, 3.40 |
| 3 | 100 | 3000 | 5 (5) | 19.69 (0.11) | 19.93 | 0.352 (0.009) | -0.19, 2.83 |
| 3 | 400 | 1200 | 5 (5) | 41.04 (0.36) | 40.86 | 0.384 (0.016) | 0.09, 3.65 |
| 3 | 1600 | 200 | 5 (5) | 86.59 (1.80) | 82.74 | 0.403 (0.040) | 0.15, 3.91 |

The low variance ratio 0.329 at $n=1600$ was rechecked with 330 fresh samples per
density. The ratios were 0.394, 0.420 and 0.427 for $k=1,2,3$ (SE 0.03), against
about 0.419, 0.415 and 0.412 from the birthday formula at this sample size. The means were
48.6, 67.2 and 83.2 (SE 1.4), against 49.8, 67.8 and 82.7.

The limit of the variance ratio is 0.429. In the last column the SD relative to
$\sqrt n$ falls from 0.20 to 0.09 for $k=2$, as the theorem requires. The largest distance between $nA$
and $n\lambda_J$ averages below one observation in every row. The birthday law
was also checked in exact rational arithmetic for $n\le7$.
