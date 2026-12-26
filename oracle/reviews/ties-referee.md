# Referee report on `ties.md`

*By an AI agent.*

## Verdict

**Correct after one small repair.** I found no fatal error. There is one gap: the last step of Theorem 4 forgets two histograms that differ only in the side on which an observation is counted (finding 1). The note's own argument closes it, and the theorem gets a little stronger. All other findings are minor. I had not seen the note before.

| Part | Verdict |
|---|---|
| Section 2, no gaps, chains | Correct (finding 4) |
| $n=1$ | Correct. Continuity of $f$ is not needed (finding 4) |
| Theorem 1 | Correct as stated. Also confirmed by my own search |
| Theorem 2 | Correct |
| "The set $N$ may be nonempty" | True, but one line of reason is missing (finding 2) |
| Theorem 3 | Correct (finding 5) |
| Lemma 5 | Correct. One bound needs its reason (finding 3) |
| Theorem 4 | Correct after finding 1 |
| Section 6 | Table and simulation reproduced (last section) |

Taken as given: Proposition 1 of [free-cuts.md](../notes/free-cuts.md) and its corollary. I read their proofs but did not referee them again.

## Findings

**1. Theorem 4: the same knots with different sides (end of section 5, "Otherwise (β) holds"). Severity: gap, short repair.**

The proof shows that almost surely all best histograms have their knots at the same *observations*. A knot at $X_{(i)}$ can use the left or the right count. So two best histograms could have the same observation knots, and differ in the side at one of them. Then they need not differ *between* these knots, as (β) says.

*Repair.* Almost surely this does not happen. Suppose that with positive probability $s$ has the knot $X_{(i)}$ with the left count (it is in the bin that ends there), and $s'$ has it with the right count. Make the same countable choices, with $J$ as in the note, and fix the other observations. This gives a set $Q\subset J$ of positive measure. Let $t<\tilde t$ be in $Q$.

* In $s'(t)$ the observation is in the bin that starts at $t$. It stays in this bin if it moves to $\tilde t$. So $\mu(\tilde t)\le\mu(t)$.
* In $s(\tilde t)$ the observation is in the bin that ends at $\tilde t$. It stays in this bin if it moves to $t$. So $\mu(t)\le\mu(\tilde t)$.

So $\mu$ is constant on $Q$. The rest of the proof uses only this and the knot of $s$. It gives an uncountable set $S$, against Lemma 5. $\square$

So the theorem can say: *almost surely, all best histograms have their knots at the same observations, with the same sides.* Then the contents between two neighbouring observation knots are the same in total, and (β) is right as written.

**2. "By Theorem 1 the set $N$ may be nonempty" (after Theorem 2). Severity: minor.**

A tie alone does not put $w$ into $N$. The two histograms must have different $\int H\varphi$. This is true, but it is not said.

*Repair.* Here $f_0=1$ and $\varphi=s_\epsilon/\int s_\epsilon-1$. As $\epsilon\to0$, both knots tend to $z$, and $\int H\varphi\to\frac pz-1$ for the first histogram and $\to\frac{p'}z-1$ for the second. So they differ for small $\epsilon$. (For $n=2$, $z=\frac15$ the limits are $1.5$ and $4$. For $\epsilon=0.005$ I get $1.517$ and $3.842$.)

**3. Lemma 5: "the other losses are bounded below". Severity: minor.**

In section 3 the bound is $-\int f^2$. In Lemma 5 $f$ may be unbounded at an end of $(0,1)$ and not in $L^2$, so this bound may be $-\infty$.

*Repair.* Let $h=b-a$. If $F(b)-F(a)\le\frac p2$, then $\ell_p(a,b)\ge0$. Otherwise $h\ge h_0(p)>0$, as $F$ is uniformly continuous, and $\ell_p(a,b)\ge-\frac{2p}{h_0(p)}$. The same fact gives $\ell_p\to\infty$ as $h\to0$.

**4. Section 2 uses derivatives of $\ell_p$ for a general monotone $f$. Severity: minor.**

$\partial_a\ell_p=E_l$ needs $f$ continuous at $a$. "No gaps" and the case $n=1$ are stated for more general $f$.

*Repair.* Write $\ell_p(a,b)=\frac{p^2}{b-a}-2p\bar f$. If $a$ moves to the left, the first term gets smaller, and $\bar f$ does not get smaller, as $f$ is decreasing. So no derivative is needed. For $n=1$, $V$ is locally absolutely continuous, and the formula for $V'$ holds almost everywhere. $F(d)-df(d)$ is strictly increasing for every strictly decreasing $f$. So the minimum is unique without continuity of $f$.

**5. Theorem 3: the interval for $\theta_i$. Severity: minor.**

Theorem 2 needs $f_0+\theta\varphi$ to be a density for *each* $\theta$ in an interval. The assumption of Theorem 3 gives this only for the values that $\theta_i$ takes.

*Repair.* Fix the other parameters. The set of $\theta_i$ for which $f_\theta\ge0$ almost everywhere is a closed interval, and $\theta_i$ is in it almost surely. Use Theorem 2 on it. The function $J_x(\theta)$ is jointly measurable, so Fubini's theorem applies.

**6. Theorem 4: the list of countable choices. Severity: minor.**

Add "whether the chain ends at $1$ or before $1$" to the list, for $s$. It decides between "last bin ends at $b=1$" and "free end", and so which $\Lambda$ is used. There are two cases, so nothing else changes.

**7. Theorem 1: the order of the choices. Severity: minor, wording only.**

The order is right, but it is spread over the text. One sentence would help: first $z$ (from $n,j$), then $\eta_0$, then a small $\epsilon$, which gives $w(\epsilon)$, $T$, $z_1$, $z_2$, and last $\delta$, with $z_1-\delta>0$ and $z_2+\delta<1$. All limits in "The samples" are for $\epsilon$ and $\delta$ small at the same time, and no step needs $\delta$ to be small in a way that changes $\epsilon$.

## What I checked

**Section 2.** The formulas for $E_l$ and $E_r$. The reduction to chains with knots at observations: if a gap $[r,a)$ is empty, an observation at $r$ belongs to the bin before the gap, and an observation at $a$ to the bin after it. So moving $a$ to $r$ changes no count. This also covers a gap at $0$. A gap after the last occupied bin stays, and the note keeps it.

**Section 3, one knot and step density.** Formulas (1), (2) and (5), $D_p$, $D_{p'}$, and the fact that $K$ is the same for both. The limits before (4): here even $zu=F^*$ exactly. The convexity argument on both sides of $z$, also for $p'=1$, $q'=0$, where the minimum is over $(0,1]$. All inequalities are strict and depend continuously on $w$, so $\eta_0$ exists.

**Section 3, uniformity.** $f_{\epsilon,w}$ is affine in $w$ with one bound $C$. So the least values are continuous in $w$, and the convergence is uniform. The intermediate value theorem gives $w(\epsilon)$. $z_1,z_2$ are inner points, so the derivative is $0$ there. $f(z_1)\to t_p$ and $f(z_2)\to t_{p'}$ follow from the formula for $D$ at $z_1$, $z_2$ in place of $z$. So $z_1<z_2$ is proved.

**Section 3, all competitors.** The cases $N\ge3$, $N=2$, $N=1$ are complete. All inner knots of a chain are in $[X_{(1)},X_{(n)}]$, also when they are at an observation. For $N=2$ the free end is handled by $E_r>0$ for every $d$, not only near $1$. The bound with $f(1)$ is right. For $k\ne j,j+1$ the limit is uniform in the position of the knot. For $N=1$, $V_1(z)>T_0$ needs $(n-j)(n-j-1)>0$, which holds as $j+1<n$. $V_1(1)=-1>T_0$ is where $z<pp'$ is used.

**Theorem 2.** For each sample, the kinks have total size at most $4M$. Integration over $x$ and finite sets of $\theta$ gives countably many $\theta$. The law of the sample depends on $\theta$, but it has a density for each $\theta$, so a Lebesgue null set is enough. Partitions with rational knots suffice, also for left counts at an observation, outside a null set of samples.

**Theorem 3.** $H=H'$ as functions. By the corollary in [FC] no two adjacent occupied bins have the same height. So the partition and $m^\pm$ are fixed too.

**Lemma 5.** I tried to break these points:

* *Mixed derivative.* $-(E_l+E_r)/h$ is right (by hand, and by finite differences for $F=x^{0.4}$).
* *Signs.* Only entries between two *free* knots occur next to the diagonal. For them $E_l>0$ at a point inside $(0,1)$, and $E_r=E_l$ of the next bin, or $0$ at a free end. $f(0)=\infty$ does no harm.
* *Perron and Frobenius.* The matrix is irreducible, as all entries next to the diagonal are nonzero. So a strictly positive kernel vector forces the eigenvalue $0$ to be the smallest one. This gives $\gamma(s)\in S$ and not only stationarity.
* *Arc.* Near a point of $\Gamma$ all stationary points are on one analytic arc. So the continuation is unique, and a largest one exists.
* *Contact with $0$ or $1$.* The path goes *down*. The first bin $[a,\zeta_1)$ cannot shrink, so $\zeta_1$ stays away from $a\ge0$. The last free knot and the free end stay below their first values, so they stay away from $b$ and $1$. So the limit is in the open set $U$, where $\Lambda$ is analytic. The direction matters: upwards a free end could reach $1$.
* *End of the path.* The limit is stationary, its Hessian is positive semidefinite, and it is a limit of other stationary points. So it is in $\Gamma$ and the path goes on. This is a contradiction.

**Theorem 4.** The sets for the countable choices are projections of Borel sets, so they are Lebesgue measurable, and Fubini's theorem applies to the ordered sample. No measurable choice of $s(t)$, $s'(t)$ is needed, since only the statement $\zeta(t)\in S$ for each $t$ is used. $\mu$ is constant on $Q$, as $s'(t)$ has no knot in $J$. At a density point $t$ of $Q$, points of $Q$ come from both sides. This gives $\nabla\Lambda=0$ and then the second order condition, first for vectors with a nonzero coordinate at $t$, then by continuity for all. Different $t$ give different points of $S$.

## Independent numerical check

My own program. It is a dynamic program over all partitions with knots on a grid (about 1700 points, fine near $z$) together with all observations, with both counts at each observation. Empty bins are allowed anywhere. It uses no result of section 2. Six samples of the event of section 3 for each row, with $\delta=0.3(z_2-z_1)$.

| $n,j$ | $z$ | $\epsilon$ | $w(\epsilon)$ | $z_1$ | $z_2$ | $T$ | Least loss minus $T$ |
|---|---|---|---|---|---|---|---|
| 2, 1 | 0.2 | 0.02 | 0.746827 | 0.17652 | 0.21969 | $-2.537563$ | 0 |
| 2, 1 | 0.2 | 0.005 | 0.702725 | 0.19163 | 0.20488 | $-2.518675$ | 0 |
| 3, 1 | 0.1 | 0.002 | 0.450944 | 0.09716 | 0.10202 | $-2.476943$ | 0 |
| 3, 2 | 0.15 | 0.003 | 0.816823 | 0.14832 | 0.15154 | $-4.446601$ | 0 |
| 4, 2 | 0.08 | 0.001 | 0.597819 | 0.07946 | 0.08051 | $-4.824213$ | 0 |

The grid contains $z_1$ and $z_2$, so "0" means that no competitor on the grid is better, to machine precision. All four rows of the table in section 6 of the note are reproduced to all digits.

*Probability of a tie, $n=2$, 4000 samples.* Both histograms are best in 4.8% of the samples for $\epsilon=0.02$ and in 2.2% for $\epsilon=0.005$. The note has about 4.6% and 2.2%.

*Named families, $n=3$.* On coarser grids of parameters I find the same signs as the note for all four families. For linear densities the difference is only about $1.5\cdot10^{-7}$ at $\theta=0.01$. So the claim near $\theta=0$ depends on the accuracy of the program. A short expansion at $\theta=0$ would be better than a grid there.
