# Referee report: section 14 of variance-all.md (infinite intervals, Theorem 4)

*By an AI agent.*

**Verdict: correct after repairs.** Theorem 4 is true as stated, given the refereed results for bounded intervals. One sentence in the part on unbounded bins is false, and the exchange argument uses it (finding 1). The repair is one line. All other findings are omissions without consequence, simplifications, or free strengthenings.

[H1], [V], [H], [D] as in the note. "Line" means the line-by-line reading of sections 2 to 7 of the note, [H1] sections 2 to 7, and [V] sections 1 to 5 and 7.

## Findings

### 1. The leftover piece of an unbounded bin. Moderate: a false step, easy repair

*Place.* Section 14, "Unbounded bins": "If the rest of $B$ has a bounded component next to $J$, it is a bin with height $0$, and its own empirical height is no worse."

*What is wrong.* A bounded occupied bin of height $0$ is not in the class of limiting minimizers. Its own empirical height can be worse. By the formula two lines above, the empirical height on a bounded piece $D$ changes the loss, compared with height $0$, by
$$
\frac{N(D)}{n|D|}\Bigl(\frac{N(D)}n-2P(D)\Bigr),
$$
which is positive if $N(D)>2nP(D)$. It tends to $+\infty$ if $D$ holds one observation and $|D|\to0$. This happens: $J$ has a fixed end such as $\beta$, and $B$ may end at an observation just beyond $\beta$ that belongs to $B$. So the gain on $J$ does not pay for $D$ in general. In a test (exponential density, $n=300$, $D$ of length up to $0.02$ starting at an observation, $J$ of length $1$, 4000 cases) the empirical height on $D$ was worse than $0$ in 33% of the cases, and the total loss went up in 0.2%.

*Repair.* Leave no bounded piece. Replace the paragraph up to "it is no worse" by this.

> Let $B$ be an unbounded bin and $J\subset B$ a bounded interval with $nP(J)\ge C_0\log n$. If $B$ has a finite end, enlarge $J$ up to this end. $J$ is still bounded, and $nP(J)$ has not become smaller. Off $\Xi$, $W(J)^2\le C(nP(J)\log n+\log^2n)<(nP(J))^2$ if $C_0$ is large, so $0<N(J)<2nP(J)$. Give $J$ its own height and leave $0$ on the rest of $B$. The rest is one unbounded bin, or two if $B$ is the whole line. So the new partition is in the class, and the loss changes by $\frac{N(J)}{n|J|}(\frac{N(J)}n-2P(J))<0$.

The argument needs only $nP(J)\ge C_0\log n$, so the enlargement costs nothing. It also gives a cleaner statement, which is all that Lemmas 1 and 2 need:

> **Off $\Xi$, every unbounded bin $B$ of every limiting minimizer has $nP(B)\le C_0\log n$.**

(If $nP(B)>C_0\log n$, some bounded $J\subset B$ has $nP(J)\ge C_0\log n$.) In the test above the enlarged $J$ gained in all 4000 cases.

*The rest of the argument is right.*

* The formula for the loss is right. The change is strictly negative, because $N(J)>0$. So **all** limiting minimizers are excluded, not only some. Ties, and hence $m^+$ and $m^-$, are no issue.
* For Lemma 1, $P[\beta-w_n,\beta]\ge c_fw_n$ or $\ge c_fw_n^2$, and $nw_n^2=n^{1/3}\log^2n$. Correct. It covers bins unbounded on either side, and the whole line.
* For Lemma 2 the bin contains $[x'-\frac R4,x'+\frac R4]$ (units of the block). The longer side of the block has length at least $R+2$. So $J$ lies in both, and $nP(J)\ge cRN(y)\ge c\Lambda_n$. Correct.
* Full problem against window problem: a window problem has only bounded bins. A half-line problem has an unbounded bin on one side only, and the argument is the same there. Cutting removes guards and adds none. So a block that decouples the full problem decouples the others.

### 2. Bounded pieces longer than 1. Minor: missing in the list

*Place.* "All other pieces are as in Theorem 1", and section 6, "Few observations", case $f$ increasing, $f(\alpha)=0$.

There "right of $z_0$, $f\ge\frac4n$" and "$k\ge\frac4{An}$" use $z_0-\alpha\le1$ and $y-\alpha\le1$. A bounded piece of a density on $\mathbb R$ can be longer.

*Repair.* $\frac4n=P[\alpha,z_0]\le f(z_0)|U|$ and $f(y)\le Ak(y)|U|$. So $f\ge\frac4{n|U|}$ and $k\ge\frac4{An|U|^2}$ right of $z_0$. The number of levels is still at most $C\log n$ for $n\ge n_0(f)$. One sentence is enough. No other estimate in sections 2 to 7 uses $|I|\le1$.

### 3. The second bullet for $k(z_0)$ is superfluous. Simplification

The bullet is correct. I checked $f(-M')\le\frac2{M'}\le\frac12f(z_0)$, so $-M'<z_0$, and then $k(z_0)\ge\frac{f(z_0)}{2(z_0+M')}$. But the bound is already contained in the inequality for $z_0$ that the proof quotes afterwards:
$$
\frac4n=P(-\infty,z_0]\ge\frac{f(z_0)^2}{2k(z_0)}\quad\Longrightarrow\quad k(z_0)\ge\frac n8f(z_0)^2\ge n^{-C}.
$$
So $M'$ is not needed. The numbers below show that this bound is sharp up to small factors for the usual tails, and attained for some piecewise linear ones.

### 4. The moment condition can be weakened. Optional

*Place.* Theorem 4 and "What the moment does".

On $T'$ both $f$ and $k$ are nondecreasing. So the pairs $(i,j)$ of dyadic values that occur form a staircase, and their number is at most the **sum** of the numbers of $i$ and of $j$, not the product. Let $P(|X|>M_n)\le\frac1n$. By finding 3 and the first bullet this sum is
$$
D_n\le C\bigl(\log n+\log(1+M_n)\bigr)\qquad(n\ge n_0(f)).
$$
Each pair gives at most $C(1+\sqrt{\Lambda_n})$ fine intervals with at most $C\Lambda_n$ expected observations. So the count on $T'$ has norm at most $CD_n\Lambda_n$, and the runs that start at the at most $D_n$ components have norm at most $CD_n\sqrt{\Lambda_n}$. The proof needs only that this is $o(\sqrt n)$. If $\mathbb E\log^p(1+|X|)<\infty$ then $\log(1+M_n)\le C_fn^{1/p}$. Hence:

> **Theorem 4 holds with $\mathbb E\log^p(1+|X|)<\infty$ for some $p>2$ in place of $\mathbb E|X|^\delta<\infty$.**

This contains all convex tails $1/(x\log^ax)$ with $a>3$, without any regularity. The note on tails covers $a>1$ for regular tails. So a condition on the tail is needed by the proof, but a power moment is not. I do not know whether the theorem needs any condition.

*Wording.* In "norm at most $\log^{C'}n$, with $C'$ depending on $\delta$": the exponent can be taken absolute. Only the constant in front, or $n_0$, depends on $\delta$.

### 5. Which interval the bins partition. Minor: wording, with a free extension

*Place.* The list of named densities.

With $I=\mathbb R$ the hypothesis "constant on no interval" excludes $f=0$ on a half-line. So the exponential and Gamma densities are covered only on $[0,\infty)$, not only "the last two on their own support". Pareto on $[a,\infty)$ needs a translation of $[0,\infty)$. Say: *each density on its own support, up to translation and reflection.*

*Free extension.* One can ask instead that $f$ is constant on no interval **on which $f>0$**. Let $Z$ be an interval with $f=0$.

* $Z$ has no observations and no first observations, so its count is zero. It joins a gap.
* Lemma 1 at a top $\beta$ next to $Z$ compares two means inside $U$. The noise bound for the outer parts uses only $f\le F$. The bound for unbounded bins uses only $P[\beta-w_n,\beta]$.
* Lemma 2 allows any $f$ on the left of the block and has $r\le\beta$ on the right. Lemma 4 has the same guards.
* The three exceptional pieces of $U$ and the greedy cells use $f$ inside $U$ only. $P(\mathcal D)=1$ still holds.

So the theorem also holds if the bins partition $\mathbb R$ and the density lives on a part of it, for example for exponential, Pareto and bounded Beta densities. The same remark applies to Theorem 1.

### 6. The class $\mathcal K$ on infinite intervals. Optional

The proof gives Theorem 1′ on infinite intervals, not only the convex case. Let $U=(-\infty,\beta)$, $f$ monotone, locally absolutely continuous, and $k\le|f'|\le Ak$ with $k$ monotone and positive. As $f$ is integrable, it increases from $0$. If $k$ were nonincreasing, then $f(y)\ge\int_{-\infty}^yk=\infty$. So $k$ is nondecreasing, and the end at infinity is the bottom. The bounds at $z_0$ hold with $8A$ in place of $8$.

This also answers the question about the right guard. **In the normalized direction the infinite end is always the left end.** The right guard, case (ii) of Lemma 4 and the runs of shrinking steps go towards the finite end $\beta$, inside the bounded set $[z_0,\beta-w_n]$. It would help to say this in one sentence.

### 7. Small points of text

* "$m\le CN$": bins are charged to their first observation, so $m\le N$, as in section 7.
* The status line of section 14 has to be updated.
* The row "Tails and poles" of the table at the top, item 5 of "Open" in section 12 and the paragraph "Tails and poles (plan, not proved)" are out of date for tails. Two-sided poles remain open.
* Section 12 says that $a>2$ "would still be enough" for $1/(x\log^ax)$. That is the count of observations with $N<\Lambda_n$. The proof of section 14 with finding 4 gives $a>3$. Both can stay, but they should not be mixed.

## Is the list of places complete?

Apart from finding 2, yes. Every place where a bounded interval, a finite $\alpha$, compactness, finiteness or $H^1$ could enter:

| Place | Outcome |
|---|---|
| Section 1, reduction to class $\mathcal K$ | On $(-\infty,\beta)$ a convex integrable $f$ increases from $0$. $f'$ is monotone, so $f(y)=\int_{-\infty}^yf'$. No turning point. A single convex or concave piece $I=\mathbb R$ is impossible. Fine |
| (2.1) | Concerns the finite end only. Fine |
| Section 2, left guard over long $J$ | $V(J)\le n/N(y)$ is finite. Fine |
| Lemma 1, noise of long parts | $P(E)\le F\lvert E\rvert$ and $\lvert E\rvert\ge w_n/4$. Fine |
| Lemma 1 and 2, unbounded bins | Finding 1 |
| Lemma F, Lemma 3 | Knots in $[-R,R]$ only. Fine |
| Lemma 2, very long left part $H_1$ | $D\ge\frac12\min(H_1,H_2)\lvert g\rvert$ and the bound for $d$ are uniform in $H_1$. Fine |
| Lemma 4, left guard | $\lvert W_v\rvert\ge\frac\kappa2(s+v)$ for some $v$ has probability at most $Ce^{-cs}$ for all time. $f\ge f_j(1-At/\sqrt{N_j})$ uses $k\le k_j$ on the left only. Fine |
| Lemma 4, right guard, case (ii) | "Otherwise $f$ decreases" occurs for bounded $U$ only. Fine |
| Envelope (5), [V, Lemma 1] | Local comparison between the first and last knot in $J$. Finitely many fine intervals suffice, with $(-\infty,z_0]$ as one interval with $nP=4$, where the bound is the number of observations. An unbounded bin adds at most one bin. Fine |
| Top, [H, (1)] | Local. Fine |
| Bottom with $f(\alpha)>0$, or $f$ decreasing | $\alpha$ is finite there. Fine |
| $T'$ for bounded $U$ | Finding 2 |
| $T'$ for unbounded $U$ | Findings 3 and 4. Correct |
| Greedy cells | They start right of $z_0$. $k$ is bounded on $[z_0,\beta-w_n]$, and $\ell$ is bounded below there. So they end. Fine |
| Windows, (8), [H1, Lemma 5] | Stated for densities on $\mathbb R$, with a compact $G$. On $G$ $N\asymp n^{2/3}$, so windows miss $T'$. Fine |
| Lemma 5 | The pieces are independent, also the unbounded gap. At most $Cn/\Lambda_n$ blocks, each with $nP\ge c\Lambda_n$. The length of $I$ does not occur. Fine |
| $\Xi$, (5) of [V] | For all intervals of the line, with an absolute constant. Fine |
| Existence of minimizers, extreme counts, tie rule | [V, section 2] and [H1, section 7 (a)], for every density on $\mathbb R$. The same on $[0,\infty)$, with a fixed knot at $0$. Fine |
| Fixed $n$, cut at $x_0$ | $x_0$ is a finite interior point. The densities on $(-\infty,x_0]$ and $[x_0,\infty)$ are of the class again, with the same moment. Each half has probability at most $1-c(x_0)$. All counts are at most $n$ on the exceptional event. Fine |
| $H^1$, $f\in L^2$ | Not used. $f$ is bounded, so $f\in L^2$ |

*The end of $[0,\infty)$ at $0$.* No bin crosses $0$, as on $[0,1]$. If $\lvert f'\rvert$ is largest at $0$ (exponential, Pareto at its left end, Gamma with shape in $(1,2)$, where $f'$ has a pole), $0$ is a top, and Lemma 1 says that no bin contains $[0,w_n]$. If not (lognormal, Gamma with shape above $2$), $0$ is a bottom, with $T'$ or the piece $[\alpha,y_0]$. Both cases are those of Theorem 1.

## Tests

**The bounds at $z_0$ and the count on $T'$.** I used $\Lambda=10$ in place of $\log^{20}n$, which exceeds $n$ for all $n$ one can compute with. "Mass" is $n$ times the probability of $\{N<\Lambda\}\cup(-\infty,z_0]$ in one tail. "Pairs" is the number of dyadic pairs $(i,j)$ that occur right of $z_0$.

| Tail, $n=10^{12}$ | $\log_n\frac1{f(z_0)}$ | $\log_n\frac1{k(z_0)}$ | $nf^2/k$ at $z_0$ | Mass | Components | Pairs |
|---|---:|---:|---:|---:|---:|---:|
| normal | 0.88 | 0.81 | 4.08 | 31 | 1 | 7 |
| exponential | 0.95 | 0.95 | 4.00 | 32 | 1 | 4 |
| Cauchy | 1.86 | 2.74 | 2.00 | 63 | 1 | 21 |
| $0.1(1+x)^{-1.1}$ | 10.5 | 20.0 | 0.36 | 348 | 1 | 207 |
| convex piecewise linear, random wild slopes, 6 cases | 0.70 to 1.10 | 0.48 to 1.27 | 6.5 to 8.00 | 15 to 66 | 1 to 4 | 1 to 15 |

For $n=10^6$ the masses of the first four rows are the same up to 4%. All agree with the proof: $nf(z_0)^2/k(z_0)\le8$ throughout, with $8.00$ attained when $f$ is linear down to nearly zero. The number of pairs is far below the product of the numbers of levels. For the irregular slopes $T'$ does have several components, so the treatment by components is needed.

**Unbounded bins.** Exact shortest paths with knots at the observations (both counts) and at 3 points in each gap, 3000 samples with $n=300$ and 100 with $n=2000$, for the normal, exponential, Cauchy and lognormal densities. The largest $nP(B)$ of an unbounded bin was $12.5$, about $2.2\log n$. The mean was between $1.1$ and $1.9$, for both $n$. This agrees with $nP(B)\le C_0\log n$.

**The variance.** From the existing file `sim/countlaw/runs.csv`, $\operatorname{Var}m/n$ at $n=1000$, 600 samples each, standard error $0.02$:

| linear on $[0,1]$ | Beta(2,2) | normal | logistic | exponential | Cauchy |
|---:|---:|---:|---:|---:|---:|
| 0.347 | 0.368 | 0.366 | 0.379 | 0.335 | 0.370 |

The tails make no visible difference, as Theorem 4 says.

## The named examples

All are covered, on their own support: normal, logistic, Laplace, Cauchy, Student (any degrees of freedom $\nu>0$, $\delta<\nu$), exponential, lognormal, Pareto (index $a$, $\delta<a$), Gamma with shape at least $1$. Each is bounded, has finitely many inflection points, has a power moment and is constant on no interval of its support. No hypothesis is missing. The power moment is more than the proof needs (finding 4), and "constant on no interval" is more than needed where $f=0$ (finding 5).
