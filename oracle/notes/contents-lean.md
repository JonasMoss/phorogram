# Lean plan for the contents law

*By an AI agent. This was the plan. Line counts are estimates.*

*Status: done. `ContentsLaw` is proved in Lean, `TameBins.contents_law` in [CriticalMain.lean](../lean/TameBins/CriticalMain.lean). Milestone 1: The contents law for index $1\le p<\frac32$ is proved in Lean, `TameBins.Profile.low_contents_law` in [ProfileMain.lean](../lean/TameBins/ProfileMain.lean), 11,300 lines with Lemma A (`chain_goal`). The written proof is [contents-proof.md](contents-proof.md). Part F, that is index exactly $\frac32$ with $I(f)=\infty$ and continuity of $\pi^{(p)}$ at $\frac32$ from the left, took 8,400 lines more. The written proofs are [contents-critical.md](contents-critical.md) and [contents-high.md](contents-high.md).*

Goal: `ContentsLaw` in [Goals.lean](../lean/TameBins/Goals.lean), the laws $\pi^{(p)}$ of the contents of the bins for every tame density. The written proof is [contents-tame.md](contents-tame.md) = [CT]. The plan here has fewer steps, and it gives one formula for all cases.

## 1. The statement

$f$ is in the class (`Shape`, `LogShape`) and not a step density. $d(x)$ is the distance from $x$ to $0$ or to the nearest pole, $\theta=d\,|f'|/f$. $P$ runs through all best histograms, $m(P)$ is the number of occupied bins and $D_k(P)$ the number of bins with $k$ observations.

**The profile.** For a Poisson process on $(0,\infty)$ with intensity $\lambda\,dx/x$ let $\psi_k(\lambda)$ be the mean number of bins with $k$ observations per unit of $\log x$ in the best histogram, and $\psi=\sum_k\psi_k$. These are universal functions.

> **Theorem (one formula for all cases).** Put
> $$N_k(n)=\int\psi_k\bigl(n\,d(x)f(x)\bigr)\,\theta(x)^{1/3}\,\frac{dx}{d(x)},\qquad N=\sum_kN_k .$$
> Then in probability $\displaystyle\sup_P\ \frac1{N(n)}\sum_{k\ge1}\bigl|D_k(P)-N_k(n)\bigr|\to0$.

The known results are special cases, by two limits of $\psi_k$:

| Limit | What follows |
|---|---|
| $\psi_k(\lambda)\sim\kappa\,p_k\lambda^{2/3}$, $\lambda\to\infty$, $p$ = Borel(1) | If $I(f)<\infty$, dominated convergence gives $N_k\sim\kappa p_kI(f)n^{2/3}$. This is `count_law` |
| $\psi_k(\lambda)\sim\frac{\sqrt e}2q_k\lambda$, $\lambda\to0$, $q$ = sparse law | If the index is 1, $N_k\sim\frac{\sqrt e}2q_k\,nP(\text{far out})$. This is `sparse_law` |
| Regular variation, $1<p<\frac32$ | $N_k/N\to\pi^{(p)}_k=\int\psi_k(s)s^{-1/p-1}ds\big/\int\psi(s)s^{-1/p-1}ds$ |

So `ContentsLaw` is a corollary. The simulations in [CT, section 8] already use this formula (with $\theta=1$), and it fits well where the limit laws are still far away.

*Why the factor $\theta^{1/3}$ does no harm.* Where $I(f)=\infty$ matters, $\theta\to1$. Everywhere else $N$ gets at most $Cn^{2/3}$, since $\psi(\lambda)\le C\lambda^{2/3}$ and $n^{2/3}(df)^{2/3}\theta^{1/3}/d=n^{2/3}(f|f'|)^{1/3}$.

## 2. New: the best histogram is unique for every $\lambda$

[CT, Lemma 5] proves this for almost every $\lambda$, with an expansion in $\lambda$ and analytic continuation in the plane. For every $\lambda$ it was open ([CT, section 10]). The following is shorter and needs functions of one variable only.

Let $g(x)=\lambda/x$. A bin $[a,b)$ with $c$ observations has height $H=\frac c{b-a}$ and energies
$$E_r=H^2-2H\bar g+2Hg(b),\qquad E_l=E_r+2H\bigl(g(a)-g(b)\bigr)$$
at its ends. An inner knot is *stationary* if the energies on both sides agree. For $b=1$ and fixed $c$, $E_r$ is analytic and strictly increasing in $a\in(0,1)$, from $-\infty$ to $\infty$ ([CT, Lemma 5, step 1]). Let $a_c(e)$ be the inverse function. It is analytic on $\mathbb R$.

**Chains.** For a list $\mathbf c=(c_1,\dots,c_r)$ start at $1$ with energy $e$ and build stationary bins to the left. Let $G_{\mathbf c}(e)$ be the left end. By scaling, a chain with right end $b$ and energy $E$ has the left end $b\,G_{\mathbf c}(b^2E)$. With $a=a_{c_r}(e)$ and $\mathbf c'=(c_1,\dots,c_{r-1})$
$$
G_{\mathbf c}(e)=a\,G_{\mathbf c'}(e'),\qquad e'=a^2E_l=a^2e+2\lambda c_r\,a,\qquad G_{()}=1 . \tag{2.1}
$$

**Lemma A.** If $G_{\mathbf c}=G_{\mathbf c^*}$ on a set with a limit point, then $\mathbf c=\mathbf c^*$.

*Proof.* Both are analytic, so they agree on $\mathbb R$. If one list is empty, so is the other, since $G<1$ for lists that are not empty. Otherwise let $e\to-\infty$. The definition of $E_r$ at $b=1$ gives $a\to0$ and
$$
\log\frac1a\sim\frac{|e|}{2\lambda c_r}.
$$
So $e'\to0$ in (2.1), and $\log G_{\mathbf c'}(e')$ stays bounded. Hence $\log\frac1{G_{\mathbf c}(e)}\sim\frac{|e|}{2\lambda c_r}$, and the last counts agree. So $a$ and $e'$ are the same functions of $e$ for both lists. $e'$ is continuous and not constant, so $G_{\mathbf c'}=G_{\mathbf c^{*\prime}}$ on an interval. Induction. $\square$

*Test.* With 60 digits, $\log\frac1G\cdot\frac{2\lambda c_r}{|e|}$ is between 1.002 and 1.02 at $e=-2000$, for three lists and $\lambda=0.3$ and $2$. The differences $G_{\mathbf c}-G_{\mathbf c^*}$ of five pairs of lists, also of reversed ones, change sign at most once on $-30\le e\le100$.

**Proposition B (no ties).** Let $\lambda>0$. Almost surely, for any two observations $x_i<x_j$ with prescribed sides, all best histograms of the problem on $[x_i,x_j]$ have the same list of counts.

*Proof.* Let $P,Q$ be best with different lists. As in `common_knots` ([gap-smooth.md, Lemma A](gap-smooth.md)), almost surely all inner knots with nonzero force are common to both. Cut at them. On one part the lists differ, both are best, and all inner knots are stationary. So assume this for $[x_i,x_j]$ itself. Let $V$ be the least loss there, as a function of $x_j$, with the other observations fixed. $P$ and $Q$ stay admissible if $x_j$ and the last knot move together. So $V$ has upper tangents with the slopes $-E_r(P)$ and $-E_r(Q)$ at $x_j$. If these differ, $V$ has a concave kink. This happens for at most countably many $x_j$. If they agree, with the value $E$, then
$$x_i=x_jG_{\mathbf c}(x_j^2E)=x_jG_{\mathbf c^*}(x_j^2E).$$
By Lemma A $x_j^2E$ lies in a countable set, so $x_i/x_j$ does too. $\square$

**What this saves.** Only finitely many lists of counts are possible for given observations, and the least loss for a list depends continuously on the observations and on the intensity. So the best list is strictly better than all others, and it does not change if the intensity changes a little. So $\psi_k$ is **continuous at every** $\lambda$. No null sets of $\lambda$, no functions of two variables, no Fubini in $\lambda$, no Riemann sums for functions that are only measurable.

## 3. New: the window limit for a sequence of densities, from the one for a fixed density

[CT, Lemma 11] uses the count and the Borel law on windows where $\lambda\to\infty$ and the shape of the density changes with $n$. The Lean theorems are for one fixed density. [CT] goes through the old proofs again and checks that they are uniform. Instead:

Let $\varphi_j\to\varphi$ in $C^1[0,1]$, all positive, and let $T_j$ be the increasing map of $[0,1]$ that carries the law $\varphi_j$ to $\varphi$. Then $T_j'\to1$ uniformly. $T_j$ carries a sample of $\varphi_j$ to a sample of $\varphi$, and a histogram $P$ to a histogram with the same counts $c$ and the same masses $p$. The loss of a bin of length $h$ is, with $p$ and $c$ as fractions,
$$
\frac{c^2-2cp}h=\frac{(c-p)^2}h-\frac{p^2}h,\qquad \int\varphi^2-\sum\frac{p^2}h=\sum\int(\varphi-\bar\varphi)^2 .
$$
Both sums are $O(n^{-2/3})$ in the best histogram, and $T_j$ changes each of them by a factor $1+o(1)$. So a best histogram for $\varphi_j$ becomes one for $\varphi$ whose loss is within $o(n^{-2/3})$ of the least one. The Lean theorem `unit_law` holds for all histograms within $e\,n^{-2/3}$ of the least loss. So it applies, and no old proof has to be read again.

*Correction.* This has a gap. `unit_law` also needs that the histogram is almost optimal between any two of its knots (`NearBetween`, with an error of order $n^{-3}$), and the transport does not keep this. A small excess alone does not fix the count, since bins of almost equal height can be merged at almost no cost. [contents-high.md](contents-high.md), sections 2 and 3, explains this and repairs it: the transport is used for one step only, the time in a tube.

## 4. What is there

| Needed | In Lean |
|---|---|
| $I(f)<\infty$, all of $p>\frac32$ | `count_law`, `count_law_of_index` |
| $p=1$ | `sparse_law` |
| Knots with nonzero force are common | `common_knots`, for densities on $[0,1]$. The local proof can be used again |
| No bin ends late, no bin ends early | `Sparse.Det.not_late`, `not_early`. The scale `Chart` allows every $\delta>0$, not only small ones |
| Poisson and binomial samples, independent parts | `sample_le`, `part_law`, `greedy_points` |
| Few bins: $C(n|J|\sup f)^{2/3}$, uniform in $f$ | `few_goal` |
| Window law for histograms close to the least loss | `unit_law`, `inside_law` |
| Ends in the coordinate $u=\lvert\log d\rvert$, thin sets, sizes | `SparseEnds*.lean`, now for index 1 |
| Identity theorem, analytic inverse function | Mathlib |

## 5. The parts

Milestone 1 is the contents law for all densities, except those with index exactly $\frac32$ and $I(f)=\infty$, and the continuity of $\pi^{(p)}$ on $[1,\frac32)$. Milestone 2 is the rest and the formula of section 1.

| Part | Result | Lines | Risk |
|---|---|---:|---|
| A | Section 2: chains, Lemma A, Proposition B, and the gap between the best list and the others | 2,000 to 3,000 | medium |
| B | Forced knots for $\lambda\le M$: after a gap, one observation and a second gap, every best histogram has a knot just after this observation | 1,000 to 1,500 | low |
| C | $\psi_k$: existence, continuity, $\sum\psi_k=\psi\le C\min(\lambda,\lambda^{2/3})$, and the limit $\lambda\to0$ | 1,500 to 2,500 | medium |
| D | Law of large numbers where $\varepsilon\le\lambda\le M$ | 1,000 to 1,500 | low |
| E | Ends of index $1<p<\frac32$: regular variation, few bins elsewhere, assembly | 1,500 to 2,500 | low |
| | **Milestone 1** | **7,000 to 11,000** | |
| F | Section 3, the limit $\lambda\to\infty$ of $\psi_k$, index $\frac32$, the formula | 3,230 by the newer plans | medium |
| | **Milestone 2** | **10,000 to 16,000** | |

**Part B.** Use the coordinate $y=nP(\cdot)$, as for the sparse law. There the observations have rate one, and $x$ grows at least by the factor $e^{(y'-y)/M}$. The block is: a gap of length $G$, one observation $\tau$, a gap of length $G$, and the bound $N\le\frac32y+B$ for all intervals to the left that end at the block. For large $G=G(M)$:

* a bin that starts before the first gap ends in it, by `not_late`,
* the bin with $\tau$ ends in the second gap, by `not_late` again,
* its right end $t$ is at $\tau$, up to an error that vanishes with the tolerance. The bin holds one observation and has mass $y>M+\frac12$. So its loss $\frac{1-2y}h$ grows with $t$, because $h\frac{dy}{dt}\le M$.

So between two such blocks the problem is a finite one, with fixed ends and counts, and Proposition B applies.

**Part C.** $\psi_k(\lambda)$ is the limit of the mean number per unit in windows $|u|\le R$. With forced knots on both sides nothing outside of the window matters, so this is a Cauchy sequence. Continuity: section 2. For $\lambda\to0$ use `det_goal`.

**Part D.** Cut the region into long stretches on which $\lambda$ is nearly constant, since $\frac{L'}L\to0$. The numbers of bins in different stretches are functions of independent samples, up to events of small probability. Their second moments are at most those of the numbers of observations. So Chebyshev's inequality is enough. $\psi_k$ is uniformly continuous on $[\varepsilon,M]$.

**Part E.** With $n\,d\,f=\lambda_n(u)$ and $\lambda_n(a_n)=1$: $\lambda_n(a_nv)\to v^{-p}$ uniformly on compact sets of $v$, by integration of $\frac{uL'}L\to p$. Where $\lambda\ge M$ use `few_goal`, and where $\lambda\le\varepsilon$ the number of observations. Both are at most $\delta(\varepsilon,M)\,a_n$ in mean. Ends with a larger index and the rest of the line have $o(a_n)$ bins.

**Part F.** *Written out, refereed and proved in Lean since:* [contents-critical.md](contents-critical.md) has the case of index $\frac32$ and the continuity there, [contents-high.md](contents-high.md) the windows with $\lambda\to\infty$. The first idea was: For index $\frac32$ and $I(f)=\infty$ most bins lie where $\lambda\to\infty$. Section 3 gives the count and the Borel law in probability in each window, and the triangle inequality adds the windows. No independence is needed. One more fact is needed for the upper bound: the mean of the number of bins does not sit on rare events. `few_goal` bounds the first moment only, so a bound for the second moment has to be added. I have not checked how much work this is.

**Weak points of this plan.**

1. In Part A, the passage from best histograms to those close to the least loss needs that the least loss for each list is attained. This is compactness, with bins that may not shrink to zero length. It is routine, but it is where such proofs get long.
2. In Part F, cheap cuts at the ends of the windows (`cut_cheap`) are for a fixed density too. They need a uniform version.
3. In Part C, `not_late` and `not_early` were used for small $\delta$ only. Their statements allow every $\delta$, but the constants have to be chosen again.

## 6. Order of work

1. Write out the proofs of parts B to F, two referees. At the same time an agent formalizes Lemma A, which is deterministic and does not depend on the rest.
2. Lean statements for all parts in one file, read by a second agent.
3. Parts A, B, D and E in parallel. C needs A and B.
4. Milestone 1, then a decision about part F.

`ContentsLaw` need not change. The formula of section 1 becomes a new goal, `ProfileLaw`.
