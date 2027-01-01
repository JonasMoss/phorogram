# Referee report B on the sparse law: probability, analysis, assembly

By an AI agent. I did not write the note. No Lean was built, and the statements are compared by reading.

**Scope.** [sparse-lean.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/sparse-lean.md): section 1, S1 and S2 in section 2, sections 4, 5 and 6. Lean: `SparseLaw` in [Goals.lean](../lean/TameBins/Goals.lean), [Defs.lean](../lean/TameBins/Defs.lean), and `FrameGoal`, `EndsGoal`, `ProbGoal`, `SparseStep` in [SparseInterface.lean](../lean/TameBins/SparseInterface.lean). Section 3 is not checked. Its interface, Theorem D (`DetGoal`), is taken as given.

An *error* is a false statement or step. A *gap* is a missing argument. A *remark* changes nothing.

## 1. Result

**No error.** There are five gaps. All are small, and all are closed below. No Lean statement has to change.

| Item | Verdict |
|---|---|
| Section 1, constants | Correct |
| S1 | Correct, it is `ae_links` |
| S2 | Correct after repair (gap 1) |
| P0, P1, P2, P3, P4, P5, P6 | Correct |
| P7 | Correct. It is not yet `FrameGoal` (gap 2) |
| A1, A2, A3, A5 | Correct |
| A4 | Correct. Part 4 needs a convention at $u_e$ (gap 5) |
| A6 | Correct, with the same convention (gap 5) |
| Section 6 | Correct after repair (gaps 3 and 4) |
| `FrameGoal` | True, given `DetGoal`. The proof is in gap 2 |
| `EndsGoal` | True. It is what A1 to A6 prove |
| `SparseStep` | True. The proof is in gap 3 |
| `ProbGoal` | True |
| `SparseLaw` | Faithful, and not vacuous |

## 2. Gaps and repairs

### Gap 1. S2: the order of the contents

*Problem.* The proof goes through lists of knots. `IsHist.move` keeps the contents. But both versions of `exists_bins`, and `exists_hist_of_bins`, state only the number of the bins, or the number of bins of each size. S2 needs that corresponding bins contain the same observations. The note says this itself (section 9, step 3).

*Repair.* Do not use lists. Reflect the bins and shift all knots by one small number. This also settles the half-open bins on the wrong side.

> **Lemma S2'.** Let $C$ be a fit of $X$ with knots in $D$, let no observation be an end of $D$, and let $\kappa>0$. There is a fit $C'$ of $-X$ with knots in $-D$, and a bijection $e\mapsto e'$ from $C$ to $C'$, such that $X_i\in e$ if and only if $-X_i\in e'$, and $\sum_{C'}\mathrm{binValue}\le\sum_C\mathrm{binValue}+\kappa$, with $\tilde f$ on the left.

*Proof.* Let $K$ be the finite set of the knots of $C$. For $\eta>0$ put $\varphi(k)=-k+\eta$. If $D$ has a least element $m$, put $\varphi(k)=\min(-k+\eta,-m)$ instead. Take $\eta$ smaller than all differences of two knots, and smaller than all positive numbers $k-X_i$.

* $\varphi(k)\in-D$. If $D$ has no least element, it is unbounded below, since it is closed. Otherwise $-k\le\varphi(k)\le-m$.
* $\varphi$ is strictly decreasing on $K$. For $k<k'$ we have $\varphi(k')\le-k'+\eta<-k\le\varphi(k)$.
* $X_i\ge k$ if and only if $-X_i<\varphi(k)$. Let $X_i\ge k$. Then $-X_i\le-k<-k+\eta$. Also $X_i\in D$, since a bin covers it, and $X_i\ne m$. So $-X_i<-m$. Conversely let $X_i<k$. Then $\eta<k-X_i$, so $\varphi(k)\le-k+\eta<-X_i$.

Map $[l,r)$ to $[\varphi(r),\varphi(l))$. By the third point the observations are the same. The counts do not depend on $\eta$. The lengths and the masses converge as $\eta\to0$. So the sum of the values changes by at most $\kappa$ for small $\eta$. $\square$

*S2 follows.* Let $P$ be $\tau$-near, and $\kappa=\tau/2$. Let $C$ be any fit of $-X$. Use S2' for $P$, which gives $\tilde P$. Use it for $C$ with $-X$ and $-D$ in place of $X$ and $D$, which gives a fit $C'$ of $X$. The losses satisfy
$$
L(\tilde P)\le L(P)+\kappa\le L(C')+\tau+\kappa\le L(C)+\tau+2\kappa=L(C)+2\tau .
$$
Almost surely no observation is an end of $D$, so both uses are allowed. Different observations are not needed.

*What the assembly gets.* The last observation of $e'$ for $-X$ is minus the first observation of $e$ for $X$. So `lastIn r₀ r₁ (-X) P̃ k` is the number of bins of $P$ with $k$ observations whose **first** observation is in `side (-1) r₀ r₁`. This is the count $P^e_k$ of section 6 for an end to the left. So S2 gives what section 6 needs.

### Gap 2. From P6 and P7 to `FrameGoal`

*Problem.* `FrameGoal` is one bound in $\ell^1$, over all $k\ge1$, with $Y$ and not $T_1$, for every $\epsilon>0$, and with a $\delta$ that depends on $\epsilon$ only. The note proves P7 (an $\ell^1$ bound against $g_k$) and P6 (a bound for $k\le k_0$ and for the number). It never combines them into this statement.

*Repair.* Let $\epsilon>0$ be the number in `FrameGoal`. Put $\epsilon'=\min(\frac\epsilon{12},\frac1{50})$. Choose the constants of section 1 for $\epsilon'$. They give $\delta=\delta(\epsilon')$, before $f$, $D$, $z$ and the frames are named. Choose $k_0$ with $\sum_{k>k_0}q_k\le\epsilon'$, and $\eta=\frac{\epsilon'}{2k_0+1}$. Let $T_1=(1-\epsilon')Y$. Off the bad events of P6 and P7:

1. $\sum_k|P_k-g_k|\le8\epsilon'Y$.
2. $\sum_{k\le k_0}|g_k-\gamma q_kT_1|\le k_0\eta T_1$.
3. $|\mathcal G|=\sum_{k\ge1}g_k$, since each greedy bin has a point (`IsBin.pos`). So
$$
\sum_{k>k_0}g_k\le(\gamma+\eta)T_1-\sum_{k\le k_0}g_k\le\gamma T_1\sum_{k>k_0}q_k+(k_0+1)\eta T_1 .
$$
4. So $\sum_{k\ge1}|g_k-\gamma q_kT_1|\le\bigl((2k_0+1)\eta+2\gamma\epsilon'\bigr)T_1\le3\epsilon'Y$.
5. $\sum_k\gamma q_k(Y-T_1)=\gamma\epsilon'Y\le\epsilon'Y$.

The sum is at most $12\epsilon'Y\le\epsilon Y$. The bad set has outer measure at most $2\epsilon'$ from P7, plus a number that tends to zero from P6. So it is at most $3\epsilon'\le\epsilon$ for large $n$. The threshold for $n$ may depend on the frames. `FrameGoal` allows this, since its last `∀ᶠ n` comes after them. $\square$

This uses $\sum_{k\ge1}q_k=1$, which is `hasSum_sparse` in `GreedyNumbers.lean`.

### Gap 3. The assembly from `FrameGoal`

*Problem.* Section 6 uses P6 and P7 for each end. `SparseStep` has only `FrameGoal` and `EndsGoal`. The proof has to be written again with these. It becomes shorter, and the numbers 10, 11, 44 and 90 disappear.

*Repair.* Let $\epsilon_0>0$ and $\theta>0$. Take $N$, $s$, $z$ from `EndsGoal`. They come before $\delta$, and this order is needed. Put
$$
\epsilon=\min\Bigl(\frac{\epsilon_0}{12},\frac1{10},\frac\theta{N+1}\Bigr).
$$
Take $\delta$ from `FrameGoal` for $\epsilon$, then the regions and $\kappa$ from `EndsGoal` for this $\delta$. Write $\mathcal Y=\sum_iY_i$ and $W$ for the complement of the regions. Let $P^i_k$ be the counts of `FrameGoal` for the region $i$, in the reflected picture if $s_i=-1$.

* *Bad sets.* The map $X\mapsto-X$ is a measurable equivalence that takes `samples f n` to `samples f̃ n`. So it keeps outer measures of all sets, and the bad set of region $i$ has outer measure at most $\epsilon$. The event that more than $\epsilon\mathcal Y$ bins meet $W$ has probability at most $\frac{\kappa_n}{\epsilon\mathcal Y}\le\epsilon$ for large $n$ (gap 4). In all this is at most $(N+1)\epsilon\le\theta$.
* *Bins.* A bin with observations in one region $i$ only and none in $W$ is counted once in $\sum_iP^i_k$. An occupied bin is counted at most twice, once by its first and once by its last observation. The regions are disjoint intervals. A bin that meets two of them contains all points between two neighbouring ones. So there are at most $N-1$ such bins. For a $\tau$-near fit for $c$ from `ae_links` this gives
$$
\sum_{k\ge1}|c.\mathrm{count}(k)-\gamma q_k\mathcal Y|\le\epsilon\mathcal Y+\epsilon\mathcal Y+(N-1)\le3\epsilon\mathcal Y .
$$
* *Number.* $\bigl||c|-\gamma\mathcal Y\bigr|\le3\epsilon\mathcal Y$. As $\frac{\mathcal Y}{n\,\mathrm{farMass}(n)}\to1$, the first claim holds with $4\epsilon\le\epsilon_0$ for large $n$.
* *Shares.* $|c|\ge(\gamma-3\epsilon)\mathcal Y\ge\frac12\mathcal Y$. So
$$
\sum_{k\ge1}|\mathrm{share}_k(c)-q_k|\le\frac{3\epsilon\mathcal Y+|\gamma\mathcal Y-|c||}{|c|}\le12\epsilon\le\epsilon_0 .\qquad\square
$$

The tolerances: S2 doubles $\tau$. So take half of the $\tau$ of `FrameGoal`, and then `common_tol` for all $i$ and for $W$.

### Gap 4. Markov's inequality for `MeetD`

*Problem.* `MeetD` gives an integrable $U$ with mean at most $\kappa$, and does not say $U\ge0$. Markov's inequality needs this.

*Repair.* By `ae_links` there is almost surely a $\tau$-near fit for every $\tau>0$. So $U\ge\mathrm{meets}\ge0$ almost surely. The proof of `few_pieces` in `FiniteMain.lean` has exactly this step, `hU0`. It can be copied.

### Gap 5. The value at $u_e$ in A4(4) and A6

*Problem.* The sum in A4(4) starts at $v_0=u_e$, which is not in $O_e$. In A6 the bound of $f$ on the first shell at $\pm\infty$ is $f$ at this border point. If the border point is a point of $Z$, the value of $f$ there is arbitrary. The note says "let $\psi_e(u_e)$ be the limit, or choose $u_e$ a little larger".

*Repair.* Take the second way, and fix it in the definition: all properties of $O_e$ in the list before A4 hold on $\{u>u_e'\}$ for some $u_e'<u_e$. Then $f$ is $C^1$ at the border, all monotonicity holds on $\{u\ge u_e\}$, and no limit occurs.

## 3. Section by section

### Section 1

* The order is $\epsilon$, $B$, $M$, $T$, $K$, $\mu_0$, $\nu$, $\mu$, $\delta$. Each choice uses earlier ones only. `Constants` has the same inequalities, term by term.
* $\delta$ exists. With $\rho_\delta(u)\le6\delta^3u^{-3}$ the four terms are at most a constant times $\delta^6u^{-4}$, $\delta^3u^{-2}$, $\delta^3u^{-1}$, $\delta^3u^{-1}$. These are bounded for $u\ge\nu$.

### Section 4

**P0.** Correct. $V$ is continuous and strictly increasing from $R$ onto $(0,Y)$.

**P1.** Correct, also with $g=0$, since $0\le\mathbb Eg\le e^{\mathbb Eg-1}$. An interval that reaches beyond $Y$ is no problem. Its part in $(0,Y)$ is shorter.

**P2.** Correct.

* *(G1).* For real $a\in[0,x]$ and $m=\lfloor x-a\rfloor$ we have $a>x-m-1$ and $0\le m\le x$. So $[a,x]\subset[\max(0,x-m-1),x]$ and the bound follows.
* *(G3).* For real $u\le Y$ and $m=\lfloor u\rfloor$, $[b,b+u]\subset[b,b+m+1]$. For $u>Y$ the note says nothing. There are no points beyond $Y$, so $u=Y$ gives the bound.
* *(G2), (G4).* Clear. The sign of $k$ covers both orders of a pair.
* $\mathcal B^1$: $(1-2g)\le(1-g)^2$ gives covariances $\le0$. $e^{-G^2/n}\ge e^{-1/2}\ge\frac12$. The bound $2(\frac23)^{B/2}$ is right.
* $\mathcal B^2$: the gap $(x,x+G)$ and $[\,\cdot\,,x]$ are disjoint. The ratio is $0.89745$, the sum is $16.08\le17$, and $\lceil M_0\rceil\le2M_0$ for $M_0\ge1$. The bound $34(\frac23)^{B/2}$ is right.
* $\mathcal B^3$: right. $\mathcal B^4$: $8.49\le9$.
* $\mathcal B^5$: with $\mu_0\le\frac14$ there are at most $8T+1$ values of $k$. The bound is $(16T^2+6T)\mu_0\le22T^2\mu_0$.
* The four terms are at most $\frac{\epsilon^4}{24}$ each. The sum is $\frac{\epsilon^4}6$.

**P3.** Correct. $j\in\mathcal J$ gives $(j+1)T+2T\le(1-\epsilon)Y<Y$, so P2 applies to $j-1$, $j$ and $j+1$. The second moment is $|I|(1-\frac{|I|}n)+|I|^2\le2T^2$. The mean is at most $T\sqrt{6\beta}\cdot\frac YT$ and $\sqrt{6\beta}\le\epsilon^2$.

**P4.** Correct. `cdf_uniform` has the event for all $t$ at once, the bound $n(\frac1N+\varepsilon)\le2n^{2/3}$, and the probability $2Ne^{-2n\varepsilon^2}$ with $n\varepsilon^2=n^{1/3}$. `below` is strict, and the law has no atoms.

**P5.** Correct, for outer measures and any property.

* `poissonSample` is a sum over $k$ of the Poisson weight times the image of the product law under `draw k`. So $H_k$ is the preimage of $H$ under `draw k`, and it is measurable.
* The events "exactly the indices in $A$" are disjoint and cover everything. Given such an event the order of the indices gives the vector. Its law is the product law with the stated factor.
* The identity of the weights is exact. The bound is the second clause of `poisson_atom_bounds` with $r=n-T'\ge\frac n2$ and $k$ replaced by $n-k$. It is uniform in $k$. It needs $n>0$, which holds.
* If $T'=Y$, the point $Y$ is in $(0,T']$ and never in $\Xi$. It is a null set for $\mathbf u$.
* `poissonSample_le` is stated for `range x.2` and for `points w ∩ Ioc 0 r`, as used.

**P6.** Correct.

* The list in `Typical` for the set $\Xi\cap(0,T_1]$ satisfies `Upto (Ξ ∩ Ioc 0 T₁) T₁`. By `Upto.congr` it satisfies `Upto Ξ T₁`. By `Upto.unique` it is $\mathcal G$. Both sides use `Greedy.sizeCount`. `Typical` also gives the existence of $\mathcal G$, which `DetGoal` does not.
* $T_1\le Y\le\frac n2$ for large $n$, since $\frac Yn\to0$. $T_1\to\infty$, so the limit in `gapLaw_typical` can be used along $T_1(n)$.

**P7.** Correct.

* $\frac h3=\frac{\epsilon Y}6\ge4n^{2/3}$ for large $n$. The other inequalities of `Large` compare powers of $n$ with $e^{cn^{9/10}}$.
* If block $j$ of $\xi$ has $j-1,j\in\mathcal J$ and is not calm, a block is bad, and by P2 its event occurs. So $\xi$ is counted in $\mathcal N$.
* Otherwise $(j-1)T<\epsilon Y$, so $\xi<\epsilon Y+2T$ (this includes $j=0$), or $(j+3)T>(1-\epsilon)Y$, so $\xi>(1-\epsilon)Y-3T$. The two pieces have total length $2\epsilon Y+5T$. For the piece at $Y$ use (3.1) with $b$ to the right of all observations, or $b=r_1$. The total $7\epsilon Y$ is right.

### Section 5

**Ends.** Correct. `poles f` is finite, and near a pole or a nonzero infinite end the piece is `Curved`. (`poles_finite`, `Shape.near_end`.) On a ray the type of the piece does not change with the length: a zero piece cannot be part of a positive one, and a constant $c>0$ on longer and longer intervals is not integrable.

**A1.** Correct. With $\theta=t|f'|/f$ one gets $-\frac{u\psi'}\psi=u(\theta-1)$ at $\pm\infty$ and $u(1-\theta)$ at a pole. So the limit is plus or minus the limit in `LogShape`. It exists in the extended line. The argument with $\alpha$ excludes every limit below one, also $-\infty$. At a pole and at infinity $\int^\infty\psi\,du<\infty$ is the integrability of $f$.

**A2.** Correct, also for $p_e=\infty$.

**A3.** Correct.

* With $q=0$ the moment is one, so `index f` is at least 1. `index f = 1` says that no $q>0$ has a finite moment.
* If $\mathcal E$ is empty, the proof still works, and gives a contradiction.
* Ends where $f$ is zero do not count. Ends where $f$ is bounded or flat lie in the bounded part. If $f$ is bounded on one side of a pole only, `ell` is still unbounded on that side, and $|x-z|^{-1/2}$ takes care of this.
* `Real.posLog 0⁻¹ = 0` in Lean, so `ell` has a wrong value at a pole itself. This is one point.
* Near $e$ `ell` is $u$ plus a bounded function, also if 0 is a pole.

**A4.** Correct, all four parts. In 2, $(1-\zeta)(1+\frac\zeta2)<1$. In 4, $\frac6{\log2}=8.66\le9$ and $u_\lambda\ge1$. All thresholds for $n$ depend on $\lambda$, $\zeta$, $e$ only. $\delta$ is fixed, so nothing uniform in $\delta$ is needed.

**A5.** Correct.

* At $\pm\infty$ take $e^{u_e}\ge2\max|z|$ over the poles. Then $\frac12t\le d\le t$, however far out the poles are. At a pole $z$ $d=t$ near $z$, also if $z=0$.
* If 0 is not a pole, $d$ is small near 0. This adds mass $O(1/n)$, which is in the third part.
* $R_1\subset F_n\cap O_e\subset R_3$, and A4(3) with $\delta<1<3$ gives the limit.
* Points where $f$ is not continuous are in the finite set $Z$. They have no mass.

**A6.** Correct with gap 5. The cover is complete: the bounded part, the shells with $v_k\le u_\delta$, the ends in $\mathcal E\setminus\mathcal E_1$, a set with $f=0$, and a null set. The number of shells depends on $n$, and `MeetD.sum` allows this. `few_goal` has one constant for all pieces. The orders are $n^{2/3}$, $u_\delta$, $n^{5/6}$ and $n^{1-(\alpha-1)/6}$. All are $o(Y_e)$ by A4.

### Section 6

Correct, given gaps 1, 3 and 4. The constants:

* $10$: $8+1+\gamma\le10$.
* $11$: $10+\frac12$, and the last $\frac12$ for the bounded number of bins in two regions.
* $12$: one more $\epsilon$ for the ratio in A5.
* $|c|\ge(\gamma-0.22)\mathcal Y\ge0.60\,\mathcal Y$. So $44=2\cdot(11+11)$, and $90=44+45+1$.
* The outer measure is at most $(2+1)\epsilon$ for each end and $\epsilon$ for $W_n$.

## 4. The Lean statements

**`FrameGoal`.** True, given `DetGoal`. `Frame` is more general than the two cases in the note: $r_1$ may be finite with $z<r_0$. `DetGoal` is stated for all `Frame`s, and section 4 uses only P0. So this does no harm.

**`DetGoal`, as an interface.** Its hypotheses are what P4 and P7 give. `Large` is (3.2) and (3.3). `Calm` has the index shifted by one, and the set `Ico ((j+1)T) ((j+2)T)` is shifted in the same way. The bound is twice the number of points that are in no calm block, as in P7.

**`EndsGoal`.** True.

* The numbers $N$, $s$, $z$ do not depend on $\delta$. For a left side of a pole $p$ take $s=-1$ and $z=-p$. Then `fun x => f (s * x)` has the pole at $-p$, and the region is $(-p,-p+e^{-u_\delta})$. At $-\infty$ take $s=-1$, $z=0$.
* `side s r₀ r₁` is the region in the old coordinates. It is an interval for both signs. The sets are disjoint because the $O_e$ are.
* `Y ≥ n^(9/10)` is A4(2) with $\zeta=\frac1{10}$. The ratio with `farMass` is A5. The last two clauses are A6, in the old coordinates, for $f$ and $D$ themselves.
* $\mathcal E_1\ne\emptyset$ gives `0 < N`.

**`SparseStep`.** True, by gap 3. It also needs `hasSum_sparse`, `ae_links`, `common_tol` and S2'. All but S2' are in Lean.

**`ProbGoal`.** True, by section 4 and gap 2.

**`SparseLaw`.** This is the theorem of section 1. `Likely` includes that `best f D X` is not empty. Points with $f=0$ are in the set of `farMass` and have no mass.

**The hypotheses can be satisfied.**

* *Tail.* $f(x)=\frac c{x\log x(\log\log x)^2}$ far out. Here $\theta=1+\frac1u+\frac2{u\log u}$ with $u=\log x$, so the limit in `LogShape` is 1, and $\int\frac{u^q\,du}{u\log^2u}=\infty$ for each $q>0$. At the jump the order tends to 0 and the limit in `LogShape` is $-\infty$, which is allowed. This density is `logLog` in the repo, and `logLog_inClass` and `logLog_index` prove all hypotheses.
* *Pole.* $f(x)=\frac c{xL(\log L)^2}$ with $L=\log\frac1x$ on $(0,x_0)$. Here $\theta=1-\frac1L-\frac2{L\log L}$, so $(\theta-1)|\log x|\to-1$ and $p=1$. Moreover $x^2f''/f\to2$, so $f$ is convex near 0. The index is 1. $D=[0,x_0]$ is allowed. Then the pole is an end of $D$. S2' covers this by the minimum in $\varphi$.

## 5. Numerical checks

Scratch programs in Python, not kept.

| What | Result |
|---|---|
| Ratio and sum in $\mathcal B^2$, sum in $\mathcal B^4$ | $0.89745$, $16.08$, $8.483$ |
| Least $(1-\frac Gn)^ne^G$ for $4\le G<200$, $n$ near $2G^2$ | $0.761$, at $G=4$, $n=32$. The note uses $\frac12$ |
| Exact probabilities in $\mathcal B^2$ and $\mathcal B^4$ over the bound, $n=200$ to $10^5$ | at most $0.33$ and $0.20$ |
| Area in $\mathcal B^5$ over $27T^2\mu_0$, $T=1,2,5$ | at most $0.37$ |
| Ratio of the weights in P5, all $k$, $n$ from 1 to $10^5$, $T'\le\frac n2$ | the identity holds, the ratio is at most $1.65$ |
| Greedy bins at fixed $n$, $Y=2000$ and $20000$, 8 samples each | $\ell^1$ error over $T_1$ at most $0.034$ and $0.013$ |
| Sum in A4(4) over $\lambda^{2/3}u_\lambda$, worst case $\psi=u^{-5/4}$, $u_\lambda$ up to $10^6$ | at most $7.9$, bound 10 |
| S2' in exact arithmetic, 20000 random fits on $[0,1]$ | the same observations in all bins, always |
| Bins in several regions with random directions, 20000 cases | the error is at most (bins that meet $W$) + (bins in two regions), and there are at most $N-1$ of the latter |

A5 for a density with a critical tail, a critical pole at 1, a tail with $p=\frac54$, and a constant positive part around 0:

| $n$ | $10^{10}$ | $10^{20}$ | $10^{40}$ | $10^{80}$ | $10^{300}$ |
|---|---:|---:|---:|---:|---:|
| $n\,\mathrm{farMass}/\sum Y$, $\delta=0.5$ | $1.107$ | $1.019$ | $1.008$ | $1.004$ | $1.001$ |
| the same, $\delta=0.01$ | $1.334$ | $1.117$ | $1.055$ | $1.026$ | $1.007$ |

It tends to one, slowly. For small $\delta$ the limit is far away.

## 6. Remarks

1. In Lean it is easier to avoid $\psi_e(u)$. All comparisons can be made with $t\mapsto t f(t)\,|\log t|^\alpha$ in the variable $t$. `view f z σ` in `ExhaustSmall.lean` puts all four kinds of ends into one form.
2. An occupied bin is counted at most twice in $\sum_eP^e_k$, not only at most $|\mathcal E_1|$ times. There are at most $|\mathcal E_1|-1$ bins that meet two regions.
3. In P2 write one sentence for $u>Y$ in (G3).
4. In P5 it is enough to have $T'<Y$. Only $T'=T_1$ is used.

## 7. Verdict

**This part can be formalized as it stands, with the repairs above.** The mathematics is right, with all constants. I found no error.

*Changes in the note.*

1. Replace the proof of S2 by Lemma S2' (gap 1).
2. Add the combination of P6 and P7, with $\epsilon'=\min(\frac\epsilon{12},\frac1{50})$ (gap 2).
3. Write section 6 from `FrameGoal` and `EndsGoal` (gap 3), with $U\ge0$ (gap 4).
4. Define $O_e$ with some room at $u_e$ (gap 5).

*Changes in the Lean statements.* None are needed. I propose to add S2' as a statement of its own, since `SparseStep` depends on it and it can be proved first.

This verdict is conditional on `DetGoal`, which is the subject of the other report.

*Later:* all repairs are in the note.
