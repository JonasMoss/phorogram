*By an AI agent.*

# Referee report B on `contents-proof.md`: sections 3 to 7

This agent did not write the note. Scope: sections 3 to 7 of [contents-proof.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/contents-proof.md). Sections 0 to 2 were read for context, also in the version with the repairs of [report A](contents-proof-referee-a.md). Sections 3 to 7 are the same in both versions.

## Verdict

**Correct after repairs.** I found no false theorem and no missing idea. One step (the cut of the guards at $h_n$ in Proposition 11) is false with the $h_n$ that the note allows. A larger constant repairs it, and a weaker form of Proposition 11 makes the step unnecessary. The other findings are small.

The result is **not** yet `ContentsLaw`. It is the part with index in $[1,\frac32)$ (finding 3).

| Part | Verdict |
|---|---|
| Constant $B$, independence of (H0), (H1), (H2) | correct |
| Lemma 10 | correct |
| Proposition 11 | correct after repair (findings 1 and 2) |
| Lemma 12 | correct |
| Proposition 13 | correct (findings 4 and 5 on the wording) |
| Lemma 14, Lemma 15 | correct |
| Lemma 16 | correct |
| Lemma 17 | correct with the ends of [S, section 5] (finding 6) |
| (6.1), $a_n$, (6.2), the three ranges, Lemma 18 | correct |
| Section 7 | correct for index in $[1,\frac32)$ (findings 3 and 7) |

## Findings

### 1. (gap) Proposition 11: the guards may fail beyond $h_n$

*Where.* "Cut the guards at the distance $h_n$: off an event of probability $o(1)$ no guard fails at a distance larger than $h_n$."

*Why.* $h_n$ is defined in section 2 by $n^2\rho^2+2\rho(2n+1)\le\frac\mu2$ only. So $h_n\approx M\log(Cn)$ is allowed. There are of order $|J_n|$ blocks, and (H1) fails beyond the distance $s$ with probability about $e^{-cs}$, where $c=\frac32\log\frac32-\frac12\approx0.108$. So the union bound needs $C_M>\frac1c\approx9.3$ in $h_n=C_M\log(n+1)$ if $|J_n|$ is nearly of order $n$. The least $h_n$ gives $C_M\approx M$. For $M=1$ and $n=10^8$ the least $h_n$ is $22.6$, and $ne^{-ch_n}\approx9\cdot10^6$. So the claim is false for small $M$, and small $M$ is used in Lemma 15.

*Repair A.* Take $C_M$ at least $\frac2c$ too. A larger $h_n$ does no harm anywhere: (H2) is assumed for all $u$ in the definition of $p_0$, and Proposition 11 needs only $h_n=O(\log n)$.

*Repair B, which I recommend for Lean.* Do not prove that the sum of the right sides has a small variance. The note has already proved the following with Markov's inequality:

> **Proposition 11'.** For each large $L$
> $$\limsup_{n\to\infty}\Pr\Bigl(\text{not: }\exists\tau>0\ \forall P\ \tau\text{-near}:\ \Bigl|D_k(P;J_n)-\int_{J_n}\tfrac1Le_L^k(\lambda_n)dy\Bigr|\le\eta(L)|J_n|\Bigr)\le\eta(L),$$
> with $\eta(L)=(C+2)\sqrt{\eta_2(L)}$, $C$ the constant of `sample_le`.

This is enough for all later uses, and it has the form of `FrameGoal`.

* *Cauchy property in Proposition 13.* The two events for $L$ and $L'$ have a common sample as soon as $\eta(L)+\eta(L')<1$.
* *The $o(|J_n|)$ form.* For each $\delta>0$ and all large $L$ the upper limit of $\Pr(|D_k-\int\rho_k|>\delta|J_n|)$ is at most $\eta(L)$. Let $L\to\infty$.
* *Positivity of $\rho_*$.* This uses the cut-off argument too. Instead: the numbers of locally good blocks in the stretches are independent, so by Chebyshev there are at least $\frac{p_0}{2T}|J_n|$ of them with a probability that tends to one. By Lemma 10 and Markov at most $\frac{\sqrt{\eta_1}}T|J_n|$ of them are not good, off an event of probability $\sqrt{\eta_1}$. Take $L$ large. Only upper bounds of probabilities are transferred, as `sample_le` requires.

Then no event depends on the outside of its stretch in a way that matters, and independence is needed only for functions of $\Xi\cap I$.

### 2. (small) Proposition 11: what has to be measurable, and for which process

* The set of samples for which "all $P$ close enough to the least loss satisfy ..." need not be measurable. This is harmless. It is contained in the union of the event of `err_fail` and of events on $\Xi\cap(0,\beta_n+2h_n]$, and `sample_le` is a statement on outer measures for every property. The tolerance may depend on the sample, since there are finitely many stretches, blocks and lists.
* $Z_I^k$ has to be measurable, since $e_L^k$ is its mean and Chebyshev is applied to it. This follows from Lemma 1, but it should be said. The statement `StableGoal` in `ProfileInterface.lean` does not contain it.
* With the variance argument of the note the event "$I$ is bad" has to be a measurable function of the points near $I$ as well. With repair B a measurable hull for each $I$ is enough.
* `sample_le` compares with `gapLaw`. Independence over disjoint sets is in Lean for `poissonSample` (`independent_regions` in `Count/Blocks.lean`). The proof of `sample_le` goes through `poissonSample (unif r) r`. So it is easier to state that intermediate inequality as a theorem and use it here. `poissonSample_le` gives equality with `gapLaw` for measurable events.

### 3. (gap) Section 7: what is missing for `ContentsLaw`

*Where.* The theorem and the end of the proof, compared with `Goals.lean`.

*Why.* `ContentsLaw` asks for one family $\pi$ on $[1,\infty]$. The note gives:

| Clause of `ContentsLaw` | Status |
|---|---|
| probability vectors, all $p\ge1$ | given (Lemma 16, and Borel for $p\ge\frac32$) |
| $\pi_1$ = sparse law | given |
| $\pi_p$ = Borel for $p\ge\frac32$ | a definition |
| continuous on $[1,\infty]$ | given except at $p=\frac32$ from the left |
| limit of the shares, index in $[1,\frac32)$ | given |
| limit of the shares, index $>\frac32$, or $I(f)<\infty$ | in Lean (`count_law`, `count_law_of_index`) |
| limit of the shares, index $\frac32$ and $I(f)=\infty$ | **missing** |

Both missing items need $\rho_k(\lambda)/\rho_*(\lambda)\to$ Borel as $\lambda\to\infty$ and a lower bound of order $\lambda^{-1/3}$ for $\rho_*$. This is part F of [contents-lean.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/contents-lean.md), as planned there. So this is not an error of the note, whose title is honest.

*Repair.* One sentence in section 0, and a separate Lean goal, for example: there is $\pi:\mathbb R\to\mathbb N\to\mathbb R$ with $\pi_1$ sparse, `HasSum`, `ContinuousOn` on `Ico 1 (3/2)`, and the last clause of `ContentsLaw` for all $f$ with `index f < 3/2`, with $\pi$ at `(index f).toReal`.

### 4. (small) Proposition 13: $e_L^k$ depends on $M$

*Where.* "$\frac1Le_L^k\to\rho_k$ uniformly on compact sets".

*Why.* $T$, the blocks and so $e_L^k$ depend on $M$, and $L$ is a multiple of $T(M)$. The proof gives, for each $M$, uniform convergence on $[\varepsilon,\frac M2]$, and a limit that does not depend on $M$. That is right and is all that is needed.

*Repair.* Write $e^k_{L,M}$. In the second display say that a region with the bound $M$ is also one with the bound $2M$, and use the blocks for $2M$. Otherwise the part $\lambda_n\in(\frac M2,M]$ is not covered.

### 5. (small) Existence of a fit, and the sign of $U$

* In Proposition 13 "a fit $P$ exists" means: almost surely there is a $\tau$-near fit for every $\tau>0$ (`ae_links`).
* In Lemma 14 the lower bound for the mean of $U$ in `MeetD` needs $U\ge0$ almost surely. This follows in the same way, as in [S, section 6]. The same holds for Markov's inequality in section 7 (`meet_markov`).

### 6. (small) Lemma 17: which ends, and why $f$ falls

*Where.* "$-\frac{u\psi'}\psi\to p_*$ (`exists_drop_lim`)", "at each end $p_*\ge1$ or $f$ is zero there", and "$f$ is nonincreasing in $t$, since $\theta\to1$".

*Why.* `exists_drop_lim` is about `drop`, which contains $|f'|$. It is equal to $-\frac{u\psi'}\psi$ only if $f$ falls with the distance $t$ (`hasDerivAt_psi` has the hypothesis `Falls`). Let $z$ be a pole with $f(x)=|x-z|$ on its left side. There `order` is $1$, so the limit of `drop` is $0$. It is less than one and $f$ is not zero. And $\theta=\frac{t|f'|}f\to1$ says nothing about the sign of $f'$.

*Repair.* Keep the ends of [S, section 5]: $\pm\infty$ if $f$ is not zero near it, and the sides of points on which $f$ is unbounded. There $f$ falls, by `dead_or_falls`. The other sides are `Dead`, meet $O(n^{2/3})$ bins, and belong to Lemma 18. Then "or $f$ is zero there" can go.

*For Lean.* `light_moment` and `rest_moment` give the finite moments, the second one for $q\le1$ only. That is enough, because $p-1<\frac12$: with $p_0=\min p_*$ one gets index $\ge1+\min(p_0-1,1)$ and index $\le p_0$. The second bound is new. It needs $\ell(x)\ge u$ on the arm and $\psi(u)\ge cu^{-p_*-\sigma}$.

### 7. (small) Section 7: the count of the bins

*Where.* "A bin that meets two parts is counted at most twice. There are at most $C_N$ such bins."

*Why.* It should be said which bins are counted in no $D_k(P;J^{(i)})$. At reflected ends "last observation" means the first one in the original order. A bin is counted in no middle part if it has an observation outside of all middle parts, or if its first and its last observation are in different middle parts. The first kind is bounded by `MeetD` (inside, outside, Lemma 18), the second kind by the number of parts. The bins that are counted twice are of the second kind too. So
$$\Bigl|D_k(P)-\sum_iD_k(P;J^{(i)})\Bigr|\le U+2N ,$$
for $k=*$ and for each $k$. The lemmas of `SparseStepCount.lean` do this for the sparse law.

The mean of the rest is $\delta(v)\sum_ia_n^{(i)}$. For Markov's inequality choose $v$ with $\delta(v)\le\epsilon^2$, not with $\delta(v)\le\epsilon$.

### 8. (small) Constants that are not quite as written

* $a_n\ge n^{1/(p+\sigma)}$: (6.1) gives $a_n\ge(cn)^{1/(p+\sigma)}$. Use $\frac\sigma2$ in (6.1).
* Lemma 14 is stated without a range. It is true for all $\lambda>0$, since $\rho_*\le1$.
* $N$ is a number of points in section 1 and the number of leading ends in section 7.

## What I checked, and how

**The quoted results.**

| Result | What it says | Use in the note |
|---|---|---|
| `FewGoal` | One constant $C$ for all $f$, $D$, $n$, all intervals with `MonoPiece`, and all bounds of $f$. It bounds the **mean** of a variable $U$ that is at least the number of bins, for all fits with a small tolerance that depends on the sample | right, also with this strength. The uniform $C$ is what Lemma 14 needs |
| `frame_goal` | For each $\epsilon$ one $\delta\le\frac12$. Needs $n(x-z)f\le\delta$, $Y_n/n\to0$, $Y_n\ge n^{9/10}$. All near fits, sum over all $k$, probability $1-\epsilon$ | right for $f_{21/20}$ on $\{\lambda_n\le s\}$: $z=0$, $r_1=\infty$, and $Y_s$ is of order $n^{20/21}$ with $\frac{20}{21}>\frac9{10}$. $f_{5/4}$ would not do here. The sum over $k$ gives the case $k=*$ |
| `sample_le` | outer measures, $r<Y$, $r\le\frac n2$, a property of the points in $(0,r]$ | right with $r=\beta_n+2h_n$ |
| `err_fail`, `no_cross` | $E=4n^{2/3}$, $E\le\frac h3$, $2h=24n^{2/3}$, every $\delta>0$ in `Chart` | right |
| `sparse_law`, `exists_drop_lim` | | finding 6 for the second one |
| Lemma 5, repaired form | one event for each $\lambda$ | enough: each $\lambda_I$ is a fixed number, and Lemma 12 uses the event at $\lambda_0$ |
| Lemma 6, Proposition 8, repaired form | | their hypotheses hold for all blocks in $J_n$, since $\alpha_n\ge24n^{2/3}$ and $b+T+h_n<Y_n$ |

`part_law` is not used directly in sections 3 to 7.

**Section 3.** The three conditions use $[0,b]$, $[b,b+T)$ and $[b+T,\infty)$. They are independent up to the null event of a point at $b$. $B$ is chosen before $u_0$ and $G$, so there is no circle. In Lemma 10 the cut guards of the $J$ blocks are disjoint, they stay in $I$, and $J^2T\le\sqrt L$ allows $J\to\infty$. $\eta_1$ depends on $L$ and $M$ only. In Proposition 11 the inequality $|D_k-Z^k_I|\le{\rm edge}_I+N_I\mathbf 1$ holds in all cases, also for $k=*$ and if there are no two locally good blocks. The change from $S$ to the model is right: $\kappa_n\to0$ for fixed $L$, and only then is $n$ large against the $\kappa$ of Lemma 5. The rate at which this happens depends on $f$, but $\eta(L)$ does not. The limits are in the right order, $n$ before $L$.

**Section 4.** For $f_s$ I checked $\lambda_n=c_snu^{-s}$, $dy=\lambda_ndu$, $\frac{d\lambda_n}{dy}=-\frac su$, all lengths of order $n^{1/s}$, and all conditions of Proposition 11, which hold exactly for $1<s<\frac32$. The limit does not depend on $f$, since $e_L^k$ does not. It does not depend on $M$, since $D_k(P;J_n)/|J_n|$ does not. Lemma 14: $J_n$ is long in $u$, but the unit cells give $(v_n+1)C(2e\lambda)^{2/3}$ and $|J_n|\ge\lambda v_n$, so $v_n$ cancels. $C'$ does not depend on $\kappa$, because $v_n\to\infty$ for each $\kappa$. Bins that meet several cells are counted more than once, which is the right direction. Lemma 15: $u\propto\lambda^{-20/21}$ gives $dy\propto\lambda^{-20/21}d\lambda$. The subtraction loses the factor $\frac1{c_\kappa}$ with $c_\kappa=1-(1-\kappa)^{1/21}$. This is small, but fixed as $s\to0$.

**Section 5.** Integrability at $\infty$ is $\frac13+\frac1p>1$, that is $p<\frac32$. Dominated convergence on $[p_1,p_2]\subset(1,\frac32)$ has the bound $s^{-1/p_1}$ near $0$ and $Cs^{-1/3-1/p_2}$ near $\infty$. For $p\downarrow1$ the limits are taken in the order $p$, $\delta$, $\kappa$. All cells have their right end at most $\delta$, so one $o_\delta(1)$ serves for all.

**Section 6.** At infinite ends $r_0=e^{va_n}$, $r_1=\infty$, and $y=0$ is the side with large $\lambda_n$. At a pole $r_0=z$, $r_1=z+e^{-va_n}$, and $y=0$ is the pole. In both cases $\alpha_n$, $|J_n|$ and $Y_n-\beta_n$ are of order $a_n$, with $a_n\ge n^{2/3+c}$ and $a_n=o(n)$. So $24n^{2/3}\le\alpha_n$, $2h_n<Y_n-\beta_n$ and $\beta_n+2h_n\le\frac n2$ hold for large $n$. The powers of $v$ in the inside and the outside part are positive for $\sigma<\min(p-1,\frac32-p)$, and the constants do not depend on $v$. The substitution $s=w^{-p}$ gives $\frac1p\rho_k(s)s^{-1/p}ds$ over $[v^p,(2v)^{-p}]$. In Lemma 18 both parts are of order $a'=n^{1/p'}=o(a_n)$.

**Section 7.** Closeness for $k\le K$ and two probability vectors give closeness of the sums, for all near fits at once. All bins in `share` are occupied, and so are those in $m(P)$. Best lists in `best` are lists of near fits for every tolerance, so the statement covers them.

**By computer.** A dynamic programme over a grid of knots with both sides of each point, run from right to left. All simulations are of the Poisson model.

| $\lambda$ | $\rho_*$ | $\rho_1$ | $\rho_2$ | $\rho_3$ |
|---:|---:|---:|---:|---:|
| limit 0, $\frac{\sqrt e}2q_k$ | 0.8244 | 0.7500 | 0.0379 | 0.0153 |
| 0.03 | 0.817 | 0.738 | 0.040 | 0.017 |
| 0.1 | 0.801 | 0.715 | 0.046 | 0.018 |
| 0.3 | 0.756 | 0.645 | 0.062 | 0.022 |
| 1 | 0.660 | 0.494 | 0.102 | 0.030 |
| 3 | 0.524 | 0.307 | 0.112 | 0.049 |
| 10 | 0.363 | 0.156 | 0.077 | 0.041 |

* The table fits Lemma 15 and the table in [contents-tame.md, section 8](../notes/contents-tame.md). For $\lambda=1$ the grid steps $0.05$ and $0.025$ give the same numbers. Each row has $4\cdot10^3$ to $4\cdot10^4$ points.
* For $\lambda\ge30$ this simple grid gives too few bins, as that section reports for its own first version. So I did not test the exponent $\frac13$ of Lemma 14. The values there of $\rho_*\lambda^{1/3}$, between $0.68$ and $0.79$ for $3\le\lambda\le400$, fit the bound.
* *Proposition 13 and section 6 together.* An end with $\lambda_n=(u/a)^{-5/4}$ and $a=3000$, bins with $0.1\le u/a\le30$, four samples: $D_*/a$ is $3.174$ on average, with a range from $3.163$ to $3.186$. The integral $\int\rho_*(w^{-p})w^{-p}dw$ with a table of $\rho_*$ from other samples is $3.181$. For $k=1$ it is $2.281$ against $2.295$, for $k=2$ $0.437$ against $0.433$.
* *Blocks.* Two isolated points were planted, 100 samples each, and the points outside were drawn again. The lists between the two points changed in 20, 1, 0 and 0 of 100 samples for gaps of length 1, 2, 4 and 7 at $\lambda=1$. This fits Proposition 8.
* *Finding 1.* $c$, the least $h_n$, and $ne^{-ch_n}$ were computed from the definitions.

Not tested: Proposition 11 with real samples of a fixed density, fits with a positive tolerance, and the size of $\eta(L)$.
