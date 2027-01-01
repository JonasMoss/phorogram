# Referee report on `unique.md`

*By an AI agent. I had not seen the note before. I rederived every identity by hand, read the cited places in [ties.md](../notes/ties.md), [gap-smooth.md](../notes/gap-smooth.md) = [GS], [count-gap.md](../notes/count-gap.md) = [CG], [variance-tails.md](../notes/variance-tails.md) = [T] and [gap-lean.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/gap-lean.md), compared the statements of the cited Lean theorems, and ran the small programs of section 7. Nobody has checked this report.*

## 1. Verdict

**Theorems 1, 2 and 4 are correct. Theorem 2 needs two small repairs, in Lemmas F and G. Theorem 3 is true, but two steps of its proof are missing. Both are routine.** I found no fatal error.

| Result | Verdict |
|---|---|
| Lemma B' | Correct. It is already in Lean, as `curves_agree` |
| Theorem 1 | Correct |
| Lemma F | Correct after a stated repair: the height condition is needed on both sides of $B$ (F1) |
| Lemma G | Correct after a stated repair: the bound $\int_U\lvert G\rvert$ at the last bin, and a bound for $H$ (G1, G2). The proof can be made simpler, since $\mathcal V$ is just the affine functions (G3) |
| Theorem 2 | Correct, with F1, G1 and G2 |
| Theorem 3 | Gap in the write-up, repaired here (E1, E2). The cited block estimates are proved in the form used |
| Formula for the loss at a linear zero, the ties at $C=13$ | Correct. But not "at every $n$", only for $n\ge13$ (L1) |
| Lemma H | Correct |
| Theorem 4 | Correct. It can be made independent of [Ties], Lemma 5 (section 5) |
| Section 7 | One sentence contradicts Theorem 4 (L2) |

## 2. Lemma F and Theorem 2

**What I checked.**

* *Signs (4.2).* Correct. If $f(r)\ge\bar f$ for a maximum, then on the part that contains the turning point $f\ge\min(f(t),f(r))\ge\bar f$, and $f$ is not constant, so the mean is larger than $\bar f$. The case where the turning point is $t$ is included. The two derivatives of $\varphi$ are right.
* *Mixed derivative.* With $H=\frac ph$ one gets $\partial_b E_l=-\frac{2H^2-4H\bar f+2Hf(a)+2Hf(b)}h=-\frac{E_l+E_r}h$. Right. $E\ge H(H-2\operatorname{osc}f)>0$. Right.
* *Perron and Frobenius.* $M$ is symmetric, positive semidefinite, tridiagonal, with strictly negative entries next to the diagonal. If it is regular, $M^{-1}$ has positive entries only. If it is singular, the kernel is spanned by one $k>0$, and $k^{\mathsf T}Mw=0$ gives $\xi\beta k_m=0$. So semidefinite is enough.
* *Edge cases.* $l=u$: $w_l=0$, and the other term has a strict sign, as $r$ is then a variable or $r=v$. $r=v$: $w_r=\xi$. $l=u$ and $r=v$: $m=0$ and $\varphi'(x)\ne0$. End $0$: $u=0$ is fixed. Counts to the left or to the right at $u$, $v$ only change the fixed shares. Both $u$ and $v$ random: only $X_k$ moves, the observation at $u$ has another index and is fixed.
* *Free knots.* No knot strictly between $u$ and $v$ is at an observation, by the choice of $u$ and $v$ and because a bin has no knot inside. So $\nabla_s\Lambda=0$ and $M\ge0$.
* *Countable.* A zero of a $C^1$ map with injective derivative is isolated among all zeros, and a set of isolated points in $\mathbb R^{m+1}$ is countable. $\Lambda$ and $\varphi$ are $C^2$, so $\Psi$ is $C^1$.
* *Measurability.* The set of bad ordered samples for one choice is a projection of a Borel set, so it is Lebesgue measurable, and Fubini's theorem applies. The note should say this in half a sentence, as [Ties] does.

**F1. The height condition is needed up to $u$ as well.** *Place:* the last sentence of Lemma F asks $H>2\operatorname{osc}f$ in the bins from $B$ up to the knot at an observation, so between $B$ and $v$. The proof uses $E>0$ in **all** bins between $u$ and $v$, also to the left of $B$. Otherwise the entries of $M$ next to the diagonal can be zero (an empty bin) or positive, and the Perron-Frobenius step fails. *Repair:* ask for $H>2\operatorname{osc}f$ in all bins between $u$ and $v$. In Theorem 2 this is true, because it holds for all bins of $[0,1]$. In Theorem 3 see E2. Severity: small.

**Proof of Theorem 2.** Correct. The shared knots of Theorem 1 are knots of every best histogram, so also of the coarsest one. So each bin of $R$ has length at most $2\delta$. All heights are at least $\frac12\mathfrak m$, and $2\operatorname{osc}f\le\frac1{32}\mathfrak m$. So F1 does no harm. If $R$ has a knot at any observation in $(0,1)$, Lemma F applies on that side.

## 3. Lemma G

**The identity (5.1) is right**, and also the constants $c_1=2f(x_0)D(x_0)$ and $\kappa_1$. On a stationary chain with $8$ bins, for a quadratic $f$, both sides agree to $10^{-13}$. The Volterra step is right: $f\ge\mathfrak m$, the kernel is bounded, $\lvert e\rvert\le L$ at knots. The exponents are right: $L\le\varepsilon n^{-1/2}$ fails with probability $e^{-c\varepsilon n^{1/6}}=e^{-cn^{1/9}}$, the bins in $U$ are shorter than $Cn^{-10/54}\ll\vartheta=Kn^{-6/54}$, and there are $cn^{1/9}/K$ blocks. De-Poissonization is right, because (5.3) for one block is an event of the process $W$ on this block. The event contains all choices of $t_1,t_3,t_5$, so it does not matter that $R$ and $v$ are random.

**G1. The last bin.** *Place:* "$\int_U\lvert G\rvert\le C\sum h^3$", with the parts of bins that are only partly in $U$. For the bin that leaves $U$, $\bar f$ is the mean over the whole bin, and this bin can be long outside of $U$. So $\lvert G\rvert\le Ch'^2$ with $h'$ the length of the part in $U$ is not justified. *Repair:* let $x_1$ be the last knot in $U$ and work on $[x_0,x_1]$ only. All bins there lie in $U$. (5.1) at $t\le x_1$ uses $e$ on $[x_0,t]$ only, and (5.2) is needed at knots only.

**G2. A bound for $H$.** *Place:* "And $\int_U\lvert e\rvert\le CL$". This needs $\int_U H\lvert G\rvert\le CL$, not $\int_U\lvert G\rvert\le CL$, and no upper bound for $H$ is given. *Repair:* let $L_B=\int_B(H-f)^2$. Then $Hh\le Ch+\sqrt{hL_B}$, so
$$\int_BH|G|\le CHh^3\le Ch^3+Ch^{5/2}L_B^{1/2}\le C'h^3+C'L_B ,$$
and the sum over the bins between $x_0$ and $x_1$ is at most $CL$.

**G3. Simplification: $\mathcal V$ is the space of affine functions.** Differentiate (5.1) with $e=0$ twice:
$$2(fv)''=4(f'v)'-2f''v\quad\Longrightarrow\quad 2fv''=0 .$$
So the constants, the claim $\lvert v''\rvert\le C\max\lvert v\rvert$, the inequality of Dvoretzky, Kiefer and Wolfowitz and the Gronwall step are not needed. Directly: with $H=f+D'$ and $g=\frac12D'^2-(HG)'$ the equations $E=H^2-2(HG)'$ and $E'=2Hf'$ say $fD''=-g'$ in the sense of distributions, so
$$D(t)=\text{affine}-\int_{x_0}^t\frac gf+\int_{x_0}^t\!\int_{x_0}^xg\,\Bigl(\frac1f\Bigr)' .$$
Integrate the terms with $(HG)'$ by parts. $HG$ is zero at the knots and $f$ is $C^2$. So

> **at the knots in $U$, $D$ differs from one affine function by at most $CL$.**

(The formula was checked on the same chain: the second differences of the affine part are about $10^{-14}$, those of $D$ about $10^{-3}$.) Then (5.3) follows at once, with a constant $C'$ that does not depend on $K$. In the text as it stands $C'$ depends on $K$ through $CK^2\varepsilon^3$. This is harmless for large $n$, but should be said. The exponent $\frac19$ stays the same, because it comes from $\varepsilon n^{1/6}=\varepsilon^{-2}$.

## 4. Lemma B' and Theorem 1

**Lemma B'.** Correct. I went through steps 1 to 5 of [GS], section 3. Monotonicity is not used, and neither is $b-a$. Step 1: the sum of $\lvert\bar f_{i+1}-\bar f_i\rvert$ is at most $2\int\lvert f'\rvert$, so the variation of $H_P$ is at most $4\int\lvert f'\rvert\le4I$. At a place where both have a knot with different counts (3.3) gives $K\lvert D\rvert\le18CI$, which is enough.

*The note can claim more.* The Lean theorem `curves_agree` in `Rigid/Rigidity.lean` is exactly Lemma B', with $c_0=\frac1{1000}$ and without monotonicity. Its docstring says "Here `f` need not be monotone". The head of the note and section 2 should cite it.

**Shared knots.** The form used is proved. `shared_in_windows` in `Rigid/SharedKnots.lean` is for all positive $C^2$ densities on $[0,1]$ and finitely many windows, without monotonicity, and the knot belongs to **every** optimal list. This is the better citation, as `exists_local_cuts` is only about Poisson samples and cuts. The condition there (`KinkedAt`) speaks about every bin that meets $U$. So $U$ must lie inside a slightly larger interval with $f'\ne0$. This is so here, since $U$ is compact in an open set where one can choose it.

**Theorem 1.** Correct. The bound for $I$ needs one more word. $\int_e^x\lvert f''\rvert$ is **not** zero on the flat part: it keeps the value collected near $e$. But it is at most $2S\delta$ everywhere, and $b-a\le1$. So its integral is at most $2S\delta$, as claimed. The number of observations between random shared knots needs a bound that is uniform in the end points. The inequality of Dvoretzky, Kiefer and Wolfowitz gives it.

## 5. The linear zero: Lemma H and Theorem 4

**The formulas before Lemma H.** Correct. $H^2=s(R+S)$ follows from $E_l=H^2-s(R-S)=2sS$. The formula for the loss is right. By enumeration there is no pair with $v(P)=v(Q)$ for $C\le12$, and there are exactly the three pairs of the note for $C=13$. All three are compatible with one sample. The loss of the chain with counts $13,12,4,3,1,0$ is $89.4333$, as stated. One added knot is already enough: $(1,8,4)$ with the knot $(-3.5,1)$ of the other chain has the loss $89.552$.

**L1.** "With positive probability, at every $n$" is wrong for small $n$. The pairs need $13$ observations below $T$. So it holds for $n\ge13$ (with $T=1$ for $n=13$, and type $\beta$ for $n\ge14$).

**Lemma H.** Correct. Step by step:

* (6.1) holds, as $E_P$ and $A_P$ are both zero at the start and $E_P$ is continuous there. From $E_r=H^2+sp$ and $E_l'=H'^2-sp'$ one gets $H'^2-H^2=s(p+p')$. So $H_P$ jumps up at every knot.
* $t$ is a knot of $Q$: the slope of $D$ is positive before $t$ and at most $0$ after $t$, and $H_P$ never jumps down. This includes the case that $t$ is the start of $Q$. Then the added knot has the count $0$.
* $H_PG_P=H_QG_Q$ at $t_2$: $2(HG)'=H^2-E$ is the same for both on $[t_2,T]$, and both are zero at $T$. Right, also if $t_2$ is not a knot.
* *The integrated identity.* $E_P-E_Q=(H_P^2-H_Q^2)-2(H_PG_P-H_QG_Q)'$ gives $2s\int_t^{t_2}D=\int_t^{t_2}D'(H_P+H_Q)+2H_PG_P(t)$. The signs are right. With $\Sigma=H_P+H_Q$ nondecreasing, $\int_t^{t_2}D'\Sigma=-D(t)\Sigma(t+)-\int D\,d\Sigma\le-D(t)\Sigma(t+)\le-2D(t)H_P(t+)$. So (6.2) holds. If $t$ were a knot of $P$, the right side would be negative.
* *The added knot is allowed.* Its count $c$ satisfies $F_n(t-)\le c\le F_n(t)$, because $Q$ is allowed. The knots of $P$ on both sides of $t$ satisfy the same condition at their places. So the counts are in order.
* *Change of the loss.* In the split identity $d=G_P-D$ and $g=G_P$ up to sign, so $d^2-g^2=D^2-2DG_P<0$ for $0<D<G_P$. Right.

*Tests.* All $174\,251$ compatible pairs with $C\le10$, and $50\,038$ random compatible pairs with $C<60$: always a knot of one of them lowers the loss of the other one. The inequality $D(t)<G_P(t)$ at the last bump held in all random pairs. The largest quotient was $0.994$.

**Theorem 4.** Correct.

* *Use of [Ties], Theorem 4.* Legitimate. $2x$ is analytic and strictly monotone on $(0,1)$. The theorem gives the same observations and the same sides. I also reread case (B), which the first referee of [Ties] had asked for. It is right. If the start of a chain is at $X_{(1)}$, it is a common knot, and the part before it is empty.
* *(i).* $\kappa+s(R+S)>0$ is needed in each bin. On $\kappa>-sR_1$, with $R_1$ the content of the first bin, the right side of (6.3) falls strictly from $\infty$ to $0$. So there is exactly one chain for each length. $\partial_TM=-E(T)$ and $\partial_aM=E(a)$ are right. The branch points $-s(R+S)$ of one chain are different, so the functions $(\kappa+s(R+S))^{-1/2}$ are linearly independent, and the contents are determined.
* *(iii).* Right. The loss of $Q$ is $-2sCT+\text{const}$, and $\partial_T(M_Q-M_P)=\kappa$ is analytic and not constant.
* *(iv).* Right. $\kappa\ge0$, as the start $0$ may move to the right. With $s=2$ and total share $1$ the sum in (6.3) is at most $\sum\frac{R-S}{\sqrt{2(R+S)}}$, and by Jensen's inequality this is less than $\int_0^1\frac{dr}{2\sqrt r}=1$. Lemma H may be used with $T=1$, since both have the count $n$ there.
* The last sentence (no free cuts) is not needed: the proof already shows that the lists of knots are equal. It is also shown for free knots only.

*Simplification.* For $f(x)=sx$ and given contents, (6.3), or the explicit chain with a free start, shows that there is **at most one** stationary chain between two given ends. So the set $S$ of [Ties], Lemma 5, has at most one point, while the proof of [Ties], Theorem 4, produces uncountably many. So Theorem 4 needs neither the arcs nor the Perron-Frobenius theorem of Lemma 5.

*Numerical test.* For $f(x)=2x$ I enumerated all chains (every set of knots at observations with sides, every contents, all free knots from (6.3)). The least loss agrees with dynamic programming on a grid of $1500$ cells, up to about $10^{-6}$ from above. Let $d$ be the difference between the two least losses, and count only pairs whose numbers of knots differ or whose knots differ by more than $0.02$. The share of samples with a difference below $d$ is

| $n$ | samples | $d=10^{-2}$ | $10^{-3}$ | $10^{-4}$ | $10^{-5}$ |
|---|---:|---:|---:|---:|---:|
| 2 | 8000 | 0.094 | 0.0043 | 0.0001 | 0 |
| 3 | 6000 | 0.215 | 0.013 | 0.0007 | 0.0002 |
| 4 | 1200 | 0.405 | 0.033 | 0.0033 | 0 |

It falls about in proportion to $d$, or faster. So there is no sign of a tie with positive probability.

**L2.** *Section 7, "None of normal, exponential and Beta$(a,b)$ with $(a,b)\ne(1,1)$ is settled completely."* This contradicts Theorem 4. $2x$ and $2(1-x)$ are Beta$(2,1)$ and Beta$(1,2)$. They are settled for every $n$.

## 6. Theorem 3

**The citation of [CG], section 4.2, is right.** The bound $\Pr(\mathcal E_j^c)\le Ce^{-c\lambda_j^{1/6}}$, the agreement in block $j$ on $\mathcal E_j$, the number of blocks per shell [T, (2.8)] and the step to fixed $n$ are proved there in the form used. [T], Lemmas 2 and 4, need only that no bin contains $K_E$, and one shared knot inside $K_E$ gives this. [CG], Lemma 2, needs that $f$ is convex beyond $K_E$. This holds because $f$ is tame, and it is the reason why "tame" is needed. The note should say so. The sum over the shells is right: $\lambda$ falls geometrically because $\theta$ is bounded away from $1$, and for the same reason the mass beyond $x$ is comparable to $\lambda(x)/n$. Tightness follows by Markov's inequality, since only occupied bins are counted.

**E1. Blocks next to $K_E$.** [CG] uses $u_j$ blocks on **both** sides of block $j$. For a block with only $i<u_j$ blocks between it and $K_E$ it has the bound $Ce^{-c\sqrt i}$ only. This is not small for small $i$. So "a block at $x$ with $\lambda(x)\ge\kappa_1$ lies between two shared knots off an event of probability $Ce^{-c\lambda^{1/6}}$" is false next to $K_E$. *Repair:* let the compact middle part reach beyond $K_E$ by a constant factor. The $u_j$ blocks around $j$ change $x$ only by a factor $1+O(c_1)$. So all blocks beyond the longer middle part have enough blocks on both sides, and [gap-lean.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/gap-lean.md), Theorem 6, covers the rest.

**E2. Lemmas G and F between two shared knots.** Lemma G is stated for $[0,1]$ with $f$ positive and $C^2$ there. Its bound for $L$ compares with equal bins on the whole interval. In Theorem 3 this comparison is not available: $f$ may not even be in $L^2$ at a pole. "Lemma G, used for the best histogram between two shared knots" needs a comparison between two **random** knots $a$ and $b$. *Repair:* fix a grid of width $n^{-1/3}$ on the middle part. Between $a$ and $b$ use its cells, and join the two cut cells at the ends to their neighbours. The sum of the errors of the whole cells is at most that of the full grid. The two end bins add at most $C(n^{-1}+\max(\Delta W)^2n^{1/3})$, where the maximum is over all intervals of length at most $2n^{-1/3}$. This is at most $\frac{C\log n}n$ with probability $\to1$. So $L_{[a,b]}\le Cn^{-2/3}$ up to any factor that tends to infinity, for all $a,b$ at once, and this is below $\varepsilon n^{-1/2}$. The rest of the proof of Lemma G uses data in $U$ only.

For Lemma F take one interval $U$ on **each** side of the turning points, inside the middle part. Then $u$ and $v$ both lie in the middle part, where all heights are at least $\frac12\mathfrak m$ and all bins are short. So the condition of F1 holds.

One more word is needed: [gap-lean.md], Theorem 6, is about pieces, where $f'\ne0$ and $f$ is convex or concave. As $f$ is tame, the middle part consists of finitely many pieces, and one finds shared knots close to both sides of each point where two pieces meet. Then Lemma B' applies across this point, as the note says.

**The part "What is left".** It is a heuristic reduction, and it is used only as such. The claim that the singular cases are countable is plausible (the argument of Lemma F shows that $T$ is stationary along the arc at a singular point, and Lemma 5 excludes a constant $T$), but it does not follow from [Ties], Lemma 5, alone, since there the ends are fixed.

## 7. Computations

* *Signs in Lemma F.* $20\,001$ zeros of $\varphi$ for random densities with one turning point (powers between $1.1$ and $6$ on both sides, maxima and minima): no wrong sign beyond rounding.
* *Motion of the chain.* $139$ random stationary chains with positive definite $M$ and one to four free knots: if $v$ moves to the right, all free knots move to the right.
* *(5.1) and G3,* the ties at $C=13$, *Lemma H,* and *Theorem 4 for small $n$*: see the sections above.

## 8. List of changes, by importance

1. E2: a version of Lemma G between two random shared knots, for Theorem 3.
2. E1: a longer middle part, for Theorem 3.
3. F1: the height condition in Lemma F for all bins between $u$ and $v$.
4. G1 and G2: work between the first and the last knot in $U$, and bound $H$.
5. L2 and L1: the sentence on named densities, and "every $n$".
6. G3: replace $\mathcal V$ by the affine functions. The proof gets shorter.
7. Cite `curves_agree` for Lemma B' and `shared_in_windows` for the shared knots.
