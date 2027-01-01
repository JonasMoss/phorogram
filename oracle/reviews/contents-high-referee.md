# Referee report on `contents-high.md`: windows with many observations

*Referee report by an AI agent.*

This agent did not write [the note](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/contents-high.md). I read the whole note, [contents-critical.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/contents-critical.md) as it stands now, the definitions, and the statements of the cited Lean lemmas. I read the proofs of the lemmas whose uniformity matters. Nothing was built in Lean.

## Verdict

**Correct after small repairs.** I found no false theorem and no wrong constant in a displayed bound. F1, the limit $p\uparrow3/2$, Lemma U and the use of Lemma U for F2 hold.

There are two gaps. Both have repairs of a few lines:

1. Hypothesis (C) of Theorem A is too weak for a bin that contains both ends of the window. Lemmas C and E prove the stronger statement that is needed.
2. Step 2 of Proposition A1 applies `tube_limit` on an interval $S(I)$ that moves with $i$.

The uniformity claims about the Lean lemmas are true. Proposition A1 can be made clearly shorter (section "Simplifications"): only `dens_tube` and `dens_robust` have to be uniform, and only on $[0,1]$.

| Part | Verdict |
|---|---|
| Section 1, identity (1) | correct |
| Proposition A1 | correct with finding 2 |
| Theorem A from A1 | correct with finding 1 |
| Lemma C | correct |
| Lemma D | correct |
| Lemma E | correct, should be stated for more intervals (finding 1) |
| Lemma U, both forms | correct |
| F1, assembly | correct, one citation does not fit (finding 3) |
| Lemma P | correct, wording (finding 5) |
| Section 8 | correct |
| From Lemma U to `CellGoal` | nothing is missing |

## Findings

### Errors

None.

### 1. (gap) (C) does not cover the second cut of a bin that contains both ends

*Where.* Theorem A, hypothesis (C), and section 3.2: "If one bin contains both ends, cut twice."

*Problem.* (C) bounds the split cost at $v$ for *bins of near fits*. Let $[l,r)$ be such a bin with $l<a<a+w<r$. After the cut at $a+w$ the piece to be cut at $a$ is $[l,a+w)$. This is not a bin of a near fit, and (C) says nothing about it. The two bounds for $[l,r)$ do not imply a bound for the second cut. Example with three pieces of length 1, from left to right:

| | left piece | window | right piece |
|---|---:|---:|---:|
| mean of $nf$ | $p+\frac32E$ | $p$ | $p$ |
| error of the count | $-\frac32E$ | $E$ | $-E$ |

By (1) the split cost of the whole bin is $0$ at both ends of the window. But the cut of $[a,r)$ at $a+w$ costs $2E^2$, for every $E$. Theorem A assumes nothing else about $f$ outside of the window, so the step is not proved from its hypotheses.

*Repair.* State (C) for all intervals $[l,r)$ that lie **inside a bin of a near fit** and contain $v$ in the interior. The two cuts are then covered in either order. The lemmas give this without change:

- Lemma C is proved for all $l<v<r$, near fit or not. In its statement write "all intervals $[l,r)$" for "all bins".
- The proof of Lemma E uses only $l>0$. So state it in two parts. (i) With the stated probability the bound holds for all intervals $[l,r)$ with $0<l<v<r$. (ii) By Lemma D bins of near fits have $l>0$, and then so do all intervals inside them.

In Lean this also keeps the two properties apart. `CutOK` has the form "for all $l,r$", and Lemma E would need it for all $l>0$ only.

### 2. (gap) `tube_limit` on a moving interval

*Where.* Proposition A1, Step 2: "Let $Z(SP)$ be the same for $\varphi$, $SP$, $SX$ and $S(I)$" and then "By `tube_limit` for the fixed density $\varphi$, applied to $SP$".

*Problem.* `tube_limit` fixes $l,r$ before $e$ and before "for all large $n$". The interval $S_i(I)$ depends on $i$. For $I=[0,1]$ there is no problem, but Step 4 needs $[0,2d]$ and $[1-2d,1]$ too. As written this is a uniformity assumption in $l,r$.

*Repair.* Use $I$ and not $S(I)$ in $Z(SP)$. The end points move by at most $\sigma'$, and the integrand is at most $T\max\varphi/a$. So this adds one term to (2):
$$|Z_i(P)-Z(SP)|\le CT\Big[\frac{\sigma'L^2}{a^2}+\frac{M}{aL^2}+\frac{M}{aT^2}+\frac{\sigma'}a\Big].$$
It is small for fixed $a$ and large $i$.

### 3. (small) `Approx.example_law` is not about `IsProfile`

*Where.* Section 6, "By `Approx.example_law`", and row 6 of the plan.

*Problem.* This lemma has the hypothesis `Approx ρ`. F1 is stated for `IsProfile ρ`, and only the direction from `Approx` to `IsProfile` is in Lean.

*Repair.* Use `IsProfile.law` with `window_ex` and `total_avg`, as Lemma 7 of contents-critical.md does. The proof of `example_law` can be copied, with `IsProfile.law` in place of `Approx.law`. Also, `ge_of_avg` asks for one lower bound $c$ for all $b\in(\lambda,M)$, but the lower bound here contains $b^{-1/3}$. Apply it with $M$ close to $\lambda$, and then let $M\downarrow\lambda$.

### 4. (small) `excess_of_near` asks for the whole `Budget`

*Where.* Section 3.2, "So the excess is at most $e$ (`excess_of_near`)", for the density $\varphi_i$.

*Problem.* `Budget f M n X` has two halves: the least loss, and a bound of the count with the factor exactly $24T$. Step 1 transports the first half from $\varphi$ to $\varphi_i$. The second half does not go over with the same factor 24 for partitions with a large loss.

*Repair.* Two ways.

- The proof of `excess_of_near` uses the first half only. State it with this half.
- `budget_tight` is itself uniform. In its proof $M=(C_1+C_2+24C_1)/\delta$ with $C_1=\int f'^2+2$ (`oracle_risk`) and $C_2=C(1+\int|f'|)$ (`Dens.majorant`), and $n$ only has to satisfy $n^{1/3}\ge2$. So it holds for all $\varphi_i$ with one $M$, and the transport of the least loss is not needed here.

The constant $\varepsilon$ of `excess_of_near` depends on $M$ and $e$ only, so it is uniform in the density.

### 5. (unclear) Lemma P: "for all cells"

*Where.* Section 7, "the conclusion of Theorem A holds for all cells in the places with $\lambda<n\psi<2\lambda$, with probability at least $1-C\delta$".

*Problem.* This reads as one event for all cells at once. That is false: the number of cells tends to infinity while each has a fixed number of observations. The proof gives the bound for each single cell, uniformly in the cell, and this is what section 6 uses.

*Repair.* "For $n\ge n(\lambda)$ and each cell $J$ in these places the conclusion holds for $J$ with probability at least $1-C\delta$."

### 6. (unclear) The order of the constants in A1

*Where.* Steps 2 to 4.

The order works, but it is spread over the text, and $d$ is chosen in Step 4 after it was needed in Step 2. An order without a circle is:
$$\varepsilon,\delta,K\to\vartheta\to M\to(a_0,\beta)\to d\to a\to e\to L\to(i_0,N_0).$$

- $a_0$ and $\beta$ come from `dens_tube` and `dens_robust` with $\Lambda=M+2$, mean bound $\vartheta\delta$ and lower bound $\frac12\min\varphi$. They do not depend on the intervals, so $d$ may come later.
- $d$ comes before $a$ and $e$, because `tubeRate_lim` and `tube_limit` depend on the intervals.
- $e$ depends on $a$, $\vartheta$, $\delta$ and $d$. Take $e\le1$.
- $L$ depends on $a$, $M$, $\vartheta$. Then $\sigma'$ is small and $N$ is large.

`dens_tube` and `dens_robust` bound a mean, so one use of Markov's inequality is needed. Say that $\delta$ there is $\vartheta\delta/C$.

### 7. (small) Other places

- Step 4: `badUps` contains $2\cdot$`weakUps`, and the sum is over all intervals of $K$. So "at most $\vartheta T^2$" needs $\vartheta/(2|K|)$ in `dens_robust`, or one use of it on $[0,1]$. "At most $\vartheta T^2$ by (3)" for the two end pieces is about $9\vartheta T^2$. The number 5 in $\mathrm{ups}-5\vartheta T^2$ should be a constant $C$.
- Lemma C: the sum over $j\ge0$ is over infinitely many events. This is right. For Lean one may stop at the length where the expected count is at most $n$, as in Lemma D.
- Lemma U for all arms: "$|\log v|\ge u_0$" should be $v\ge e^{u_0}$ at infinity and $v\le e^{-u_0}$ at a pole.
- Theorem A should say that $f$ is $C^1$ on $J_i$. The convergence implies it only by the notation.
- Section 10 quotes 1,430 lines for contents-critical.md. That note now says 1,390, and 3,350 for the sum.

## Uniformity in the density

I read the proofs. For all lemmas the constants in front are chosen before the density, or depend on it as listed.

| Lemma | What the bound on $n$ depends on | Uniform |
|---|---|---|
| `spot_sum` | $T_0=\max(2,\ w^{-4},\ 2/(\varepsilon_0w^4),\ w^8/\mu)$, with $w=w(\Lambda,\delta,lo)$ and $\mu$ the probability of $[c,d]$ | yes, given $\mu$. Moreover $\mu\ge lo\,(d-c)$, and $\mu=1$ on $[0,1]$ |
| `dens_tube` | $T_0$, $1/a$ and at most $2\lvert S\rvert$. Here $\varepsilon_0$ depends on $a,w$ | yes |
| `dens_robust` | $T_0$ only. $\beta_0$ and $\varepsilon_0$ depend on $w$ | yes |
| `good_sample` | $k,\eta,\delta$ and the constant of `failure_transfer`, which is universal | yes |
| `near_budget` | $M,\delta$. The constant of `near_time_majorant` depends on $M$ | yes |
| `budget_tight` | $n^{1/3}\ge2$. $M$ depends on $\delta$, $\int f'^2$, $\int\lvert f'\rvert$ | yes for a bounded family |
| `card_between` | $c,M,\beta$. The density stands after "for all large $n$" in the statement | yes, by its statement |
| `inside_deviation` | one sample, no limit | yes |
| `tube_limit`, `tubeRate_lim` | the density and the interval | **no**, and the note uses them for the fixed $\varphi$ only |

So the note is right about all of them. The statements of `spot_sum`, `dens_tube` and `dens_robust` in Lean hide this. If $[c,d]=[0,1]$, then $\mu=1$, and the new statement of `spot_sum` has $T_0$ before the density. This is a change of a few lines.

## Simplifications

### A. A1 with less uniformity

Let $P'=SP$ and $X'=SX$. Then $X'$ is a sample from the fixed density $\varphi$, $P'$ has excess at most $2e$ for $\varphi$ (Step 1), and **$P$ and $P'$ have the same contents**. So most of `unit_law` can be used for $\varphi$ and $P'$ without change.

1. *Upper bound of the count.* `ups_limit` for $\varphi$ gives
$$\mathrm{occupied}(P)=\mathrm{occupied}(P')\le\mathrm{ups}(P')\le\kappa T^2\!\int(\varphi|\varphi'|)^{1/3}+\vartheta T^2 .$$
No tube time is needed.
2. *Lower bound of the count.* Let $I=[2d,1-2d]$. By `ups_eq` and `contacts_card` for $P$,
$$\mathrm{occupied}(P)=\mathrm{ups}(P)-\mathrm{contacts}(P)\ge\mathrm{ups}(P,I)-C\vartheta T^2,$$
because the term $\mathrm{ups}(P,[0,2d]\cup[1-2d,1])$ in the bound for the contacts cancels. So no bound for up-crossings near the ends is needed. Then `dens_tube` for $\varphi_i$, estimate (2) and `tube_limit` for $\varphi$ give $\mathrm{ups}(P,I)\ge\kappa T^2\int_I(\varphi|\varphi'|)^{1/3}-3\vartheta T^2$, **for this one interval** and in one direction.
3. *Contents.* Let $Q'$ be the completion of $P'$. `completed_borel` for $\varphi$ gives the Borel law for $Q'$, since the excess is at most 1. By 1 and 2, $\mathrm{ups}(P')-\mathrm{occupied}(P')\le C\vartheta T^2$. The rest is the last part of the proof of `unit_law`, word for word.

So `good_sample`, `near_budget` and `inside_deviation` are not needed for $\varphi_i$, and Step 5 (row 12, 70 lines) disappears. Rows 10 and 11 get shorter. What must be uniform is `dens_tube` and `dens_robust` on $[0,1]$ only. The place where near optimality in the original coordinates is needed is seen more clearly: only in the bound for the contacts.

### B. Only two limit shapes

Lemma U needs $\varphi\propto1/(1+cs)$ with $c=\sqrt2-1$ or $c=\frac1{\sqrt2}-1$ only. For both, the two intervals $[0,\frac12]$ and $[\frac12,1]$ serve as $G=K$ in Step 4. On each of them $|\varphi'|$ varies by a factor of at most $1.46$, so $|\varphi'-a|\le0.19|a|$ for the middle value $a$, and the condition with $\frac14$ holds for $\varphi_i$ with large $i$. On all of $[0,1]$ the factor is 2 and the condition fails, so one interval is not enough.

### C. A1 cannot be avoided for F2 by Lemma P

I tried this. On a critical arm with $\psi\sim u^{-3/2}$ the density of a cell differs from the limit by about $1/u$, and $u\approx(n/\lambda)^{2/3}$. The condition $N^3\vartheta\lesssim1$ then means $\lambda\lesssim n^{2/11}$. The cells with larger $\lambda$ carry a fixed share, about $\frac9{11}$, of the count. So the remark at the end of section 7 is right.

### D. One of the two routes to F1

If F2 is formalized, then sections 6 and 8 of the note and Lemma P are not needed. Lemmas 5, 7 and 8 of contents-critical.md give the same from Lemma U, with fewer constants, since bad cells are hidden in one integrable function. If only F1 is wanted, Lemma P with Lemma C and Lemma T is the shortest way, and A1, D and E are not needed. I would keep section 6 only as a corollary.

## What I checked and found correct

**Section 1.** Both computations of the constant, including $\int(\varphi_0|\varphi_0'|)^{1/3}=2^{-1/3}$.

**Identity (1).** From $n^2\mathrm{loss}=(e^2-p^2)/h$ for one bin, for the loss $\int H^2-2\int Hf$. Tested in $10^6$ random cases, and so was the identity for three parts in Lemma D.

**Proposition A1.**

- *Step 1.* The formula for $S''$ is right. The loss formula is right. The quotient $(\varphi\circ S)'/\varphi_i'\to1$ and Cauchy's theorem give the factor $1+O(\sigma')$ for bins of every length, so it holds for all partitions at once. $S$ is a bijection of the partitions, so least losses compare too, and the excess $2e$ follows from $\sigma'M\le c_0e$.
- *Step 2.* The gap is zero at every knot, so the shift inside a bin is as stated, with $|S''|$ and not $|S'-1|$. For normal bins $ch\le CNh^2\le CL^2T$. The total length of long bins and of high bins is right. The three terms of (2) are right. The histogram covers $[0,1]$ (`covers`), so there are no other places.
- *Step 3 and 4.* `contacts_card` with $D=S=\emptyset$: `hbad` holds because its premise is false. The factor $c'\in[\frac12,2]$ of `NearBetween` halves the slope bound only. $\mathrm{occupied}=\mathrm{ups}-\mathrm{contacts}$ is `ups_eq`. Near optimality between the knots is used for $\varphi_i$ and $P$ only, and the transported partition is never claimed to be near optimal.
- *Step 5.* `inside_deviation` on $[0,1]$ is allowed, with $E=(M+1)T/lo$. The error is $O(T^2/q)$ with $q\to\infty$ depending on $N$ only.

**Theorem A.** The scale of (C) is right: $\kappa'\nu^{4/3}/(n^2w)$ becomes about $\kappa'N^{-2/3}$ on $[0,1]$. The passage from $(\nu/N)\varphi_i$ to $\varphi_i$ costs $O(N^{-5/6})$. Knots of $P$ inside $(0,1)$ are knots of $B$. $w_i^*\asymp\nu_i^{2/3}$, so the relative error comes out. $\tau$ may depend on the sample. No regularity outside of the window is used.

**Lemma C.**

- $nf\le\lambda/x$ to the right, from "$xf$ falls". The dyadic sums, the $O(\log\lambda)$ small scales and the empty interval of length $\lambda^{-4/3}$ are right.
- $|e_1|\le p_1/6$ needs only that the expected count is continuous and grows, which holds for every density. Places without mass do no harm.
- The constants: $(1-\frac1{1.38})^2=0.0758$, $\frac2{36}=0.0556$, $2\log2=1.3863>1.38$. This leaves little room in the last one, but the limit is exact and only small errors are added.
- Case (ii): $2\cdot1.38=2.76$ and $2.76\cdot1.38=3.81$. If $\bar p_2=0$ we are in case (i). $p_1\ge q$ because $l<x_1$. The sum over the scales $2^jq$ converges, with $p_2\le q$.
- The two cases are complete. No property of $f$ to the left of $x_1$ is used, so poles there are allowed.
- *Numerics.* For $\psi=u^{-5/4}$ and $\log v=40$ I computed the largest split cost over a dense set of $l,r$, in units of $\lambda^{4/3}$, with extra mass of $0.01$, $1$ and $30$ times $q$ to the left and with very long empty left parts. The median over 10 samples (4 for the last) was 1.8, 0.73, 0.55, 0.28 for $\lambda=30,300,3000,30000$. I looked at the place of the maximum in one sample for each $\lambda$. It was a bin with two short sides, not a bin that reaches to the centre.

**Lemma D.**

- (a), (b), (c) hold as stated. In (a) $s>p_*\ge1$ is needed for the convergence of the integral, and it holds.
- All three events have the stated probability. In event 3 the bound $m/(q+m)^2\le1/(4q)$ covers a left side that is much heavier than the right side. A second pole beyond $x_1$ or $x_2$ costs only the bound "expected count at most $n$".
- The case distinction is complete, also for $l=0$. All cuts lie between $l$ and $r$, so they are in $D$. In both cases the gain has a positive lower bound for given $n,y$, as is needed for near fits.
- The numbers $\frac19<\frac14$, $\frac16-\frac1{20}$ and the three error bounds are right.
- *Numerics.* I took all pairs of a left end $l\le0$ and a right end $r>2y$ at observations (up to 1500 each), $\log(1/y)=12$ and $30$, $\lambda=1,3,20$, and nine pairs of sides: $\psi=u^{-3/2}$ against nothing, $u^{-3/2}$, $u^{-1.15}$, $u^{-4}$, $|x|^{-1/2}$, a constant and $1/(u\log^2u)$, also $u^{-3}$ against $u^{-1.2}$ and $1/(u\log^2u)$ against $u^{-3/2}$. In all 324 samples every such bin could be improved by the division of the proof. If the left side is much heavier, the gain for $l$ close to $0$ is a small multiple of $yP^2$. This agrees with the proof, where the gain in the first case is a multiple of $q^2/y$ and not of $yP^2$.

**Lemma E.** With $l>0$ the function falls on all of $[l,v]$, so case (i) of Lemma C is the only one. The sums on the right and the bound for $r>x_1$ with $n=\lambda/\psi(v)$ are right.

**Lemma U.** The negation gives a sequence with $n_i\to\infty$, since $\psi$ is bounded. (C) holds at both ends with a changed $\kappa'$. The limit shapes are those of Lemma 2 in contents-critical.md. "A side of a pole that is not live has bounded $f$" is right in Lean: such an end is `Dead`, and `Mild` contains a bound for $f$.

**Assembly of F1.** The order $\varrho\to(\varepsilon,\delta)\to\Lambda$, then $n\to\infty$, $\eta\to0$, $b\downarrow\lambda$ is right. $\Lambda$ does not depend on $n$ or $b$. The bound in a bad cell is right, with $\nu^{2/3}\le2w^*$. A measurable hull of the bad event is needed for its mean. One majorant serves all $k\le K$. The two incomplete cells and the bins at the end points are treated correctly. The two events have probability at least $\frac34$ each, so a common sample with a near fit exists.

**Lemma P.** The comparison of the laws, the comparison of the losses with $\int H\le1$, and the use of $N^3\tau\le1$ are right. $N$ is bounded for fixed $\lambda$, which is the point.

**Section 8.** The bound $5S$ for $p\ge\frac54$ and $S\ge1$, the integral $S^{-\alpha}/\alpha$, and the limit for $k=0$.

**What contents-critical.md needs.** I compared Lemma U for all arms with `CellGoal`: the quantifiers ($\Lambda,v_0$ before $n$ and $v$), one single cell, outer probability at most $\delta$, sizes $1\le k\le K$, relative error, every domain, and live ends with every finite $p_*$ (also $p_*=1$ and $p_*=\frac54$). All agree. At a pole the condition $n\psi\ge\Lambda$ is taken at the other end of the cell, which changes $\Lambda$ by a factor near 1. There is no circle between the two notes: Lemma 3 there does not use (U).

**Not checked again.** The proof of Lemma 3 in contents-critical.md, which has its own report, and the simulations in section 9.
