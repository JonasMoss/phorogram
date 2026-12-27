# Quantitative uniqueness and exact counts for random ramp samples

**Lean proves force separation and the resulting certificate for exact counts.** The target density is $f(x)=2x$ on $[0,1]$, with the closed count convention. The continuous probability theorems in Lean use iid observations with a bounded sampling density, which may differ from the target. See [ramp-runs](ramp-runs.md) for the candidate theorem and [ramp-decisions](ramp-decisions.md) for worst-case bit bounds.

For a nonempty sample of distinct interior points, let $V$ be the minimum integrated squared error. A composition records the positive counts in bin order. Minimize the loss separately within each feasible composition, allowing empty intervals. Let $G$ be the second smallest of these minima minus the smallest, counting ties, with $G=+\infty$ if there is only one composition. Equivalently, $G\le e$ means that two feasible placements with distinct compositions have loss at most $V+e$. Lean uses this latter event, `NearTie X e`. Moving a free cut infinitesimally within the same composition cannot trigger it.

**Gap theorem.** For iid observations on $[0,1]$ with density bounded by $M$, set
$$a=(10^4 n^9)^{-1},\qquad C=4096 n^5,\qquad L=256 n^3.$$
For $0<e\le a^2/(128C)$,
$$\Pr(G\le e)\le 16Mn\left(2n+\frac{8(C+nL)}{a}\right)\frac{e}{a}.$$
For every $e\ge0$ a simpler bound is
$$\Pr(G\le e)\le 5.6\cdot10^{13} M n^{24}e.$$
The constant is loose. Above the probe range the second bound exceeds one. At zero, take the limit from above. For ramp sampling $M=2$. The proof takes a union over observations, with no factor for the number of compositions.

## Proof status

* [`force_separation`](../lean/LinearZero/RampSeparation.lean) proves the deterministic implication [`Separation X e a`](../lean/LinearZero/RampGapDecision.lean) throughout $0\le e<1/(625 n^8)$. The result includes exact ties. The local theorem restricts the witnesses to the two minimizing placements and single exchanges at a shared observed knot with matching count.
* [`nearTie_probability` and `nearTie_polynomial`](../lean/LinearZero/RampGapResult.lean) prove the two bounds above, using outer probability. They combine force separation, [transport](../lean/LinearZero/RampGapMove.lean), [curvature](../lean/LinearZero/RampGapCurvature.lean) and [integration over one observation](../lean/LinearZero/RampGapLaw.lean). Lean uses the reduced loss, which drops the constant $4/3$. The [product lemma](../lean/LinearZero/RampGapMeasure.lean) permits nonidentical marginals under explicit regularity and domination assumptions.
* [`certified_probe` and `ae_eventually_exact`](../lean/LinearZero/RampGapResult.lean) prove correctness on acceptance and almost sure eventual success for all admissible approximations. [The adaptive test](../lean/LinearZero/RampGapProbe.lean) has rejection probability at most $2nM2^{-j}$ and an expected cost bound given polynomial per-round costs. The [bit cost note](ramp-bits.md) gives the formal bounds for binary input, integer comparisons and selected routines of the rational solver. The full running time and the discrete case in Section 5 are arguments on paper.

## 1. Force separation at a fixed sample

Fix $0\le e<1/(625n^8)$. Take any two feasible placements with distinct compositions and loss at most $V+e$. [Minimize within each composition](../lean/LinearZero/RampAttain.lean), obtaining placements $P,Q$. No uniqueness assumption is needed. An [empty interval after an occupied bin](../lean/LinearZero/RampComposition.lean) would allow that bin to expand and strictly decrease loss at unchanged composition. Thus only leading empty intervals can remain. Since $V\le 1/3$ by the uniform bin, $\int H^2\le(\sqrt{1/3+e}+\sqrt{4/3})^2<4$ for both placements. Every occupied bin has share at least $1/n$, so its height is at most $4n$ and width at least $1/(4n^2)$.

Give a bin spanning cumulative shares $S,R$ the level $\lambda=h^2-2(S+R)$. At a cut between occupied bins the derivative of loss with respect to its position is $\lambda_R-\lambda_L$, using the adjacent levels. At the start of the occupied region after a leading empty interval it is $\lambda_1$. This follows by differentiating $p^2/w-2p(u+v)$ for endpoints $u,v$. At a free cut the derivative vanishes. At a lower bound it is nonnegative and at an upper bound nonpositive.

For each observation, assign the derivative of the knot there, or zero if absent. Call this number its force. For the observation of rank $i$, a strictly positive force at a composition minimum identifies cumulative count $i$ and a strictly negative one identifies $i-1$.

Include both placements formed by exchanging the tails of $P,Q$ at any common observed knot with the same count. Each is feasible with loss at most $V+2e$, since the sum of their losses is unchanged. Their free knots still have derivative zero. At the splice use the actual derivative, which may lack the minimizing sign. [The sign rule and the splice lemma](../lean/LinearZero/RampGapTest.lean) justify these steps.

**Force separation.** Among these placements, including $P,Q$, there are two whose forces at some observation differ by at least $a$.

Suppose all such differences are smaller. Write $\lambda_P(k)$ for the level of the occupied bin containing rank $k$, and put $F(k)=\lambda_P(k)-\lambda_Q(k)$. A jump between consecutive ranks is zero inside a bin and equals the force at a cut between bins, with zero for a free cut. If both jumps have magnitude below $2a$, then $|F(k+1)-F(k)|\le4a$. If either jump has magnitude at least $2a$, both placements have forces of the same sign at the same observation. The sign rule identifies the same cumulative count, so the jumps differ by less than $a$.

To bound $F$ at one rank, mark any observation where either original force has magnitude at least $2a$. At a mark the two placements share a knot and its count. Compare $P$ with the placement formed from its prefix and the tail of $Q$. Their left levels cancel in the force difference. Thus the right levels differ by less than $a$, giving the desired bound at the first rank after the mark. This works even if the marked count is zero.

If there are no marks, neither placement can have its first occupied bin start at 0. Otherwise the occupied widths sum to one. The increments $y-x$ for $x=\sqrt S$, $y=\sqrt R$ also sum to one. At least one bin has width $w\ge y-x$. Since $p=R-S\ge1/n$, we have $y-x=p/(x+y)\ge1/(2n)$. For that bin,
$$h=p/w\le x+y,\qquad \lambda=h^2-2(S+R)\le -(y-x)^2\le -1/(4n^2).$$
But the first level is nonnegative by optimality under insertion of a leading empty interval. All jumps have magnitude below $2a$, so no level can fall below $-2na>-1/(4n^2)$. This contradiction is [proved in Lean](../lean/LinearZero/RampGapStart.lean). Thus, in the unmarked case both first levels have magnitude below $2a$ and $|F(1)|<4a$.

Starting at the rank found in either case, at most $n-1$ steps give [the uniform bound](../lean/LinearZero/RampLevels.lean) $|F(k)|\le4na$ at every rank. For the remaining estimates we allow $8na$.

[Read both compositions backwards](../lean/LinearZero/RampSuffix.lean) from the common endpoint 1. For matching bins of share $p$, the squared heights differ by at most $8na$. Since both heights are at least $1/n$, the widths differ by at most $p(n^3/2)8na=4pn^4a$. Summing over the matched suffix, the endpoint discrepancy at cumulative count $j$ is at most $(1-j/n)4n^4a$.

At the first mismatch let the larger share be $p$ with height $h$, width $w$ and right endpoint $T$. Write $q<p$ for the other share, $g^2=h^2+2(p-q)$ and $d_0=q/g$. The other bin has squared height within $8na$ of $g^2$. Its left endpoint is therefore $T-d$ with $|d-d_0|\le4n^4a$, charging an additional $4qn^4a$ to the smaller share. This point is compatible with the count for splitting off share $q$. The [split estimate](../lean/LinearZero/RampGain.lean) even allows error $8n^4a$. Put
$$D=q-hd,\qquad J=2d(w-d)-D.$$
At $d_0$ both expressions are at least $q(p-q)/g^2\ge1/(25n^4)$ by the split argument in [ramp-runs](ramp-runs.md). Their absolute derivatives are at most $10n$ on $[-1/8,w+1/8]$. Both remain at least $1/(50n^4)$. This implies $0<d<w$. Splitting decreases loss by
$$\frac{wDJ}{d(w-d)}\ge4DJ\ge1/(625n^8)>e,$$
contradicting near optimality. This proves force separation.

## 2. A deterministic finite-difference test

Take $0<e\le a^2/(128C)$. Fix one labelled observation and vary it inside an interval between the others, preserving order. Write $V(t)$ for the optimal loss. For $s\le 1/(16n^2)$ and both $t\pm s$ inside this interval, any placement above with force $d$ at $t$ gives
$$V(t\pm s)\le L(H)\pm sd+Cs^2.$$
Move a knot at the observation with it. Project other knots onto their new count intervals. Any other moved knot was interior and has zero derivative, because a knot at the opposite endpoint stays feasible. No occupied width decreases by more than $2s$, so it stays at least half its old value. Taylor's remainder for $p^2/w$ is bounded by $8(4n)^2(4n^2)(2s)^2$ per bin, and the linear terms have no remainder. This proves the claimed constant. The same projections for changing all observations by at most $s$ give a one-sided loss increase at most $Ls$ for a placement of loss at most $1/3+2e$, by bounding the endpoint derivatives along the move by $64n^2+2$. In particular $V$ is locally $L$-Lipschitz and the same bound extends along each ordered interval.

Write $D_s V(t)=V(t+s)+V(t-s)-2V(t)$. Always $D_s V\le2Cs^2$ by using a single optimum. If $G\le e$ let $s=16e/a\le a/(8C)$. Provided all observations have room for both moves, use the lower force to the right and higher force to the left at the coordinate given by force separation. Then
$$D_s V\le4e-as+2Cs^2\le-8e.$$
So testing $n$ second differences suffices to certify $G>e$ when all exceed $-8e$. The implication is one-way.

## 3. Probability without counting compositions

Condition on the other $n-1$ observations. On a gap $(l,r)$ longer than $2s$, integrate $D_s V$ over $(l+s,r-s)$. Translation cancels all but two boundary strips, and Lipschitz continuity bounds the absolute integral by $2Ls^2$. Since $D_s V\le2Cs^2$, the integral of its negative part is at most $2C(r-l)s^2+2Ls^2$. Sum over the at most $n$ gaps. The excluded strips have total length at most $2ns$, including short gaps. The conditional probability of either an excluded point or $D_s V\le-as/4$ is at most
$$M\left(2ns+8(C+nL)s/a\right).$$
Independence allows the same density bound after conditioning. Take a union over the $n$ labels and use $8e=as/2$. This proves the claim, with slack for numerical certification. The same conditioning argument on paper also covers independent observations with different densities bounded by the same $M$.

## 4. Exact composition and expected cost

Assume access to rational approximations of all observations with coordinatewise error at most $2^{-b}$ in time polynomial in $n,b$. For example one can read the first $b$ binary digits of each sample. We only charge for the data read. At round $j=0,1,\ldots$ choose
$$s=2^{-j}a/(8C),\qquad e=as/16,\qquad \eta=e/(16L).$$
Read rational centres $y$ of error at most $\eta$. Sorting preserves the sup-norm bound. Reject this round if any spacing, including to the domain ends, is at most $s$ at the centres.

At $y$ and the $2n$ perturbations use the algorithm described on paper in [ramp-runs](ramp-runs.md) to obtain feasible losses $U$ with $0\le U-V\le\tau\le e/8$. For every coordinate require
$$U(y+s e_i)+U(y-s e_i)-2U(y)-2\tau>-8e,$$
where $e_i$ denotes a unit vector. If all tests pass then $G(y)>e$. Return the composition of the feasible centre witness. Its loss is within $e/8$ of optimal so its composition is forced. Any optimum at the true input can be projected back to the centre at loss at most $V(y)+2L\eta$, hence has this same composition. This certifies $m^-=m^+$ and both exact counts, without needing the exact coordinates. It also works for every distinct interior sample within the stated error box.

If the true spacings exceed $2s$, the spacing test succeeds and all centres and their perturbations are in corresponding ordered intervals. A failed numerical test implies $D_s V(y)\le-8e+4\tau$, hence $D_s V(x)\le-8e+4\tau+4L\eta<-as/4$. Section 3, with excluded strips of width $2s$, bounds the probability of rejection at round $j$ by
$$Mn\left(4n+8(C+nL)/a\right)s=O(Mn\,2^{-j}).$$
The bound uses the law of the true sample, so no independence or unbiasedness of the approximations is needed. The probability of needing round $j+1$ is at most this bound even though successive tests are dependent. For the actual rational solver, [Lean proves](../lean/LinearZero/RampCoverage.lean) that the expected input per observation is at most $58+\lceil\log_2(n^{26})\rceil+\lceil\log_2(2nM)\rceil+2$ bits. The [charge theorem](ramp-bits.md) transfers a per-query polynomial bound to the actual stopped sequence. The [implementation bound](ramp-implementation.md) combines Lean proofs for the metered schedule and serial arithmetic with a paper analysis of the remaining operations, giving expected polynomial time in $n,\log(2M)$. The procedure terminates almost surely. It may run forever on an exact tie. Worst-case polynomial bit time for exact decisions remains open.

## 5. Discrete inputs including exact ties

Here is a separate rational-input consequence. Suppose each labelled observation is independently drawn from the interior grid of denominator $R=2^b$, with maximum atom at most $M/R$. Require $s=1/R\le a/(8C)$ and use the same test with exact centres. Output the common count on success. Otherwise call the worst-case exact algorithm of [ramp-decisions](ramp-decisions.md), or flag duplicates if present. This procedure is always correct for distinct inputs.

Conditional on the others, sum the second differences at grid points strictly more than one step from each end of a gap. The sum telescopes to two first differences of absolute value at most $Ls$ each. Summed over gaps, the negative parts total at most $2Cs+2nLs$, since there are at most $R$ points and each positive part is bounded by $2Cs^2$. At most $3(n+1)$ grid positions are excluded, including coincidences. A union bound therefore bounds fallback probability by
$$\frac{Mn}{R}\left[3(n+1)+8(C+nL)/a\right].$$
When conditioning on distinct inputs, divide the bound by the probability of distinctness, at least $1-\binom n2M/R$ whenever this is positive. This includes the ramp distribution rounded to an interior grid with endpoint clipping and a constant atom bound. For bounded $M$ and $b$ at least a sufficiently large constant times $n$, the fallback cost $2^{O(n)}\operatorname{poly}(n,b)$ is absorbed in expectation. With only logarithmically many grid bits the fallback probability can be small without establishing a polynomial expected running time by this argument. The cost estimate concerns the theoretical height-bound algorithm. It gives no running-time guarantee for a particular algebraic solver.

## Reproduction

[Certificate](../sim/ramp_gap.py) and [tests](../sim/test_ramp_gap.py). From `oracle/sim`:

```sh
python ramp_gap.py 1/4 3/4
python ramp_gap.py 1/5 7/12
python -m unittest test_ramp_gap test_ramp_cert -v
```

The certificate uses standard-library rational arithmetic. Tests compare against Z3. The second invocation is deliberately inconclusive because the rational sample ties. For the Python function `adaptive(n, read, max_rounds)`, the callback must supply the stated precision. Bound the rounds for potentially exceptional inputs.
