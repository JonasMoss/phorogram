# Quantitative uniqueness and exact counts for random ramp samples

**Partly formalized draft.** Use the closed count convention and $f(x)=2x$ on $[0,1]$. See [ramp-runs](ramp-runs.md) for the candidate theorem and [ramp-decisions](ramp-decisions.md) for worst-case bit bounds. The proposed average-case result still needs a deterministic separation proof in Lean. Worst-case P remains open.

For a distinct interior sample let $V$ be minimum integrated squared error. For each ordered composition of $n$, minimize over its placements, allowing the leading empty interval. The minimizer exists and is unique by strict convexity in the occupied widths, with right endpoint 1. Let $G$ be the second smallest of these finitely many minima minus the smallest, counting ties, with $G=+\infty$ for $n=1$. Comparing compositions avoids the zero gap caused by moving a free knot infinitesimally.

**Claim.** For independent observations on $[0,1]$ with densities bounded by $M$, set
$$a=(10^4 n^9)^{-1},\qquad C=4096 n^5,\qquad L=256 n^3.$$
For $0<e\le a^2/(128C)$,
$$\Pr(G\le e)\le 16Mn\left(2n+\frac{8(C+nL)}{a}\right)\frac{e}{a}.$$
In particular for the ramp the right side is $O(n^{24}e)$. The exponent is deliberately loose. The proof takes a union over observations, with no factor for the number of compositions.

## Proof status

The main open step is [`Separation X e a`](../lean/LinearZero/RampGapDecision.lean). Starting from any two feasible placements within $e$ of the best loss with distinct positive count increments, find two placements within $2e$ of the best loss, stationary off the observations, with a slope difference at least $a$ at some observation. They may be recombinations. Formalizing the remaining argument requires passing to minimizing placements of the specified compositions, controlling the levels across runs and excluding the first unequal bin by a quantitative improvement. Section 1 gives the proposed proof.

* [The transport estimates](../lean/LinearZero/RampGapMove.lean) and [the quadratic bound](../lean/LinearZero/RampGapCurvature.lean) are proved for the project partitions. They extend the order-preserving movement of the observations to the knots. The reduced loss drops the constant $4/3$, which cancels from differences.
* [The fixed-sample results](../lean/LinearZero/RampGapTest.lean) prove stationarity for fixed counts, the sign rule, common marked knots, splicing and detection of separated slopes. [The start lemma](../lean/LinearZero/RampGapStart.lean) rules out an all-occupied composition minimum with only small slopes.
* [The probability theorem](../lean/LinearZero/RampGapLaw.lean) applies to the actual optimal value for iid observations with bounded density. [The product lemma](../lean/LinearZero/RampGapMeasure.lean) also permits nonidentical independent marginals under explicit regularity and domination assumptions. [The adaptive theorem](../lean/LinearZero/RampGapProbe.lean) proves the rejection bound $2nM2^{-j}$, almost sure eventual acceptance and an expected cost bound given polynomial per-round costs. These results hold independently of separation.
* [`gap_probability` and `exact_of_pass`](../lean/LinearZero/RampGapDecision.lean) assume separation. The latter gives the entire true optimal composition and both extreme counts from a passing round. The separate discrete case in Section 5 is on paper.

## 1. A quantitative alternative at a fixed sample

Consider two distinct compositions with minimizing placements $P,Q$ of loss at most $V+e$. As $V\le 1/3$ by the uniform bin, each has loss at most 1, hence $\int H^2\le (1+\sqrt{4/3})^2< 5$. In fact $\int H^2\le(\sqrt{1/3+e}+\sqrt{4/3})^2<4$ for this range of $e$. Thus each occupied height is at most $4n$ and width at least $1/(4n^2)$.

Give a bin spanning cumulative shares $S,R$ the number $\lambda=h^2-2(S+R)$. At an occupied interior cut the derivative of loss with respect to its position is $\lambda_R-\lambda_L$, using the adjacent bin numbers. At the occupied start it is $\lambda_1$. This follows by differentiating $p^2/w-2p(u+v)$ for endpoints $u,v$. At a free cut the derivative vanishes. At a lower bound it is nonnegative and at an upper bound nonpositive.

For each observation $x_i$, assign the derivative of the knot there, or zero if absent. Call this number its force. There is at most one such knot in a placement. A strictly positive force identifies cumulative count $i$ and a strictly negative one identifies $i-1$. The possible start at the domain boundary 0 is handled separately.

Include also the two recombinations formed at any common observed knot with the same count, by exchanging the suffixes there. Each is feasible with loss at most $V+2e$, since their sum is unchanged. They need not be optimal within their compositions. Their free knots still have derivative zero, and at the splice use the actual derivative whether or not it has the minimizing sign.

**Alternative.** Among these placements (including $P,Q$), at some observation two forces differ by at least $a$.

Suppose all such differences are smaller. Mark every observation where either original force has modulus at least $2a$. Each mark is a common knot with common count by the sign rule. Comparing an original to a recombination at that observation shows that their two original right bin numbers differ by less than $a$. Exchanging the prefixes gives the same bound on the left when occupied. This step is needed because two nearly equal jumps by themselves do not bound the levels.

Between marks each original number changes by at most $2na$ in total. Thus anywhere in a segment between consecutive marks, or in either outer segment, the two numbers differ by at most $5na$, using the adjacent mark on either side. A mark at count zero has no occupied segment before it.

If there are no marks, neither original can start at 0. Otherwise the occupied widths sum to one. The increments $y-x$ for $x=\sqrt S$, $y=\sqrt R$ also sum to one. At least one bin has width $w\ge y-x$. Since $p=R-S\ge1/n$, we have $y-x=p/(x+y)\ge1/(2n)$. For that bin,
$$h=p/w\le x+y,\qquad \lambda=h^2-2(S+R)\le -(y-x)^2\le -1/(4n^2).$$
But the first level is nonnegative by optimality under insertion of a leading empty interval. All jumps have magnitude below $2a$, so no level can fall below $-2na>-1/(4n^2)$. This contradiction is [proved in Lean](../lean/LinearZero/RampGapStart.lean). Thus the initial levels in the unmarked case have modulus below $2a$. In all cases, allow $8na$ for the difference of levels in corresponding segments.

Read both compositions backwards through their common suffix of identical contents. The right endpoints of the first unequal bins have distance at most $4n^4a$. Indeed each matching width $p/h$ differs by at most $p(n^3/2)8na$, since $h\ge1/n$ and the squared heights differ by at most $8na$. A mark cannot lie strictly inside either of the two unequal bins in cumulative count.

Let the larger share be $p$ with height $h$, width $w$ and right endpoint $T$. Write $q<p$ for the other share, $g^2=h^2+2(p-q)$ and $d_0=q/g$. The other bin has squared height within $8na$ of $g^2$. Its left endpoint is therefore $T-d$ with $|d-d_0|\le8n^4a$, and is compatible with the count for splitting off share $q$. Put
$$D=q-hd,\qquad J=2d(w-d)-D.$$
At $d_0$ both expressions are at least $q(p-q)/g^2\ge1/(25n^4)$ by the split argument in [ramp-runs](ramp-runs.md). Their absolute derivatives are at most $10n$ on $[-1/8,w+1/8]$. Both remain at least $1/(50n^4)$. This implies $0<d<w$. Splitting decreases loss by
$$\frac{wDJ}{d(w-d)}\ge4DJ\ge1/(625n^8)>e,$$
contradicting near optimality. This proves the alternative.

## 2. A deterministic finite-difference test

Fix one labelled observation and vary it inside an interval between the others, preserving order. Write $V(t)$ for the optimal loss. For $s\le 1/(16n^2)$ and both $t\pm s$ inside this interval, any placement above with force $d$ at $t$ gives
$$V(t\pm s)\le L(H)\pm sd+Cs^2.$$
Move a knot at the observation with it. Project other knots onto their new count intervals. Any other moved knot was interior and has zero derivative, because a knot at the opposite endpoint stays feasible. No occupied width decreases by more than $2s$, so it stays at least half its old value. Taylor's remainder for $p^2/w$ is bounded by $8(4n)^2(4n^2)(2s)^2$ per bin, and the linear terms have no remainder. This proves the claimed constant. The same projections for changing all observations by at most $s$ give a one-sided loss increase at most $Ls$ for a placement of loss at most $1/3+2e$, by bounding the endpoint derivatives along the move by $64n^2+2$. In particular $V$ is locally $L$-Lipschitz and the same bound extends along each ordered interval.

Write $D_s V(t)=V(t+s)+V(t-s)-2V(t)$. Always $D_s V\le2Cs^2$ by using a single optimum. If $G\le e$ let $s=16e/a\le a/(8C)$. Provided all observations have room for both moves, use the lower force to the right and higher force to the left at the coordinate from the alternative. Then
$$D_s V\le4e-as+2Cs^2\le-8e.$$
So testing $n$ second differences suffices to certify $G>e$ when all exceed $-8e$. The implication is one-way.

## 3. Probability without counting compositions

Condition on the other $n-1$ observations. On a gap $(l,r)$ longer than $2s$, integrate $D_s V$ over $(l+s,r-s)$. Translation cancels all but two boundary strips, and Lipschitz continuity bounds the absolute integral by $2Ls^2$. Since $D_s V\le2Cs^2$, the integral of its negative part is at most $2C(r-l)s^2+2Ls^2$. Sum over the at most $n$ gaps. The excluded strips have total length at most $2ns$, including short gaps. The conditional probability of either an excluded point or $D_s V\le-as/4$ is at most
$$M\left(2ns+8(C+nL)s/a\right).$$
Independence allows the same density bound after conditioning. Take a union over the $n$ labels and use $8e=as/2$. This proves the claim, with slack for numerical certification.

## 4. Exact composition in expected polynomial time

Assume access to rational approximations of all observations with coordinatewise error at most $2^{-b}$ in time polynomial in $n,b$. For example one can read the first $b$ binary digits of each sample. We only charge for the data read. At round $j=0,1,\ldots$ choose
$$s=2^{-j}a/(8C),\qquad e=as/16,\qquad \eta=e/(16L).$$
Read rational centres $y$ of error at most $\eta$. Sorting preserves the sup-norm bound. Reject this round if any spacing, including to the domain ends, is at most $s$ at the centres.

At $y$ and the $2n$ perturbations use the polynomial bit algorithm of [ramp-runs](ramp-runs.md) to obtain feasible losses $U$ with $0\le U-V\le\tau\le e/8$. For every coordinate require
$$U(y+s e_i)+U(y-s e_i)-2U(y)-2\tau>-8e,$$
where $e_i$ denotes a unit vector. If all tests pass then $G(y)>e$. Return the composition of the feasible centre witness. Its loss is within $e/8$ of optimal so its composition is forced. Any optimum at the true input can be projected back to the centre at loss at most $V(y)+2L\eta$, hence has this same composition. This certifies $m^-=m^+$ and both exact counts, without needing the exact coordinates. It also works for every distinct interior sample within the stated error box.

If the true spacings exceed $2s$, the spacing test succeeds and all centres and their perturbations are in corresponding ordered intervals. A failed numerical test implies $D_s V(y)\le-8e+4\tau$, hence $D_s V(x)\le-8e+4\tau+4L\eta<-as/4$. Section 3, with excluded strips of width $2s$, bounds the probability of rejection at round $j$ by
$$Mn\left(4n+8(C+nL)/a\right)s=O(Mn\,2^{-j}).$$
The bound uses the law of the true sample, so no independence or unbiasedness of the approximations is needed. The probability of needing round $j+1$ is at most this bound even though successive tests are dependent. Each round costs polynomial time in $n,j$ and uses $O(\log(2n)+j)$ bits per observation. Summing the tail gives expected polynomial time in $n,\log(2M)$ and expected $O(\log(2nM))$ bits of precision. The procedure terminates almost surely. It may run forever on an exact tie. This is an average-case statement about reading random real inputs, not a worst-case Turing decision algorithm.

## 5. Discrete inputs including exact ties

Here is a separate rational-input consequence. Suppose each labelled observation is independently drawn from the interior grid of denominator $R=2^b$, with maximum atom at most $M/R$. Require $s=1/R\le a/(8C)$ and use the same test with exact centres. Output the common count on success. Otherwise call the worst-case exact algorithm of [ramp-decisions](ramp-decisions.md), or flag duplicates if present. This procedure is always correct for distinct inputs.

Conditional on the others, sum the second differences at grid points strictly more than one step from each end of a gap. The sum telescopes to two first differences of absolute value at most $Ls$ each. Summed over gaps, the negative parts total at most $2Cs+2nLs$, since there are at most $R$ points and each positive part is bounded by $2Cs^2$. At most $3(n+1)$ grid positions are excluded, including coincidences. A union bound therefore bounds fallback probability by
$$\frac{Mn}{R}\left[3(n+1)+8(C+nL)/a\right].$$
When conditioning on distinct inputs, divide the bound by the probability of distinctness, at least $1-\binom n2M/R$ whenever this is positive. This includes the ramp distribution rounded to an interior grid with endpoint clipping and a constant atom bound. For bounded $M$ and $b$ at least a sufficiently large constant times $n$, the fallback cost $2^{O(n)}\operatorname{poly}(n,b)$ is absorbed in expectation. With only logarithmically many grid bits the fallback probability can be small without establishing a polynomial expected running time by this argument. The theoretical fallback is the height-bound algorithm, not a running-time guarantee for a particular algebraic solver.

## Reproduction

[Certificate](../sim/ramp_gap.py) and [tests](../sim/test_ramp_gap.py). From `oracle/sim`:

```sh
python ramp_gap.py 1/4 3/4
python ramp_gap.py 1/5 7/12
python -m unittest test_ramp_gap test_ramp_cert -v
```

The certificate uses standard-library rational arithmetic. Tests compare against Z3. The second invocation is deliberately inconclusive because the rational sample ties. For the Python function `adaptive(n, read, max_rounds)`, the callback must supply the stated precision. Bound the rounds for potentially exceptional inputs.
