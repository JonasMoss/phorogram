# Recovering the free runs of the ramp oracle

See [the Lean table proof and the conic reduction](ramp-cones.md) for the newer scan with a finer mesh.

See [exact decision bounds](ramp-decisions.md) for the parameterized bit bound, rational tie and reduction to PosSLP.

Draft proof. See [exact and certified solvers](../sim/ramp_cert.py) and [tests](../sim/test_ramp_cert.py). The [original Python check](../sim/ramp_runs.py) uses doubles. The argument below uses exact inequalities. See also [the two-bin lemma](unique-ends.md) and [almost sure uniqueness](unique.md). We use no genericity assumption.

**Claim.** For $f(x)=2x$ and $0<x_1<\cdots<x_n<1$, a list of $O(n^4)$ stationary run candidates contains the runs of **every** optimum, including the placements needed for both extreme counts. The list of compositions and boundary conditions takes polynomial bit time for rational samples. Exact recovery from this list takes polynomially many arithmetic operations, comparisons and calls to a specified scalar root primitive. This leaves open polynomial bit time for succinct exact answers. Dense minimal polynomials can require superpolynomial output size even for short rational inputs.

## Geometry

Use the closed count convention. Put $x_0=0,x_{n+1}=1$. A cut with cumulative count $i$ lies in $I_i=[x_i,x_{i+1}]$. A bin of share $p$ and width $w=b-a$ costs
$$p^2/w-2p(a+b)$$
up to the common total constant $4/3$. Empty bins cost zero. Extending an occupied bin to the right strictly lowers its cost, so only a leading empty interval is needed. Minima exist by compactness for each composition, with cost diverging at zero occupied width.

Every optimal height is at most 5. Indeed, merging adjacent bins of widths $u,v$ and heights $h,k$ changes the cost by
$$\frac{uv}{u+v}(k-h)\big(2(u+v)-(k-h)\big).$$
Thus $0\le k-h\le 2(u+v)$, including a leading empty interval. The first height is at most the mean 1, and the sum of the upper bounds is at most 4.

Break a solution at each knot on a sample point, and at the domain ends. A run ends at $B$ with count $j$, either $(1,n)$ or an endpoint of $I_j$ with $1\le j<n$. In the latter case we write the state as (position, count). A run begins at an endpoint of $I_i$, $0\le i<j$, or at a free start in $I_0$ following an empty interval. Only occupied bins are included in runs.

If adjacent occupied bins of shares $p,q$ meet at a free knot, differentiating gives $h_R^2-h_L^2=2(p+q)$. Write $E=h_{\rm last}^2+2p_{\rm last}\le27$. Reading backwards, after a suffix of total share $s$, the next bin of share $p$ has
$$h^2=E-4s-2p,\qquad w=p/h.$$
Thus one scalar fixes all widths for a given composition. A free initial endpoint has $h_{\rm first}^2=2p_{\rm first}$, hence $E=4j/n$ for that run.

## A mesh in E recovers the discrete choices

For each right state scan $U=\delta,2\delta,\ldots,27$ with $\delta=1/(16n^2)$. At each $U$ start with $s=0$ and suffix width $W_U=0$. With the current suffix, try next shares $q=1/n,2/n,\ldots,j/n-s$ in increasing order. Compute
$$G^2=U-4s-2q,\qquad Y=B-W_U-q/G.$$
Stop the scan at this $U$ if $G^2<1/n^2$. Accept the **first** share satisfying
$$[Y-\delta/G^2,Y]\cap I_{j-n(s+q)}\ne\varnothing.$$
Record the extended suffix as a candidate run, then add $q/G$ to $W_U$, add $q$ to $s$ and continue. If no share works, stop. Record every accepted prefix of this backwards scan, since the left boundary of the run is unknown.

**Proof of completeness.** Take any optimal run and round its $E$ upwards to $U$. Inductively suppose its suffix has been recovered. Let $T$ be the true right end of the next bin, of share $p$, height $h$ and width $w$. For any $0<q\le p$ on the mass grid let
$$g^2=E-4s-2q=h^2+2(p-q),\qquad d_0=q/g.$$
All squared heights in the suffix are at least $g^2$. Also $d_0\le w$ and $g\ge h\ge1/n$. Increasing $E$ to $U$ shortens the suffix plus this trial bin by at most
$$\frac{\delta}{2g^2}(W_E+d_0)\le\frac{\delta}{2g^2}\le\frac{\delta}{G^2},$$
by differentiation and $G^2\le(17/16)g^2$. So $T-d_0$ belongs to the test interval. In particular $q=p$ passes.

Suppose some $q<p$ passes. There is then an allowed cut at $T-d$ with $|d-d_0|\le\delta/g^2$. For a split leaving share $q$ on the right, put
$$D(d)=q-hd,\qquad J(d)=2d(w-d)-D(d).$$
If both are positive then $0<d<w$, and the split strictly improves the cost by the merge identity, since the height increase is $wD(d)/(d(w-d))$.

At the ideal trial position,
$$D(d_0)=d_0\frac{2(p-q)}{g+h}\ge\frac{q(p-q)}{g^2},$$
and since $w-d_0\ge(p-q)/h$ and $g-h\le(p-q)/h$,
$$J(d_0)=d_0(2(w-d_0)-(g-h))\ge\frac{q(p-q)}{g^2}.$$
Both lower bounds are at least $1/(n^2g^2)$. The perturbation is at most $1/16$ in distance. On $[-1/16,w+1/16]$ both functions have absolute derivative at most 8, using $w\le1,h\le5$. Thus each loses at most $8\delta/g^2$, strictly below the margin. This would improve an optimum. Hence no smaller share passes, completing the induction. This quantitative split argument is the reason the mesh works even at a tie.

For rational data the scan need not compare exact sums of radicals. Round each width at $U$ down to a dyadic with error at most $\delta/(128n)$ and use the resulting $\widehat Y$ with test interval $[\widehat Y-\delta/G^2-\delta/128,\widehat Y]$. The ideal point is still included. The distance error is now at most $(1+27/128)\delta/g^2$, since $g^2\le27$. The derivative bound 8 still holds on the enlarged range $[-1/8,w+1/8]$ and the margin remains positive. These roundings use polynomial bit time by rational squaring and bisection. Only the discrete search uses rounding.

## Recovering the actual knots

For every recorded run try both endpoints $A$ of its left count interval, requiring $A<B$. For each bin $r$ let $c_r=4s_r+2p_r$ with $s_r$ the share strictly to its right in the run. Solve
$$\sum_r p_r/\sqrt{E-c_r}=B-A,\qquad E>\max_r c_r.$$
The left side decreases continuously from infinity to zero. This unique-root operation on a list of at most $n$ terms is the additional primitive used here. For a free start use $E=4j/n$ instead. Reconstruct every cut backwards from $B$ and reject any violating its closed count interval, including the free start. Keep exact costs and placements. Extra feasible candidates cannot beat the true optimum.

Use a directed acyclic graph on the boundary states, ordered by count. Give both count-zero states initial cost zero, and allow a free-start run directly from the source. Each run adds its cost and its length in occupied bins. At a state retain the least cost and, among ties, the least and greatest counts with their respective predecessor pointers. Concatenation at equal position and count is feasible. The argument above includes every optimal path, so the two witnesses at $(1,n)$ give $P^-,P^+$ and adding $4/3$ gives the loss. No assumption that every optimal *subproblem* has height at most 5 is needed.

There are $O(n)$ right states and $O(n^2)$ mesh cells. At one cell each tested cumulative count is passed at most once, hence $O(n)$ trials and records. Sharing suffixes gives $O(n^4)$ records. Reconstructing and checking each in $O(n)$ operations gives $O(n^5)$ total operations and $O(n^4)$ scalar root calls, charging exact comparisons and square roots unit cost. This model is stronger than a field-operation real RAM. Algebraic inputs give an effective exact algorithm by real algebraic arithmetic, with no polynomial bit bound for that implementation.

## Why explicit minimal polynomials are expensive

For rational examples choose $n$ singleton bins with heights $h_i=\sqrt{(4i-2)/n}$, ending at 1, with a leading empty interval. The widths $1/\sqrt{n(4i-2)}$ sum to less than 1 by strict midpoint underestimation of $1/(2\sqrt x)$ on the equal mass grid. Choose a rational observation strictly inside each bin, possible with $O(\log n)$ bits each since widths exceed $1/(2n)$.

These placements are uniquely optimal. In any composition ending at 1, write $S,R$ for the cumulative shares at the ends of a bin. Telescoping rewrites total cost without $4/3$ as
$$-4+\sum\big(p^2/w+2(S+R)w\big)\ge -4+2\sum p\sqrt{2(S+R)}.$$
The right side strictly decreases on refining any nonsingleton by strict concavity of $\sqrt{4x}$ at mass midpoints. Our widths attain equality for all singletons.

The initial cut is $1-\sum_{i=1}^n 1/\sqrt{2n(2i-1)}$. For every prime $n<\ell<2n$, precisely one radicand contains $\ell$, to odd exponent. In the multiquadratic field generated by the square roots of the relevant primes, independently flipping these prime square roots yields distinct conjugates (the corresponding square classes are distinct and their radicals linearly independent over the rationals). Thus this knot has degree at least $2^{\pi(2n)-\pi(n)}=2^{\Omega(n/\log n)}$ for $n\ge2$ asymptotically. Dense minimal-polynomial output alone rules out polynomial bit time in that format. A sum of radicals or an implicit monotone root can be far shorter.

## An exact tie for testing

Take $x_1=1/4$, $x_2=t=(25-\sqrt{13})/36$. The best one-bin start is $1/4$ by the upper constraint, giving cost $-7/6$. For two bins the start $t-1/2$ is stationary and the cut $t$ is at its upper constraint with derivative $1/(4(1-t)^2)-3<0$. Convexity (each reciprocal width term is convex and the remaining terms are linear) proves optimality within that composition. Its cost is $-3t+1/(4(1-t))=-7/6$. Thus $L_*=1/6$, $m^-=1$, $m^+=2$. This exceptional sample is compatible with almost sure uniqueness.

Run `python sim/ramp_runs.py --check` from `oracle/` with SciPy installed. The numerical comparison enumerates all compositions of each possible suffix at each right state as a baseline, sharing the reconstruction and dynamic program. The tie check also verifies both witnesses against the formulas above.

## Polynomial bit time for certified loss and placements

**Theorem.** For rational observations and integer $b\ge0$, a feasible rational histogram with loss $U$ satisfying $U-2^{-b}\le L_*\le U$ can be computed in time polynomial in input length and $b$. The certificate can also force an exact composition. In particular if every other composition has minimum loss greater than $L_*+2^{1-b}$, the certificate recovers the unique optimal composition and hence the exact count. There is no assumed separation between distinct knots and sample points.

**Lean results.** [Rational witnesses](../lean/LinearZero/RampApproxGrid.lean) exist for every optimum. They preserve the occupied counts and have loss error strictly below $2^{-b}$. Every cut is an observation or a dyadic with denominator $2^{11+\lfloor\log_2 n\rfloor+b}$. This is a size bound on a witness. Exhaustive search of this grid would be exponential in $b$.

[The bisection theorem](../lean/LinearZero/RampBisect.lean) and [its rational implementation](../lean/LinearZero/RampBisectQ.lean) use at most $b+17+5\lceil\log_2 n\rceil$ halvings plus a final midpoint evaluation. For the specified root in the bracket, the error of every partial sum of widths is at most $2n/M$. The theorem for a free start only needs rounding. [The loss bound](../lean/LinearZero/RampApproxLoss.lean) uses the product of the old and new heights to sharpen the bound below to $104n\eta$. The [executable generator](../lean/LinearZero/RampProposals.lean) projects cut estimates onto their count intervals and rounds down on a shared grid. The [path solver](../lean/LinearZero/RampGridSolver.lean) checks feasibility and minimizes the integer-evaluated loss among the surviving paths. [Expected bit costs](ramp-bits.md) covers the scan, both anchored starts, the free start, path comparisons and the adaptive stopping test. [The coverage proof](../lean/LinearZero/RampCoverage.lean) follows every trimmed optimum through rounding and filtering. A free start that would round to zero is moved to the first grid tick, with a separate proposal anchored at zero. The [implementation bound](ramp-implementation.md) covers the unscreened algorithm. Lean verifies the full arithmetic sequence through first success. Uniform complexity and machine costs also use a paper argument. Verification of the separate screening optimization remains open.

**Implementation of the scan.** In [ramp_cert.py](../sim/ramp_cert.py) use $D=16n^2$ and a power of two $S>512nD$. Round each trial width down in units $1/S$ by integer square root, the right endpoint up and the gap outwards. Enlarge the test interval on the left by $1/(64D)$. This covers the accumulated displacement $(n+1)/S$. For algebraic inputs in exact mode first enclose each datum within $1/(16384n^2)$ on either side. Even including this error, $B$ and the rounded widths shift the test point to the right by at most $\delta/64$. Gap inflation adds at most $\delta/64$ per side. Hence a passing smaller share has an actual allowed point within $\delta/g^2+\delta/32$ of the ideal position. Here $g^2\le25+2(p-q)\le27$, so the derivative bound 8 on $[-1/8,w+1/8]$ still suffices, since $8(1+27/32)<16$.

**Skipping grid cells.** The Python implementation records three outcomes for each trial, too far left, accepted, or too far right. It also records where the scan stops. When the traces at the two endpoints of a block agree, [the integer trace theorem](../lean/LinearZero/RampBatch.lean) proves the whole block has the same trace. For a fixed sequence of accepted trials the cumulative rounded width decreases weakly as the cell increases. The trial position therefore increases weakly and the upper threshold decreases weakly. Induction preserves the same decisions and the ordering of the cumulative widths. Bisecting ambiguous blocks visits at most a constant times the original number of cells even if no block can be skipped. [Regression tests](../sim/test_ramp_batch.py) compare the ordered candidate lists with the literal integer loop.

**Rational reconstruction.** Put $M=4096n^2 2^b$. On an anchored edge write $z=E-\max c_r$ and search $[1/n^2,25]$. This contains the true squared leftmost height on every globally optimal edge. At a midpoint round each width down in units $1/M$. Bisect by comparing the target length with the interval from the rounded sum to that sum plus $n/M$. If the interval contains the target, stop. Otherwise stop once the bracket length is at most $1/(Mn^3)$. For a free start use the known $E$ directly.

On a true edge each suffix sum then differs from its correct width by at most $2n/M$. Indeed all widths move in the same direction, so in the first stopping case the total discrepancy before rounding bounds every partial discrepancy. In the other case the absolute derivative of the sum is at most $n^3/2$ since the shares sum to at most one. Add at most $n/M$ for rounding. These estimates only have to hold on the edges of an optimum.

Compute raw knots from suffix sums, project each onto its own closed count interval, and impose both fixed endpoints exactly. Discard paths with nonpositive occupied widths. Projection cannot increase the error on a true edge. Let $\eta=4n/M$. Every optimal knot moves at most $\eta$, and every optimal width starts at least $1/(5n)$, so along the interpolation to the rounded knots all heights are at most 10. Each endpoint derivative of the bin cost is bounded in absolute value by 102. Thus the total loss change is at most $204n\eta<2^{-b}$. The rational graph can only return feasible histograms and contains this rounded path. Bisection needs $O(b+\log n)$ steps. Dyadic root brackets, integer square roots, sample rationals, projections and sums of at most $n$ rational costs all have polynomial bit length.

**Exact screening.** Retain an edge if the cheapest rounded source-to-sink path through it costs at most $U+2^{-b}$ in full loss. Forward and backward shortest paths suffice. Every true optimal edge survives. The minimum and maximum counts of paths in the retained graph enclose all optimal counts. If its lexicographically first and last compositions agree, the common composition is certified, and taking the hull of the retained left endpoints at each count enlarged by $\eta$ encloses the true placements. A retained edge lies on some feasible path of loss at most $L_*+2^{1-b}$. Under the stated gap promise every such path has the unique optimal composition. Since the cumulative count fixes the position within that composition, recombination cannot introduce any new composition. This proves the claim. With a certified composition the exact placements also have a compact implicit description by the box-constrained first-order optimality conditions. Strict convexity follows from strict convexity in the widths and the fixed right endpoint.

## Exact decision complexity and remaining limit

For rational inputs, questions such as $m^-\le k$, $m^+\ge k$ and $L_*\le t$ belong to both $\exists\mathbb R$ and $\mathrm{co}\text{-}\exists\mathbb R$. Indeed construct the polynomial list first, then introduce variables for each positive run width and its scalar root. Impose $w_r^2(E-c_r)=p_r^2$ with $w_r>0$ and the sum equation, or fix the free-start scalar. Omit fixed nonpositive lengths before forming the systems. Each system has a unique solution, even if the count tests later fail. Encode those tests, costs and the acyclic dynamic program with polynomially many auxiliary variables and Boolean combinations of polynomial sign conditions. Use a reachability flag for unreachable states and deterministic tie rules for witnesses. Gate variables avoid expanding the graph into a tree. Every reachable output is forced, so one may append either the desired predicate or its negation to the same existential system. This gives a polynomial-size exact algebraic specification and a PSPACE upper bound. It does not prove a polynomial bit bound for evaluating those predicates.

## Reproduction

From `oracle/` run the following commands.

```sh
python sim/ramp_cert.py --bits 40 1/4 3/4
python sim/ramp_cert.py 1/4 3/4
python sim/test_ramp_cert.py -v
```

The first uses only the Python standard library. The last two use `z3-solver` (tested with 5.5.0). Exact mode screens rational samples at 32 bits and resolves surviving runs by real algebraic arithmetic and positive polynomial systems. It never treats a small difference as a tie. Z3 can be slow for long runs. An unexpected solver status raises an error. The CLI takes rationals, and the Python exact API also accepts Z3 algebraic Numerals. Tests include the algebraic tie, nearby rationals, the four-point sample, precision certificates and small exhaustive checks.
