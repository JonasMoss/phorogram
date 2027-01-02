# Exact count decisions for the ramp by second-order cones

For distinct rational observations in $(0,1)$ and density $f(t)=2t$, each of the following questions and its complement reduces in polynomial bit time to **one exact feasibility problem with rational linear and rotated second-order cone constraints**.

* Is $m^-\le k$?
* Is $m^+\ge k$?
* Do all optima have the same occupied count?

Here $m^-$ and $m^+$ count occupied bins. An observation on a cut may be assigned to either side. The reduction also handles the threshold on the optimal loss. All variables are real. There are no integer choices in the feasibility problem.

**What remains open.** Worst-case membership in P remains open. A feasible system can lie on the boundary of a cone. A solver that permits an arbitrarily small violation cannot decide exact feasibility in general. Even the comparison $\sum_i\sqrt{a_i}\ge b$ for positive rational $a_i$ can be encoded by $t_i\ge0$, $t_i^2\le a_i$ and $\sum_i t_i\ge b$. That observation does not give a hardness reduction to the ramp problem.

[The Lean reduction](../lean/LinearZero/RampReduction.lean) constructs the graph and proves all six count equivalences for every nonempty distinct interior sample. [Executable rational code](../lean/LinearZero/RampBoxEdges.lean) generates the graph data used in those equivalences. The bit-size analysis is on paper. The separate [Python generator](../sim/ramp_cones.py) writes an SMT instance.

## 1. Why a finite table works

Let $x_0=0<x_1<\dots<x_n<x_{n+1}=1$. A knot with cumulative count $i$ lies in $[x_i,x_{i+1}]$. The reduced loss $V$ used here drops $\int_0^1 f^2=4/3$. The contribution of an occupied bin with share $p$ and endpoints $a,b$ is
$$p^2/(b-a)-2p(a+b).$$
Only a leading empty interval is needed. Break an optimum at observed knots. Within each occupied run the heights satisfy $h_{i+1}^2-h_i^2=2(p_i+p_{i+1})$. At the current right endpoint write $E=h^2+2p$. A trial bin of share $q$ has predicted width $q/\sqrt{E-2q}$. Moving past a true bin to the left subtracts $4p$ from $E$.

The Lean version of the [backwards scan](ramp-runs.md) allows rounding at every step. It uses **different constants** from the earlier prototype. Put $\delta=1/(16n^2)$. Start at each possible right endpoint with each $U=k/(32n^2)$, $0\le k\le864n^2$. Maintain a right position $R$ and cumulative count $j$. At each step try left counts $i=j-1,\dots,0$, so $q=(j-i)/n$ increases. Put
$$A=U-2q,\qquad Y=R-\operatorname{roundDown}_{1/(8192n^3)}(q/\sqrt A).$$
For $A\le0$ take the computed width to be zero, as in Lean. Accept the first $i$ with some $t\in[x_i,x_{i+1}]$ satisfying $t\le Y$ and $A(Y-t)\le\delta$. Use zero as a default if none passes. Record the prefix and continue from $(Y,i,U-4q)$. Stop upon reaching zero. The Lean table also contains unused empty and zero-padded lists. Neither can describe a strictly increasing nonempty run.

Why the first passing count? For the true run take $U$ rounded up by at most $\delta/2$. At a true right endpoint $b$ the invariant is
$$0\le R-b,\qquad U(R-b)\le\delta(1-b).$$
For every trial with $q\le p$, the predicted true start is inside the test interval. The error from rounding a width is charged against that width, so the invariant propagates. If a smaller share passed, the compatible point in this interval would give a strictly improving split. [RampSplit](../lean/LinearZero/RampSplit.lean) proves the height bound and strict exclusion. [RampScan](../lean/LinearZero/RampScan.lean) proves the invariant, reconstruction and coverage. This reasoning needs no loss separation.

The resulting table has at most
$$(2n+1)(864n^2+1)(n+1)$$
records. Each consists of the right knot and a list of cumulative counts read backwards. [RampCover](../lean/LinearZero/RampCover.lean) shows that the feasible partitions built from this table have **exactly the original minimizers**. In particular we may optimize over all admissible placements within a record, without requiring stationarity or testing a sum of radicals.

## 2. From records to a graph

The compact construction below satisfies the local obligations in [Graph.Layout](../lean/LinearZero/RampAssembly.lean). Use a source marked $(0,0)$ and nodes marked $(x_b,j)$ for $1\le j\le n$ and $b\in\{j,j+1\}$. The sink is $(1,n)$. The rank is $j$. Map every count-zero knot to the source. For positive counts map a marked knot to its node and other knots arbitrarily to the source. The latter choice is never used at a positive boundary of an admissible record.

Discard records without strictly increasing cumulative counts in forward order. For a record ending at $(x_b,j)$ with left count $i>0$, try the two left nodes $(x_i,i)$ and $(x_{i+1},i)$. If $i=0$ the edge starts at the source and the first occupied left endpoint can move over $[0,x_1]$. Every interior cumulative count $c$ gets an independent interval $[x_c,x_{c+1}]$. Delete edges with coincident fixed endpoints. Add one direct single-bin edge from the source to each other node to guarantee reachability. Such edges are feasible, so they cannot improve on the true global optimum.

* **Ready.** Each remaining edge has strictly positive shares. Choosing interval midpoints for movable knots gives strictly positive widths, since successive count intervals are ordered and meet at most at an endpoint. Added direct edges make every vertex reachable.
* **Pack.** In a valid record, the right endpoint is a table endpoint, hence a node. If the left count is positive, its left knot is also an observed knot whenever the record is used *after another record*. Choose the matching left node. For count zero take the free first endpoint. Normalize each movable coordinate to $[0,1]$. The differences of consecutive cumulative counts divided by $n$ are the shares, so the model has exactly the required cost and count.
* **Unpack.** Reverse the coordinate map. Positive widths and the count intervals give a legal segment. If it begins at the source and the occupied start is positive, prepend $(0,0)$. The added empty bin contributes zero to both loss and count. Concatenation works because the shared endpoint has both the same position and the same count.

The local packing condition uses the fact that a positive left boundary is another table endpoint. This is necessary because a single record in isolation need not constrain its left knot. The formal interface specifies this condition explicitly. The graph models in Lean have uniform index types. Pad shorter edges with unused coordinates and dummy terms $1^2/1-1=0$, leaving the edge count unchanged.

For the bit bound, put $S=8192n^3$, $v=32n^2 A$. For $v>0$ the rounded width in tick units is $\lfloor\sqrt{32(j-i)^2 S^2/v}\rfloor$, computable by integer division and integer square root. Compare $Y$ with the interval endpoints by rational arithmetic. Each visited count decreases and each failed trial index is passed at most once per scan. There are $O(n^4)$ records and at most $n$ bins per record. The total number of terms and constraints is $O(n^5)$ in a sparse representation. The coefficients use polynomially many bits, since all input coordinates are rational and $R$ is an input coordinate minus a multiple of $1/S$.

### The verified construction

[The Lean graph](../lean/LinearZero/RampNetwork.lean) uses a slightly larger set of keys for a simpler proof. For each record, keep its right mark and forward interior counts, and try every vertex at a smaller count as the left mark. This can include starts at counts different from the original record. Every additional feasible run decodes to a legal placement, and the original starts remain available. With at most $2n+2$ vertices, Lean bounds the number of keys, including direct edges, by
$$(2n+2)(2n+1)(864n^2+1)(n+1)+(2n+2).$$
This is $O(n^5)$ edges for the verified variant. With two index sets of size $n+1$, even the dense coefficient arrays take only $O(n^7)$ entries in total. The tighter bounds above apply to the compact construction.

[The rational decoder](../lean/LinearZero/RampBoxQ.lean) computes the table using integer square roots. [The interval calculation](../lean/LinearZero/RampBoxRat.lean) reduces the endpoints to extrema over at most $n+4$ candidates. [The midpoint test](../lean/LinearZero/RampBoxMid.lean) decides whether a key admits a legal placement. [The coordinate maps](../lean/LinearZero/RampBox.lean) preserve loss exactly, in both directions. Finally [the executable generator](../lean/LinearZero/RampBoxEdges.lean) gives a bijection of edge keys preserving both marks, the occupied count and every coefficient of the real model.

## 3. Two ways to bound the same value

A rotated cone constraint here means $u,v\ge0$ and $uv\ge w^2$, with affine expressions as arguments. Let $c_e$ denote the minimum reduced cost of a run and $k_e$ its bin count. We never need to compute $c_e$ in the reduction.

**Upper bound.** Send one unit of nonnegative flow from source to sink. On an edge with flow $f$, replace each position $a$ in its interval $[l,u]$ by a variable $A$ satisfying $fl\le A\le fu$. Share adjacent endpoints. For a bin of share $p$ with scaled endpoints $A,B$, introduce $t$ with
$$t\ge0,\qquad B-A\ge0,\qquad t(B-A)\ge(fp)^2.$$
Its payment is $t-2p(A+B)$. For $f>0$, division by $f$ recovers an ordinary placement. At $f=0$, all coordinates vanish and the least possible payment is zero. The least payment on the edge is exactly $fc_e$. Write $U(z,F)$ for unit flow $F$ with total payment at most $z$, and $K(F)=\sum_e k_e F_e$.

**Lower bound at price $s$.** Give each vertex a potential $d_v$, with sink minus source at least $z$. For each edge $u\to v$ prove that $d_v-d_u-sk_e$ is a lower bound on its unpriced cost. Use independent $h,r$ per bin, $r\ge h^2$. Then
$$p^2/(b-a)-2p(a+b)\ \ge\ 2ph-r(b-a)-2p(a+b).$$
Sum the affine right sides first, then minimize over the position box. For a coefficient $c$ of a variable in $[l,u]$ introduce $m\le cl$ and $m\le cu$. Such an $m$ can attain the exact minimum. All constraints are linear or conic.

This bound is sharp. At a minimizing placement set $h=p/(b-a)$ and $r=h^2$. The affine function is tangent to the cost, and every directional derivative from the minimizer into the box is nonnegative. The minimum exists since each positive-share reciprocal diverges at zero width. [RampCone](../lean/LinearZero/RampCone.lean) proves these assertions with coordinates normalized to the unit box.

Write $D(s,z)$ for existence of these potentials and local lower bounds. Shortest distances at price $s$ give valid potentials whenever every priced path costs at least $z$. Conversely summing inequalities against a unit flow yields
$$D(s,z)\ \text{and}\ U(y,F)\quad\Longrightarrow\quad z\le y+sK(F).$$
[RampFlow](../lean/LinearZero/RampFlow.lean) proves the graph statements, including that one conservation equation per vertex suffices. In particular $D(0,z)$ and $U(z,F)$ together force $z=V$.

## 4. Why exact ties work

For any density in the interval model, the losses attainable with any prescribed condition on the occupied count form a closed set after extending upwards. This follows from [closed_reachWith](../lean/FreeCuts/Exists.lean). Apply it to the counts that no optimum attains. There is a positive loss gap to these counts, even though there need be no gap to other placements of an optimal count. Counts are bounded by $n$. Therefore for all sufficiently small $p>0$,
$$D(p,V+p m^-),\qquad D(-p,V-p m^+)$$
hold simultaneously. See [SmallPrice](../lean/FreeCuts/SmallPrice.lean) and [RampPrice](../lean/LinearZero/RampPrice.lean). We **quantify over** $p$ instead of picking a precision. The condition $p>0$ uses $p,q\ge0,\ pq\ge1$.

In particular every optimal flow, even a mixture of routes, has $m^-\le K(F)\le m^+$. Both extremes are attained by individual routes. Write $B(z,F)$ for $U(z,F)$ and $D(0,z)$. All symbols other than the input threshold $k$ and the given instance data are existentially quantified in this table. Each query uses its own variables.

| Query | Feasibility conditions |
|---|---|
| $m^-\le k$ | $B(z,F)$ and $K(F)\le k$ |
| $m^-> k$ | $U(z,F)$, $p>0$, $D(p,z+p(k+1))$ |
| $m^+\ge k$ | $B(z,F)$ and $K(F)\ge k$ |
| $m^+< k$ | $U(z,F)$, $p>0$, $D(-p,z-p(k-1))$ |
| $m^-=m^+$ | $U(z,F)$, $p>0$, $D(p,z+d)$ and $D(-p,z-d)$ |
| $m^-<m^+$ | $B(z,F)$, $U(z,H)$ and $K(F)+1\le K(H)$ |

For equality, comparison with the two optimal routes forces $p m^+\le d\le p m^-$. Conversely choose $d=p m^-$ when the counts agree. Only a real variable $d$ is needed. No multiplication of unknowns is required outside rotated cones. Likewise $L_*\le t$ needs only $U(t-4/3,F)$ and $L_*>t$ needs $D(0,z)$ with $z>t-4/3$.

[RampCertificates](../lean/LinearZero/RampCertificates.lean) proves the count tests for a representing graph. Its outer bound theorem uses both prices together for the interval $[l,h]$. For one-sided tests use the corresponding direction alone, since every count is between zero and $n$. [RampAssembly](../lean/LinearZero/RampAssembly.lean) derives representation from the local obligations in Section 2. The SMT generator uses actual rather than normalized coordinates, skips dummy terms, and emits just the required price direction for a one-sided test.

[RampFeasibility](../lean/LinearZero/RampFeasibility.lean) eliminates strict positivity using $p,t\ge0$ and $pt\ge1$, and proves the strict loss complement. It also gives an independent way to certify a computed histogram. For a feasible partition $Q$ of reduced loss $u$, the lower system $D(0,u-\epsilon)$ is feasible exactly when $Q$ has excess loss at most $\epsilon$.

## 5. Checks and limitations

From the repository root run

```sh
lake build LinearZero
lake env lean oracle/lean/LinearZeroCheck.lean
lake env lean oracle/lean/LinearZeroRun.lean
cd oracle/sim
python -m unittest test_ramp_batch test_ramp_cones test_ramp_gap test_ramp_cert -v
python ramp_cones.py two 1/5 7/12 > /tmp/ramp-tie.smt2
```

Python uses `z3-solver`. The generator emits rational SMT-LIB arithmetic, with cones represented by their quadratic inequalities. It does not solve the instance. [The tests](../sim/test_ramp_cones.py) supply explicit witnesses and compare small networks with exhaustive enumeration. With a 1.5 second limit per query, Z3 without supplied witnesses returned unknown on five of six queries in a trial on the rational tie. This illustrates the distinction between constructing the instance and deciding it.

[The rational tie](../lean/LinearZero/RampPotential.lean) has a separate Lean proof independent of any graph hypotheses. At cumulative counts $0,1,2$ use potentials $0,1-2t,-23/20$ respectively. Every allowed bin costs at least the potential increment. The partitions with occupied left endpoints $(1/5)$ and $(1/12,7/12)$ both attain this lower bound at observations $(1/5,7/12)$, so $L_*=11/60$, $m^-=1$ and $m^+=2$.

Lean verifies the mathematical cone constraints and the rational graph data. The proofs stop before SMT serialization, solving the constraints or accounting for the bit cost of the entire implementation. [The random gap argument](ramp-gap.md) has a separate proof status. The exact count questions on worst-case rational inputs remain open in the ordinary polynomial bit model.
