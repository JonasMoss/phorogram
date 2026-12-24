# The intrinsic histogram with a hard bin budget

The [Lean theorem](../lean/IntrinsicBudget/Sharp.lean) proves both limits
for every measurable choice of residual minimizer at each fixed positive
budget multiplier. The scale selector uses counts. Residual ties can be
resolved using the full sample. The [proof guide](../INTRINSIC-LEAN.md#pilot-free-budget-theorem)
covers the selector, endpoint rounding, mandatory cuts, projection geometry
and risk transfer. This note uses the compact
[selection estimates](../INTRINSIC-LEAN.md) and the upstream
[priced and budget limits](https://github.com/JonasMoss/phorogram/blob/cff77b5/oracle/notes/bin-budget.md)
at cff77b5. The priced comparison below also covers the uncapped oracle
comparison at price zero.

## Rule and claim

Put $T=n^{1/3}$, $B=\max(1,\lfloor\lambda T\rfloor)$ for fixed
$\lambda>0$. Count **all** bins, including empty bins. Keep the
[original](intrinsic-histogram.md) resolution selector, dyadic $K$ with
$T\le K<2T$ for large $n$, fine grid $G$, and mandatory $d=ks$.
When $d\le B$, minimize the same residual over feasible paths with at
most $B$ bins **in total**. When $d>B$, return the regular histogram
with $b$ bins, where $b$ is the largest power of two at most $\min(B,K)$.
Use deterministic ties and a single bin for $n<2$. The price in the
proof is never needed by the estimator.

For every fixed compact $H^1$ density, writing $L$ for integrated squared
loss and $L_B$ for the unrestricted budget oracle,
$$
T^2 E[L(\widehat H_B)-L_B]\to0,
\qquad T^2 E L(\widehat H_B)\to G_f(\lambda).
$$

## 1. Preserve the priced limit before imposing a cap

Let $Z_n(t)$ minimize $T^2 L+t\,\#\text{bins}/T$ on the fine grid with
the random mandatory boundaries, without the cap. Use the minimum value.
For each fixed $t\ge0$ the unrestricted counterpart $Z_n^*(t)$ converges
in probability and mean to $F(t)=G_f^*(t)$ by upstream. We show
$E[Z_n(t)-Z_n^*(t)]\to0$. The difference is nonnegative.

The [formal rounding proof](../lean/Intrinsic/Rounded.lean) minimizes the
priced cost on the rounded blocks. It proves the upper comparison in
probability needed for the exact cap. The mean comparison below is a
stronger intermediate target in this working argument.

Fix an accuracy first. Use the upper construction of section 3 of the
upstream budget note. There are $N\asymp T$ deterministic blocks, each
with a fixed number $m$ of equal cells. Minimize the priced cost in
each block and concatenate. Choose the fixed mesh parameters so the
limsup of the expected scaled cost is within the requested accuracy
of $F(t)$. Round every potential endpoint down to the $G$-grid.
For $G/T\to\infty$ the order is strictly preserved and the count unchanged.
Here is a direct error check using upstream
[round_bin](https://github.com/JonasMoss/phorogram/blob/cff77b5/oracle/lean/SharpRisk/GridStep.lean).
Take $D=1/(Nm)$, $h=1/G$, and fixed small $\epsilon>0$. Besides the
factor $1+3\epsilon$ on the loss, the scaled derivative error is
$O(T^2 h/N)\|f'\|_2^2$ by bounded overlap of the enlarged bins.
Each candidate endpoint strip has centered mass second moment at most
$\|f\|_\infty h/n$. Sum over all $Nm+1$ endpoints with multiplicity at
most two, irrespective of selection. The scaled noise error is
$O(T^2(Nm+1)h/(n\epsilon D))=O(T/(G\epsilon))$ for this mesh.
Both errors vanish. The price is nonnegative, so the factor may be
applied to the whole objective.

The [Lean proof](../lean/Intrinsic/DyadicCuts.lean) uses a sparse
deterministic cover. It chooses the spacing larger than the maximum
candidate length so each original bin can contain at most one new cut.
It only needs the upper comparison in probability. The argument below
also describes a route to a mean bound.

Now fix a large dyadic $A$. For large $n$ insert all $K/A$-grid
boundaries, from left to right. A cut already present costs nothing.
Every other cut lies inside a deterministic rounded block. Its right
endpoint belongs to that block's menu and its left endpoint is either
in the menu or is the preceding inserted cut. Bound the positive loss
increment by the sum of the two fragment noise costs, using the bias
decrease under splitting. Sum over all possible positive-length fragments
on either side, even if the cut is already present. Each has expected
cost at most $\|f\|_\infty/n$ by binomial variance. This is the
[one-cut argument](../lean/Intrinsic/Pins.lean). Thus the scaled
expected overhead including price is at most
$$
\frac{K}{AT}\big(2(m+2)\|f\|_\infty+t\big).
$$
On $d\le K/A$ this partition is admissible by dyadic nesting. On the
complement use the regular $K$ histogram. Its scaled loss has bounded
second moment by Poincaré and the fixed-grid noise fourth moment, and
its scaled price is bounded. The complement has probability at most
$A E[d]/K\to0$, so its contribution vanishes by Cauchy–Schwarz.
The good-event cost is bounded in expectation by the unconditional
comparison cost by nonnegativity. Take $n$ to infinity first, then
$A$ large for this mesh, and send the approximation errors to zero.
This proves the priced comparison and hence convergence in probability
of $Z_n(t)$ to $F(t)$.

## 2. Recover the budget with slack

The [Lean argument](../lean/Intrinsic/Budget.lean) simplifies this step.
Only the upper witness uses the constrained menu. Lower comparisons at
both neighboring prices hold for every partition by the unrestricted
oracle law. When the maximizing price is zero, use a small positive price
for the upper witness and compare to zero for the lower bound. This also
covers the uniform density. The following is the original argument.

Fix $0<\mu<\lambda$. For nonuniform $f$, take the positive maximizing
price $t$ for $F(t)-\mu t$ from the upstream budget argument (positivity
also follows from the small-price lower bound on a region with positive
density and nonzero slope). At positive prices $F$ is differentiable
and $F'(t)=\mu$. For any minimizing path at price $t$ with count $J$,
$$
\frac{Z_n(t+u)-Z_n(t)}u \le J/T \le
\frac{Z_n(t)-Z_n(t-u)}u,\qquad 0<u<t .
$$
The same random feasible set is used at all three prices. By step 1
and then $u\downarrow0$, $J/T\to\mu$ in probability. Thus the path
fits under the cap with probability tending to one and its scaled loss
converges in probability to $G_f(\mu)=F(t)-\mu t$.

The [regular comparator proof](../lean/Intrinsic/Reference.lean) verifies
the feasibility and moment argument below. The resulting
[oracle_mean theorem](../lean/IntrinsicBudget.lean) applies to every
compact H¹ density, including the uniform density.

Let $R$ be the minimum true loss in the capped feasible set when $d\le B$,
and the fallback loss otherwise. Always $R\ge L_B$. Always $R$ is at
most the regular $b$ loss since $d\mid b$ when $d\le B$. As
$b\asymp_\lambda T$, $T^2R$ has bounded second moment. On the high
probability event just established $R$ is bounded by the priced path's
loss. Uniform integrability gives $\limsup E[T^2R]\le G_f(\mu)$.
Take $\mu\uparrow\lambda$ and use continuity and the unrestricted
budget lower bound. For the uniform density the unpriced mandatory
minimizer may have too many bins, but the regular $d$ histogram on
$d\le B$ has scaled mean loss tending to zero by the selected noise
estimate. The fallback costs $o(1)$ on the scaled mean by the same
second moment argument and $\Pr(d>B)\to0$.

## 3. Transfer to the data-only rule

On $d\le B$, test residual optimality against the capped truth minimizer.
With $a=k/d\le1/2$, continuous trend error $e$ and subblock noise $\xi_d$,
$$
(1-a)\sqrt{L(\widehat H_B)}\le\sqrt R+2e+\|\xi_d\|.
$$
On fallback the loss equals $R$. Everywhere the nonnegative difference
of square roots is bounded by $2a\sqrt R+4e+2\|\xi_d\|$.
The last two terms are $o_{L^2}(1/T)$ by the selector estimates.
For the first, use $E[a^2]\to0$, boundedness of $a$, and the bounded
second moment of $T^2R$. Cauchy–Schwarz now gives the claim.

The same argument by comparison against any fixed smaller budget gives
the unrestricted leading constant when $B/T\to\infty$. No uniform
control of the second-order excess for growing $\lambda$ follows.
