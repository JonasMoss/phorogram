# Gluing and the sharp risk of the unrestricted fit on positive patches

Import `Penalised.GlueExpected` and open `OracleCount.Penalised.Local`.

## Fixed-patch theorems

Let $f$ be an H¹ density on $[0,1]$, let $0<a<b<1$ and suppose $f>0$
throughout $[a,b]$. Zeros elsewhere are allowed. Fix $p\ge0$ and assume
$n^{1/3}w_n\to c>0$. Fit the penalised least-squares histogram on all of
$[0,1]$, with minimum bin width $w_n$ and total score tolerance $\delta_n$.
No bin boundaries are prescribed for this fit. Set

$$
L_{a,b}=\frac1c\int_a^b f(t) C\left(c^{3/2}\frac{f'(t)}{\sqrt{f(t)}},p\right)\,dt,
\qquad
R_n(B)=n^{2/3}\int_a^b(f(t)-\widehat f_B(t))^2\,dt .
$$

* [patch_risk_limit](lean/Penalised/GluePatch.lean) assumes $w_n\delta_n\to0$.
  For every $\varepsilon,\eta>0$, eventually the outer probability that
  **some** qualifying global partition $B$ has $|R_n(B)-L_{a,b}|>\varepsilon$
  is at most $\eta$. This applies to exact maxima whenever they exist.
* [patch_mise_limit](lean/Penalised/GlueExpected.lean) uses the project's
  [measurable estimator](lean/Penalised/Estimator.lean) with any fixed
  $\delta>0$. It proves $\mathbb E R_n(\widehat B_n)\to L_{a,b}$.
  The estimator uses only the data and tuning parameters. The patch enters
  solely in evaluating loss.

Both conclusions have a single limit in $n$. The integral includes the entire
fixed patch, even when its endpoints fall strictly inside fitted bins.

## Why the tolerance stays small

[extract_tiles](lean/Penalised/GlueExtract.lean) converts the bins between
two cuts into a local tiling and preserves sums of any bin function.
[replace_block](lean/Penalised/GlueReplace.lean) splices a new tiling into
the partition and preserves exterior cuts and disjoint blocks.

For any subset $S$ of a disjoint block family, [glue_blocks](lean/Penalised/Glue.lean)
constructs one valid global competitor $A$ for the cut partition $D$.
For every additive statistic $F$, writing $F_i$ for its sum on the physical
bins of block $i$, it gives the exact identity

$$
\sum_{e\in A}F(e)-\sum_{e\in D}F(e)
=\sum_{i\in S}\big(F_i(m_i)-F_i(l_i)\big).
$$

Taking all blocks and the least-squares score, `restrict_nearMax` therefore
transfers a global deficit $d$ to a **single joint deficit $d$**.
This deterministic argument permits gaps and touching blocks.
It requires both endpoints of each block among the cuts and no prescribed
cut strictly inside a block.

## Removing the auxiliary grid

1. [repair_restrict](lean/Penalised/GlueRepair.lean) combines the score
   identity with [boundary insertion](PENALISED-BOUNDARY-LEAN.md).
   A repair budget $\rho$ gives block deficit at most $\rho/w_n$
   and scaled squared distance at most $2\rho/c$ for large $n$.
2. [grid_blockISE](lean/Penalised/GlueSum.lean) sums the exact
   [block integrals](lean/Penalised/GlueIntegral.lean).
   [risk_of_fitDistSq](lean/Penalised/GlueDistance.lean) transfers the
   [constrained loss limit](PENALISED-ERROR-LEAN.md) back to the original fit.
   This yields [glued_grid_limit](lean/Penalised/GlueLimit.lean).
3. Use complete blocks up to $b$ for the lower bound. For the upper bound,
   [extend the patch](lean/Penalised/GlueExtend.lean) to $z>b$ with an
   arbitrarily small increase in limiting loss. For fixed large $J$ and
   sufficiently large $n$, the grid for $[a,z]$ covers $[a,b]$. Monotonicity
   of integrated squared loss for the same original fit gives the squeeze.
4. [Measurability](lean/Penalised/GlueMeas.lean) and the second moment of
   the scaled whole-interval loss give [convergence of means](lean/Penalised/GlueMean.lean).

## Scope and verification

The [whole-interval theorem](PENALISED-EDGE-LEAN.md) covers zeros and endpoints via a separate local risk bound.
The fixed-patch proof uses the untilted global repair and does not assume
or prove the alternative tilted-cost hypothesis `BlockApprox`.

Run `lake build Penalised` and `lake env lean oracle/lean/PenalisedGlueCheck.lean`.
The [audit](lean/PenalisedGlueCheck.lean) prints definitions, signatures and axioms.
