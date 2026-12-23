# Score weight in Lean: state of the work

**Status.** `score_lower`, `score_attains`, `score_unique`, `score_order` of [menu-lean-contract.md](menu-lean-contract.md) are proved in Lean, with the definitions in `oracle/lean/ScoreWeight/Defs.lean`. No sorry, axioms propext, Classical.choice, Quot.sound. Root file `ScoreWeight.lean`, axiom check `ScoreWeightCheck.lean`. The paper proof is Theorem 11 in [score-knots.md](../score-knots.md).

**What is assumed.** The first three need `PhiLaw c`: $\sqrt r(\varphi(r)-C)\to c$. The fourth needs `PhiOrder c₁ c₂`: $c_1r^{-1/2}\le\varphi(r)-C\le c_2r^{-1/2}$ for $r\ge1$. Both are hypotheses of the Lean theorems in this library. Both are now proved elsewhere: `PhiOrder` is `mesh_excess_order` in `MeshExcess`, and `PhiLaw c` for one $c>0$ is `phi_limit` in `PhiFinite/LawFinal.lean`, which also has the theorems without hypotheses.

**A corrected definition.** At first `phi` in `PhiLaw` and `PhiOrder` meant `OracleCount.phi` (`H1Counts/Tree.lean`, now `H1Counts.phi`), not `GridGeneral.phi`, and `PhiLaw c` was false for every $c$. Now both definitions say `GridGeneral.phi`.

**Files.**
* Phi: a bound on $\varphi-C$ for large $r$ gives $\varphi(r)-C\ge\kappa(r+M)^{-1/2}$ and $\varphi(r)-C\le\kappa r^{-1/2}+Kr^{-2}$ for all $r>0$.
* Base: integrability of the three integrands, $J>0$.
* Point: both bounds at one point.
* Lower: the lower bound, uniform in $\rho$ (`low_all`). Upper: the score weight with a uniform share (`up_mix`).
* Unique: Fatou's lemma and strictness (`unique_low`).
* Main: the four theorems.

**Differences from the paper proof.**
* Young's inequality at one point, with a price per knot, replaces Hölder's inequality. With $w=f^{1/3}|f'|^{2/3}$, $s$ knots per length and $A=\sqrt{J/\lambda}$ it is $w^{3/2}s^{-1/2}+\frac12A^3s\ge\frac32Aw$, with equality only for $s=w/A^2$.
* The shift $M$ replaces the split at $r_\delta$. It costs a factor $(1-A^2Mf^{-2/3}/3)_+$, which goes away by dominated convergence. $\int(f'^2/f)^{1/3}$ need not be finite, so the shift cannot be integrated directly.
* The upper bound needs no dominated convergence. It is an explicit inequality for each $\lambda>1$.

**Not covered.** The limits are iterated: first $n\to\infty$ for fixed $\lambda$, then $\lambda\to\infty$. `score_unique` is for a fixed $\rho$. The lower bound compares deterministic densities only, not placements that see the sample.
