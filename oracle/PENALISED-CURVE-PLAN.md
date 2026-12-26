# Fixed-offset risk and the next penalty scale

The [curve](notes/critical-curve.md) is a paper proof draft. Two separate
agent reviews checked the [scan, bridge and transform](reviews/curve-local-ref.md)
and the [global selection argument](reviews/curve-selection-ref.md).
Neither reported a blocking error within its scope. Both rely on inputs
from the earlier reductions. They do not constitute external peer review.

## What to prove next

| Target | Current status | Main difficulty |
|---|---|---|
| Counting near ties and bounding selected marks | [Finite Lean checks](lean/Penalised/FastCurveAudit.lean) and [block comparisons](lean/Penalised/FastMarkAudit.lean) | Instantiate them with measurable events and uniform errors |
| Empirical bridge approximation | Uniform KMT already in this project | Carry the tail bound through the density quantile map and local rescaling |
| Compact two-endpoint scan | Paper proof using Kabluchko, Proposition 1 | Exact two-parameter, locally stationary extreme-value asymptotic |
| Law around a Brownian minimum | Pieces available upstream | Joint density in minimum and time, conditional paths on both sides |
| Price minimising expected risk | [Conditional argmin theorem](notes/critical-optimum.md) | Global rare marks and increments of long-bin risk |

The next Lean step with the clearest payoff is a version of the
uniform empirical bridge bound for **all half-open intervals** in the
density model. The local count error is at most twice the prefix
error by subtraction. Keep the measurable envelope and exponential
tail. A fixed grid would not justify continuous cut selection.

The next high-risk mathematical step is different. At
$\lambda=L+(11/3)\log L+s$, the [local rare-event argument](notes/critical-rare.md)
predicts a mark probability asymptotic to
$r e^{-s/2}/(3\sqrt{2\pi}L)$ in an interior core before selection.
The block used to prove the fixed-offset limit contains only order
$(\log L)^2$ sites. Its expected number of these marks tends to zero.
An additive error of one mark per block already overwhelms the target.
The fixed-offset concentration proof cannot simply be reused at that
precision. In particular the local result does not verify assumption
3 of the conditional argmin theorem. A separate estimate of long-bin
risk differences is also needed.

## Source search for Lean probability results

Checked declarations at the commits linked below. The project uses
Lean 4.37.1. Only the local excerpts and project files are already
part of the workspace. The other entries are source leads, not newly
built dependencies. No project pins changed.

### Reuse locally

* [KMT and DKW sources and pins](../vendor/kmt/README.md).
  [HaarRisk.exists_uniformKMT](lean/HaarRisk/PaperKmt.lean) already
  upgrades the rational-time coupling to the
  [all-times strict-left version](lean/HaarRisk/KmtCoupling.lean).
  The latter gives a measurable $D$ with
  $\Pr(D>C\log n+x)\le C e^{-cx}$. Retain this probability statement
  rather than just an integrated squared estimate.
* The [finite comparison audit](lean/Penalised/FastMarkAudit.lean)
  proves that if every coordinate combination is feasible and the
  separable score has uniform block error $e$, total deficit is at
  most the optimiser slack plus $2e$. No attainment is required.
  The mark sandwich bounds the two count errors by that budget
  divided by the test tolerance. The low-point witness on empty
  cuts is necessary near the boundary.

### Upstream candidates

1. **TauCeti.** The [interval bridge](https://github.com/TauCetiProject/TauCeti/blob/97a439ed295d98f5ea38737ce535ea895a6b6d7c/TauCeti/Probability/BrownianMotion/Bridge/Interval.lean)
   gives the law of the rescaled residual and its independence from
   the path outside the interval via
   `indepFun_standardBrownianBridgePathOn`. Iterate over deterministic
   disjoint cores before revealing minimum summaries. The
   [Gaussian field theorem](https://github.com/TauCetiProject/TauCeti/blob/97a439ed295d98f5ea38737ce535ea895a6b6d7c/TauCeti/Probability/RandomField/GaussianField/BorellTIS.lean)
   gives `borell_tis_of_continuous` on separable index spaces, with
   almost sure continuity and boundedness. Apply it to the difference
   field for opposite-sign excursions. This checkout uses Lean
   4.38.0-rc2. Neither file was present at the same path at our
   original TauCeti pin. The older [basic bridge module](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Probability/BrownianMotion/Bridge/Basic.lean)
   is available at that pin.
2. **Google DeepMind PaperLib at the original KMT pin (Lean 4.37.0).**
   [GaussianSupremum](https://github.com/google-deepmind/formal-papers/blob/34b8ab7b22fb242b9f2c1223dc133ab3a39783ef/PaperLib/Probability/Concentration/GaussianSupremum.lean)
   has `IsGaussianProcess.borell_tis_mean_sup_of_separable`.
   It asks for continuity and boundedness on every path and a uniform
   variance bound. Use a continuous path space or a verified modification.
   For the difference field the bound on the variance is two.
   [KilledBessel](https://github.com/google-deepmind/formal-papers/blob/34b8ab7b22fb242b9f2c1223dc133ab3a39783ef/PaperLib/Probability/BrownianMotion/KilledBessel.lean)
   provides the radial transition density including the entrance law,
   `IsPreBrownianVector.hasLaw_bessel3D` and `lintegral_bessel3D_grid`.
   The conditional minimum decomposition remains a separate task.
3. **Exact scan remains a gap.**
   [PaperLib PickandsPiterbarg](https://github.com/google-deepmind/formal-papers/blob/34b8ab7b22fb242b9f2c1223dc133ab3a39783ef/PaperLib/Probability/ExtremeValue/PickandsPiterbarg.lean)
   treats a stationary process indexed by one real variable. A movable
   interval has two free endpoints. This theorem does not supply
   [Kabluchko's compact rectangle result](https://arxiv.org/pdf/1007.0312#page=7).
   No exact Lean match was located in these searches. Keep this
   assumption visible in a conditional scan reduction.

Run the local checks from the repository root.

~~~sh
lake build Penalised
lake env lean oracle/lean/PenalisedCurveAuditCheck.lean
~~~
