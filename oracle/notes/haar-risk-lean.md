# Learning split locations and choosing coefficients

[Lean entry point](../lean/HaarRisk.lean) · [Axiom audit](../lean/HaarRiskCheck.lean) · [Issue 8](https://github.com/JonasMoss/phorogram/issues/8)

For a fixed $H^1[0,1]$ density put $m=n^{1/3}$, $J=\int(f|f'|)^{2/3}$,
$H=3E|Z|^{4/3}/(2\sqrt[3]6)$ for standard normal Z. The empirical counts
and the selected tree may use the same observations. All rates are in nats.

## What Lean proves

* **geometry** gives $\liminf m^2 E L\ge HJ$ for any pruning of a finite
  balanced binary interval tree whose description Y satisfies $I(X;Y)=o(m)$.
  Both child fractions must exceed or equal one fixed $\eta>0$. Every
  pruning decision may use the truth and the full sample.
* **geometry_contrasts** allows even a retained descendant with a discarded
  ancestor. The loss is integrated squared error of the empirical reconstruction.
  The constant coefficient is retained. No nonnegativity constraint is imposed
  on the output. The expectation theorems assume integrable loss and joint
  measurability of the scores after deterministic completion by bisection.
  The extension of f used in the code agrees with f throughout the unit interval.
* **geometry_probability** shows that the probability of beating $HJ$ by
  any fixed positive amount in scaled loss vanishes. It uses the coordinate
  expression for loss, proved equal to integrated loss for $n>0$ in
  [Reconstruction](../lean/HaarRisk/Reconstruction.lean). Only the success
  event must be measurable.
* **band_converse** isolates a single range of relevant widths. For each
  $\epsilon>0$ there are $b,\delta>0$ such that, for all sufficiently large n,
  any measurable success event A has probability at most
  $(I(X;Y)+\log 2)/(\delta m)$ whenever for each y one can exhibit a balanced
  representative with leaves of width at most $1/(bm)$ whose normalized score
  stays below $HJ-\epsilon$ on that section of A. Only splits in
  $[1/(bm),b/m]$ contribute. Descriptions specifying just those splits can
  use any compatible completion. The code states the representative criterion
  directly. Continuous global translations are handled in
  [`translated_haar`](../lean/HaarRisk/TranslatedHaar.lean).
* **prescribed** covers finite prunings of a fixed infinite balanced hierarchy,
  even with a sample-dependent depth bound. **kakutani** specializes to any
  fixed fraction $0<\alpha<1$, including Haar at $1/2$. The theorem includes
  longest-first refinement with arbitrary tie order because it permits every
  finite subtree. It does not assert that any tree attains the floor.

The proof first bounds each split by a Gaussian potential difference. Balance
keeps both child lengths away from zero after rescaling in a fixed band.
A shrinking-cell CLT and differentiability give the bound uniformly by
subsequence compactness. Sum down the tree, average within each first subtree
of width at most $b/m$, then integrate over x. Take n large before removing
the band. Clipping the node costs gives bounded differences for the final
information step. No uniformity over a ball of densities is used.

## Adaptive 40–60 comparison

[Block](../lean/HaarRisk/Block.lean) proves the exact loss identity for no
cut versus two cuts, and its specialization to an affine density on a block.
On a block of width h and slope a, either cut saves $H_0=0.06na^2h^3$ in
scaled bias. In units of n times loss, start with the unsplit loss, subtract
$H_0$, then add the minimum of $H_0$ and the two squared noise contrasts.

[Separation](../lean/HaarRisk/Separation.lean) proves the strict Gaussian
comparison. For independent standard normals U,V take
$Z_\pm=(\sqrt5U\pm V)/\sqrt6$, with correlation $2/3$. With $T=53/20$ and
$h_0=0.06T^3$, Lean proves
$$
 \frac{1+T^3/12-h_0+E\min(h_0,Z_+^2,Z_-^2)}{T}<0.681<0.682<H.
$$
This includes the Gaussian density, polar change of variables, radial integral,
angle substitution, rational enclosures and a Gamma lower bound. The finer
[Python enclosure](../sim/haar_adaptive/certificate.py) gives $<0.676122$.
Both round the argument of the exponential bound upward.

**The empirical separation now checks in Lean.**
[PairLimit](../lean/HaarRisk/PairLimit.lean) uses two orthogonal combinations
of the three cell counts in proportions 2:1:2. This proves the joint clipped
limit including zero density. [Cell](../lean/HaarRisk/Cell.lean) controls
the separate deterministic gains by differentiability.
[Aggregate](../lean/HaarRisk/Aggregate.lean) proves **layout_separation**.
For every nonconstant fixed $H^1$ density there exist a positive integer M
and deterministic subdivisions of each of $\lceil n^{1/3}/M\rceil$ equal
macroblocks into 1 through $M^2$ equal cells such that the expected scaled
loss of the three-action cell oracle converges to some $L<HJ$.
[Optimize](../lean/HaarRisk/Optimize.lean) removes the width approximation
error by taking M sufficiently large before n. [PairMenu](../lean/HaarRisk/PairMenu.lean)
and **adaptive_separation** give actual finite menus at some finite rate.
The ceiling and the bounded number of cells are part of this construction.
The bound $0.681$ above is on the Gaussian coefficient. The final fixed
layout theorem asserts a strict improvement over $HJ$.

The deterministic layout and selector can use f. The pilot implementation
in [the earlier notes](geometry-information.md) and the [recursive benchmark](recursive-haar.md)
are separate. Neither is an assumption in the empirical oracle proof.

## Finite positive information

The [finite-rate theorem](finite-rate-gap.md) is verified for arbitrary empirical
partitions. For each nonconstant density there is $c_f>0$ with
$D_f(r)\ge CJ(f)+c_f/(1+r)^5$ for all $r\ge0$. The [Lean proof](../lean/HaarRisk/FiniteRate.lean)
also gives the exact budget criterion for attaining the unrestricted oracle.
The [high-rate theorem](high-information.md) proves matching orders for both profiles when Q is finite and a slower decay when Q is infinite.

The [finite dictionary obstruction](dictionary-gap.md) covers arbitrary finite depth and sample-dependent pruning, including nearest-grid rounding. See [Dictionary.lean](../lean/HaarRisk/Dictionary.lean).

For all exact rational fractions of denominator at most $D_n$, [rational_sharp_iff](../lean/HaarRisk/RationalRisk.lean) proves that expected oracle risk is sharp exactly when $D_n$ tends to infinity, for every nonconstant $H^1$ density.

The [recursive phase theorem](recursive-phase.md) derives a single limit or a continuous periodic profile in a self-similar random field. Lean verifies the [empirical mean formula](../lean/HaarRisk/EmpiricalUnconditional.lean) with no hypothesis left. The KMT coupling comes from an [excerpt of PaperLib](../../vendor/kmt/README.md).

## Reproduce

    lake build HaarRisk
    lake env lean oracle/lean/HaarRiskCheck.lean
    python oracle/sim/haar_adaptive/certificate.py

The audited declarations use only propext, Classical.choice and Quot.sound.
