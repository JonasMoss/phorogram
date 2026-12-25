module

public import FreeCuts.Beta
public import FreeCuts.Meaning
public import FreeCuts.Notched
public import FreeCuts.Symmetric
public import FreeCuts.Tilt
public import FreeCuts.Wiggle

/-!
# Free cuts: how many bins of the best histogram are redundant?

Among all histograms of a sample on [0,1] take those closest to the density `f` in mean square
(`IsOptimal`, `isOptimal_iff`). Let `mMin` and `mMax` be the least and the greatest number of
occupied bins among them. How large can `mMax - mMin` be if `f` has no flat parts?

1. **If `f` may change with `n`: as large as for the uniform density.** For `f = 1 + κ cos(2πnx)`
   the pair `(mMin, mMax)` has the same law as for the uniform density (`wiggle_law_eq_uniform`),
   and the expected difference is at least `c √n` (`wiggle_gap`).
2. **If `f` is fixed and turns finitely often: at most one free cut per turning point**
   (`at_most_one_free_cut_per_turning_point`). None if `f` is strictly monotone
   (`no_free_cut_of_monotone`).
3. **If `f` is fixed and arbitrary: more than any multiple of `√n`.** One density, at most 3 and
   equal to a positive constant on no interval, has an expected difference of at least `C √n` for
   every `C` and infinitely many `n` (`exists_density_large_gap`).

The reason for 2 is a balance (`balance`): at a free cut `f` has the same mean on both sides.

Examples:
* Beta densities have at most one free cut (`beta_at_most_one_free_cut`), and none if they are
  monotone (`beta_no_free_cut`). The uniform density Beta(1,1) is the only exception.
* For two observations and a symmetric density between 0.6 and 1.4, one bin and two bins are both
  best with probability at least 1/2 (`symmetric_two`).
* An arbitrarily small tilt of the uniform density removes the ambiguity (`tilt_unambiguous`).
-/
