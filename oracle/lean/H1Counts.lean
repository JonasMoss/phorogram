module

public import H1Counts.Final

/-! # Occupied bins of oracle histograms for H¹[0,1] densities

Main theorem: `OracleCount.h1_count_order` (file `H1Counts/Final.lean`). For every
density f in H¹[0,1] that is not identically one there are 0 < c ≤ C with
c n^{2/3} ≤ E m⁻ ≤ E m⁺ ≤ C n^{2/3} for all large n, and P(m⁻ ≥ c n^{2/3}) → 1.
Zeros and nonmonotone densities are allowed. The constants depend on f.

## Plan used

F is the distribution function, T = n^{1/3}. All probability is done on the
uniform variables F(X_i), so the laws from `Count` apply for every f.

A. `Public`: `H1Density` (absolutely continuous on [0,1], ∫ f'² < ∞, nonnegative,
   mass one), its equivalent integral form `h1_iff`, and agreement with the
   existing law and counts for f = 1/2 + x (`linear_law`, `linear_counts`).
   Internally f is extended by constants to the line (`Dens` in `Density`).
   `Counts`: the two counts, their attainment and measurability.

B. Upper bound for all f (`Tree`, `Cells`, `Firsts`, `Charge`, `Major`, `Bound`,
   `Upper`). Dyadic stopping in F. On a cell with infimum λ of f, a failed energy
   test costs n · loss > λ. The relative level r = λ 2^{j/2} grows along each
   branch, so the costs sum to a constant although λ can be small. Cells where f
   varies by more than a factor two are paid by ∫|f'|. This differs from section 1
   of compact-h1-counts.md: no comparison between knots and no maximal
   inequality over windows is needed.

C, D. Lower bound for all nonuniform f, in one argument.
   1. Exceptional times (`Weighted`, `Reverse`, `ConstTest`, `Few`, `Blocks`):
      crossings inside a prescribed small set are few, simultaneously for all
      curves. The proof uses time reversal and sign tests.
   2. One Lebesgue point x₀ of f' and f'² with f(x₀) > 0, f'(x₀) ≠ 0 (`Localize`).
      By the Vitali bound, the points in a small interval [A,B] around x₀ whose
      means of |f' - f'(x₀)| are not small at every radius form a set O of
      relatively small measure. No density points and no countable family of
      slopes are needed.
   3. Blocks of length O(1/T) where O or (f' - f'(x₀))² is not small are
      discarded, only a small fraction (`Bad`).
   4. On a remaining successful block both buffers contain a knot (`Force`), the
      loss between them is small (`Compete`), so the block has at least c·T
      robust crossings at points near the complement of O (`Cross`, `Block`). Two
      of them in one bin would allow a profitable cut (`Split`, `Inject`).
   5. Grouping of blocks, transfer from the Poisson law, and bins confined to
      [A,B] by consistency (`Pack`, `Scale`, `Lower`, `Main`, `Order`).
-/
