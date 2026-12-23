module

public import Count.Histogram

/-! Algebra of the ordered-pair scale score and the profiled bin criterion. -/

@[expose] public section
namespace OracleCount.Intrinsic

/-- The all-pairs sum less its diagonal uses only three block statistics:
count, sum of cell coordinates, and sum of squared coordinates. -/
theorem pair_score {ι : Type*} (I : Finset ι) (z : ι → ℝ) (k D : ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, k * (1 + z i * z j / D)) -
      (∑ i ∈ I, k * (1 + z i * z i / D)) =
    k * (I.card * ((I.card : ℝ) - 1) +
      ((∑ i ∈ I, z i) ^ 2 - ∑ i ∈ I, (z i) ^ 2) / D) := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_div, ← sq,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

/-- A simultaneous bound on the centered pair scores controls the
bias and dimension of their minimizer. Use penalty j = 2*k_j/n. -/
theorem scale_bound {ι : Type*} (score bias penalty : ι → ℝ) (s j : ι)
    (Z W offset : ℝ) (hp : ∀ i, 0 ≤ penalty i)
    (hmin : score s ≤ score j)
    (hdev : ∀ i, |score i + offset - (bias i ^ 2 + penalty i)| ≤
      2 * Z * bias i + W) :
    bias s ^ 2 + penalty s ≤ 3 * (bias j ^ 2 + penalty j) + 8 * Z ^ 2 + 4 * W := by
  linarith only [(abs_le.mp (hdev s)).1, (abs_le.mp (hdev j)).2, hmin,
    hp s, hp j, sq_nonneg (bias s - 2 * Z), sq_nonneg (bias j - 2 * Z)]

/-- Profiling the trend slope is exact. For a block normalized to unit
length and unit mass, every competing path and slope has at least the
residual of the minimizing path evaluated at its own optimal slope. -/
theorem profile_min {ι : Type*} (energy moment : ι → ℝ) (p : ι) :
    (∀ q, energy p - 12 * (moment p)^2 ≤ energy q - 12 * (moment q)^2) ↔
    (∀ q (b : ℝ), energy p - 12 * (moment p)^2 ≤
      energy q - 2*b*moment q + b^2/12) := by
  constructor
  · intro h q b
    linarith only [h q, sq_nonneg (b - 12 * moment q)]
  · intro h q
    linarith only [h q (12 * moment q)]

end OracleCount.Intrinsic
