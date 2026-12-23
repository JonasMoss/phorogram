module

public import Count.Histogram

/-! # Approximation of a local affine trend by mandatory cell averages -/

noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic

/-- Integrated squared error against a constant, including the exact bias term. -/
theorem affine_loss (l r a b y : ℝ) :
    (∫ x in l..r, (a + b * x - y) ^ 2) =
      (r - l) * (a + b * ((l + r) / 2) - y) ^ 2 + b ^ 2 * (r - l) ^ 3 / 12 := by
  by_cases hb : b = 0
  · simp [hb, intervalIntegral.integral_const, smul_eq_mul]
  have h (x : ℝ) : (a + b * x - y) ^ 2 = b ^ 2 * (x + (a-y)/b) ^ 2 := by
    field_simp
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun x : ℝ => x ^ 2), integral_pow]
  norm_num
  field_simp
  ring

theorem affine_mean {l r : ℝ} (hl : l < r) (a b : ℝ) :
    (∫ x in l..r, a + b * x) / (r-l) = a + b * ((l+r)/2) := by
  rw [intervalIntegral.integral_add (intervalIntegrable_const)
      ((intervalIntegral.intervalIntegrable_id).const_mul _), intervalIntegral.integral_const_mul,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
  have := sub_pos.mpr hl
  field_simp
  ring

/-- Squared L2 mass lost by replacing an affine trend by its means on s
equal subcells is at most 1/s² of its squared norm on the block. -/
theorem affine_subdivision {s : ℕ} (hs : 0 < s) {l r : ℝ} (hl : l < r) (a b : ℝ) :
    let edge := fun i : ℕ => l + i * ((r-l)/s)
    let avg := fun i : ℕ =>
      (∫ x in edge i..edge (i+1), a + b*x) / (edge (i+1) - edge i)
    (∑ i ∈ Finset.range s, ∫ x in edge i..edge (i+1), (a+b*x-avg i)^2)
      ≤ (1/(s:ℝ))^2 * ∫ x in l..r, (a+b*x)^2 := by
  intro edge avg
  have hpos : (0:ℝ) < s := by exact_mod_cast hs
  have hw := sub_pos.mpr hl
  have length (i : ℕ) : edge (i+1) - edge i = (r-l)/s := by
    dsimp [edge]
    push_cast
    ring
  have loss (i : ℕ) : (∫ x in edge i..edge (i+1), (a+b*x-avg i)^2) =
      b^2 * ((r-l)/s)^3 / 12 := by
    have hi : edge i < edge (i+1) :=
      sub_pos.mp (by rw [length]; exact div_pos hw hpos)
    dsimp only [avg]
    rw [affine_loss, affine_mean hi, length]
    ring
  have h := affine_loss l r a b 0
  simp only [sub_zero] at h
  simp_rw [loss]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h]
  have hn := mul_nonneg hw.le (sq_nonneg (a + b * ((l+r)/2)))
  field_simp
  nlinarith

end OracleCount.Intrinsic
