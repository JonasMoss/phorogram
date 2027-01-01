import Survey.EqualFree

/-! The bound of `Survey.equal_free` for f = ½ + x, the value of R^(1/3) / J for this density, and the axioms. Run with
`lake env lean oracle/lean/Survey/EqualFreeCheck.lean`. -/

open MeasureTheory Set Filter Survey
open scoped Topology

private theorem line_deriv (x : ℝ) : deriv line x = 1 := by unfold line; simp

private theorem line_natural (x : ℝ) : natural line x = (1/line x)^(1/3:ℝ) := by
  rw [natural, line_deriv, one_pow]

private theorem line_R : R line = 1 := by simp [R, line_deriv]

/-- The longest natural length of ½ + x is 3^(1/3) times the shortest. -/
private theorem line_range : ∀ x ∈ Icc (0:ℝ) 1, (2/3:ℝ)^(1/3:ℝ) ≤ natural line x ∧
    natural line x ≤ 3^(1/3:ℝ) * (2/3:ℝ)^(1/3:ℝ) := fun x hx => by
  have h : 0 < line x := by unfold line; linarith [hx.1]
  rw [line_natural, ← Real.mul_rpow (by norm_num) (by norm_num)]
  constructor <;> refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  · rw [le_div_iff₀ h]; unfold line; linarith [hx.2]
  · rw [div_le_iff₀ h]; unfold line; linarith [hx.1]

/-- For ½ + x the theorem gives 1 ≤ R^(1/3) / J < 1.0345. -/
example : J line ≤ 1 ∧ 1 ≤ J line * 1.0345 := by
  have h := equal_free line_density
  simp only [line_R, Real.one_rpow] at h
  have h1 := h.2 _ (3^(1/3:ℝ)) (by positivity) (Real.one_lt_rpow (by norm_num) (by norm_num))
    ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun x hx _ => line_range x hx))
  have h2 := (abs_lt.mp price_values.2.2.2).2
  rw [priceOfEqual] at h2
  have hJ : 0 ≤ J line := intervalIntegral.integral_nonneg zero_le_one fun x hx =>
    Real.rpow_nonneg (mul_nonneg (line_density.nonneg x hx) (abs_nonneg _)) _
  exact ⟨h.1, h1.trans (mul_le_mul_of_nonneg_left (by linarith) hJ)⟩

/-- For ½ + x the ratio R^(1/3) / J is 1.010 up to rounding. -/
example : |R line^(1/3:ℝ) / J line - 1.010| < 0.0005 := by
  have e : J line = 3/5*((3/2:ℝ)^(5/3:ℝ) - (1/2:ℝ)^(5/3:ℝ)) := by
    have h1 : J line = ∫ x in (0:ℝ)..1, (1/2 + x)^(2/3:ℝ) := by simp only [J, line_deriv, abs_one, mul_one, line]
    rw [h1, intervalIntegral.integral_comp_add_left (fun x => x^(2/3:ℝ)), integral_rpow (.inl (by norm_num))]
    norm_num; ring
  have root {y : ℝ} (hy : 0 ≤ y) : (y^(5/3:ℝ))^3 = y^5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  have h1 := root (show (0:ℝ) ≤ 3/2 by norm_num)
  have h2 := root (show (0:ℝ) ≤ 1/2 by norm_num)
  have p1 : (0:ℝ) ≤ (3/2)^(5/3:ℝ) := by positivity
  have p2 : (0:ℝ) ≤ (1/2)^(5/3:ℝ) := by positivity
  have a1 : 1.9655 < (3/2:ℝ)^(5/3:ℝ) := lt_of_pow_lt_pow_left₀ 3 p1 (by rw [h1]; norm_num)
  have a2 : (3/2:ℝ)^(5/3:ℝ) < 1.9656 := lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [h1]; norm_num)
  have b1 : 0.3149 < (1/2:ℝ)^(5/3:ℝ) := lt_of_pow_lt_pow_left₀ 3 p2 (by rw [h2]; norm_num)
  have b2 : (1/2:ℝ)^(5/3:ℝ) < 0.3150 := lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [h2]; norm_num)
  have hJ : 0 < J line := by rw [e]; linarith
  rw [line_R, Real.one_rpow, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hJ, div_lt_iff₀ hJ, e]
  constructor <;> linarith

example := theta_means line_density
example := equal_free_sharp one_lt_two
example := equal_free_unbounded 1000 (ε := 1/100) (by norm_num)

#print axioms theta_means
#print axioms equal_free
#print axioms equal_free_sharp
#print axioms equal_free_unbounded
#print axioms price_values
