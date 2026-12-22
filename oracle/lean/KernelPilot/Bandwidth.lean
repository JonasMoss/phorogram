module

public import KernelPilot.Risk
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The bandwidth n^{-1/3} log(e n) -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount

/-- b_n = n^{-1/3} log(e n). -/
def pilotWidth (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 / 3) : ℝ) * Real.log (Real.exp 1 * n)

theorem log_exp_mul {n : ℕ} (hn : 0 < n) : Real.log (Real.exp 1 * n) = 1 + Real.log n := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Real.log_mul (Real.exp_pos 1).ne' this, Real.log_exp]

theorem one_le_log {n : ℕ} (hn : 0 < n) : 1 ≤ Real.log (Real.exp 1 * n) := by
  rw [log_exp_mul hn]
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [Real.log_nonneg this]

theorem pilotWidth_pos {n : ℕ} (hn : 0 < n) : 0 < pilotWidth n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have := one_le_log hn
  unfold pilotWidth
  positivity

/-- The risk bound at b_n is o(n^{-2/3}). -/
theorem width_limit (C : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) *
      (C * pilotWidth n ^ (2 + 2 * a) + 1 / (2 * √Real.pi * n * pilotWidth n))) atTop (𝓝 0) := by
  set c := 2 * a / 3 / (2 + 2 * a) with hc
  have hc0 : 0 < c := by positivity
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => 1 + Real.log n) atTop atTop :=
    tendsto_const_nhds.add_atTop (Real.tendsto_log_atTop.comp hcast)
  have h1 : Tendsto (fun n : ℕ => (1 + Real.log n) / (n : ℝ) ^ c) atTop (𝓝 0) := by
    have e1 := ((tendsto_rpow_neg_atTop hc0).comp hcast)
    have e2 := (isLittleO_log_rpow_atTop hc0).tendsto_div_nhds_zero.comp hcast
    have := e1.add e2
    rw [add_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp]
    rw [Real.rpow_neg (Nat.cast_nonneg n)]; ring
  have h2 : Tendsto (fun n : ℕ => ((1 + Real.log n) / (n : ℝ) ^ c) ^ (2 + 2 * a)) atTop (𝓝 0) := by
    have := h1.rpow_const (p := 2 + 2 * a) (Or.inr (by positivity))
    rwa [Real.zero_rpow (by positivity)] at this
  have h3 : Tendsto (fun n : ℕ => 1 / (2 * √Real.pi) * (1 + Real.log n)⁻¹) atTop (𝓝 0) := by
    simpa using hlog.inv_tendsto_atTop.const_mul (1 / (2 * √Real.pi))
  have h4 := (h2.const_mul C).add h3
  rw [mul_zero, add_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 < 1 + Real.log n := by rw [← log_exp_mul hn]; linarith [one_le_log hn]
  unfold pilotWidth
  rw [log_exp_mul hn, mul_add]
  congr 1
  · rw [Real.div_rpow hl.le (by positivity), Real.mul_rpow (by positivity) hl.le,
      ← Real.rpow_mul hn'.le, ← Real.rpow_mul hn'.le,
      show c * (2 + 2 * a) = 2 * a / 3 by rw [hc]; field_simp]
    have : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 3) * (2 + 2 * a)) = ((n : ℝ) ^ (2 * a / 3))⁻¹ := by
      rw [← Real.rpow_add hn', ← Real.rpow_neg hn'.le]; congr 1; ring
    rw [div_eq_mul_inv, ← this]; ring
  · have e1 : (n : ℝ) * (n : ℝ) ^ (-(1 / 3) : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
      nth_rewrite 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn']; norm_num
    have e2 : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have e3 : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    rw [show 2 * √Real.pi * n * ((n : ℝ) ^ (-(1 / 3) : ℝ) * (1 + Real.log n)) =
      2 * √Real.pi * (n * (n : ℝ) ^ (-(1 / 3) : ℝ)) * (1 + Real.log n) by ring, e1]
    field_simp

/-- **The kernel pilot has error o(n^{-2/3}).** The samples for different n may live on different
probability spaces. -/
theorem pilot_error {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Fin n → Ω n → ℝ} {f f' : ℝ → ℝ} {A a : ℝ}
    (hf : SquareDensity f) (hc : ModulusClass f f' A a) (ha : 0 < a) (ha1 : a ≤ 1)
    (hX : ∀ n k, Measurable (X n k)) (hind : ∀ n, iIndepFun (X n) (P n))
    (hlaw : ∀ n k, (P n).map (X n k) = tailLaw f) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) *
      ∫ w, (∫ x, (gaussPilot (pilotWidth n) (fun k => X n k w) x - f x) ^ 2) ∂P n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (width_limit (4 ^ a / 4 * A ^ 2) ha) (Eventually.of_forall fun n => ?_) ?_
  · exact mul_nonneg (by positivity)
      (integral_nonneg fun w => integral_nonneg fun x => sq_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    gcongr
    exact (gauss_risk hf hc ha ha1 hn (pilotWidth_pos hn) (hX n) (hind n) (hlaw n)).2

end OracleCount
