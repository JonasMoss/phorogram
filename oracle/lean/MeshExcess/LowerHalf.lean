module

public import MeshExcess.LowerWalk

/-! # A Gaussian walk above a line

Lemma 7 of `oracle/notes/wip/mesh-lower.md`. The walk starts at x > 0 and has total variance τ. The
probability that it stays above the line b t and ends at a height between √τ and 2√τ above it is
at least a constant times x/√τ (`stay_line`). The steps may have any widths.

The barrier is the probability to end in J = [√τ, 2√τ] minus the probability to end in -J, for a
walk that is not stopped. It is odd, so it is negative below the line, and no overshoot has to be
estimated. A drift is one shift of the normal law (`tilt`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.MeshExcess
open SharpRisk

/-! ### Two sets and an odd function -/

/-- Indicator of [α,2α] minus indicator of [-2α,-α]. -/
def oddInd (α y : ℝ) : ℝ :=
  (Icc α (2*α)).indicator (fun _ => 1) y - (Icc α (2*α)).indicator (fun _ => 1) (-y)

theorem oddInd_meas (α : ℝ) : Measurable (oddInd α) := by
  have h : Measurable ((Icc α (2*α)).indicator fun _ : ℝ => (1:ℝ)) :=
    measurable_const.indicator measurableSet_Icc
  exact h.sub (h.comp measurable_neg)

theorem ind_bounds (s : Set ℝ) (y : ℝ) :
    0 ≤ s.indicator (fun _ => (1:ℝ)) y ∧ s.indicator (fun _ => (1:ℝ)) y ≤ 1 :=
  ⟨indicator_nonneg (fun _ _ => zero_le_one) _, indicator_le_self' (fun _ _ => zero_le_one) _⟩

theorem oddInd_abs (α y : ℝ) : |oddInd α y| ≤ 1 := by
  have h1 := ind_bounds (Icc α (2*α)) y
  have h2 := ind_bounds (Icc α (2*α)) (-y)
  rw [oddInd, abs_le]; constructor <;> linarith

theorem oddInd_neg (α y : ℝ) : oddInd α (-y) = -oddInd α y := by
  simp only [oddInd, neg_neg]; ring

theorem oddInd_nonpos {α y : ℝ} (h : y ∉ Icc α (2*α)) : oddInd α y ≤ 0 := by
  have h2 := (ind_bounds (Icc α (2*α)) (-y)).1
  rw [oddInd, indicator_of_notMem h]; linarith

theorem heat_neg (α : ℝ) (s : ℝ≥0) (z : ℝ) :
    heat (oddInd α) s (-z) = -heat (oddInd α) s z := by
  have h := gaussianReal_map_neg (μ := 0) (v := s)
  rw [neg_zero] at h
  have hm : Measurable fun y => oddInd α (-z + y) := (oddInd_meas α).comp (by fun_prop)
  unfold heat
  conv_lhs => rw [← h]
  rw [integral_map (by fun_prop) hm.aestronglyMeasurable, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [← oddInd_neg]; congr 1; ring

/-- The density formula. -/
theorem heat_eq {α : ℝ} {s : ℝ≥0} (hs : s ≠ 0) (z : ℝ) : heat (oddInd α) s z =
    ∫ y in Icc α (2*α), (gaussianPDFReal 0 s (y - z) - gaussianPDFReal 0 s (y + z)) := by
  have hp : ∀ c : ℝ, Integrable fun y => gaussianPDFReal 0 s (y + c) := fun c =>
    (integrable_gaussianPDFReal 0 s).comp_add_right c
  have hm : MeasurableSet (Icc α (2*α)) := measurableSet_Icc
  have e1 : heat (oddInd α) s z = ∫ y, gaussianPDFReal 0 s (y - z) * oddInd α y := by
    rw [heat, integral_gaussianReal_eq_integral_smul hs,
      ← integral_sub_right_eq_self (fun y => gaussianPDFReal 0 s y • oddInd α (z + y)) z]
    simp only [smul_eq_mul, add_sub_cancel]
  have e2 (y : ℝ) : gaussianPDFReal 0 s (y - z) * oddInd α y =
      (Icc α (2*α)).indicator (fun y => gaussianPDFReal 0 s (y - z)) y -
      (Icc α (2*α)).indicator (fun y => gaussianPDFReal 0 s (y + z)) (-y) := by
    have e3 : gaussianPDFReal 0 s (-y + z) = gaussianPDFReal 0 s (y - z) := by
      simp only [gaussianPDFReal, sub_zero]
      congr 3; ring
    simp only [oddInd, indicator]
    split_ifs <;> simp [e3]
  have i1 : Integrable ((Icc α (2*α)).indicator fun y => gaussianPDFReal 0 s (y - z)) := by
    have := hp (-z)
    simp only [← sub_eq_add_neg] at this
    exact this.indicator hm
  have i2 : Integrable ((Icc α (2*α)).indicator fun y => gaussianPDFReal 0 s (y + z)) :=
    (hp z).indicator hm
  rw [e1]
  simp only [e2]
  rw [integral_sub i1 i2.comp_neg, integral_neg_eq_self
    ((Icc α (2*α)).indicator fun y => gaussianPDFReal 0 s (y + z)), ← integral_sub i1 i2,
    ← integral_indicator hm]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [indicator]
  split_ifs <;> simp

/-- The nearer point has the larger density. -/
theorem pdf_gap {s : ℝ≥0} (hs : s ≠ 0) (y z : ℝ) :
    (√(2 * Real.pi * s))⁻¹ * (Real.exp (-(y+z)^2/(2*s)) * (2*y*z/s)) ≤
      gaussianPDFReal 0 s (y - z) - gaussianPDFReal 0 s (y + z) := by
  have hs' : (0:ℝ) < s := by positivity
  simp only [gaussianPDFReal, sub_zero, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e : -(y-z)^2/(2*s) = -(y+z)^2/(2*s) + 2*y*z/s := by field_simp; ring
  have h1 := Real.add_one_le_exp (2*y*z/s)
  rw [e, Real.exp_add]
  have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(y+z)^2/(2*s))).le
  linarith

theorem heat_nonneg {α : ℝ} (hα : 0 < α) (s : ℝ≥0) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ heat (oddInd α) s z := by
  by_cases hs : s = 0
  · subst hs
    have h : -z ∉ Icc α (2*α) := fun h => by linarith [h.1]
    rw [heat_zero, oddInd, indicator_of_notMem h, sub_zero]
    exact (ind_bounds _ _).1
  · rw [heat_eq hs]
    refine setIntegral_nonneg measurableSet_Icc fun y hy => ?_
    have hy0 : 0 ≤ y := hα.le.trans hy.1
    exact le_trans (by positivity) (pdf_gap hs y z)

theorem heat_nonpos {α : ℝ} (hα : 0 < α) (s : ℝ≥0) {z : ℝ} (hz : z ≤ 0) :
    heat (oddInd α) s z ≤ 0 := by
  have := heat_nonneg hα s (neg_nonneg.2 hz)
  rw [heat_neg] at this; linarith

/-- The constant of `stay_line`. -/
def lineC : ℝ := (√(2 * Real.pi))⁻¹ * (2 * Real.exp (-(9/2)))

theorem lineC_pos : 0 < lineC := by unfold lineC; positivity

theorem heat_lower {s : ℝ≥0} (hs : s ≠ 0) {z : ℝ} (hz : 0 ≤ z) (hz2 : z ≤ √s) :
    lineC * (z/√s) ≤ heat (oddInd (√s)) s z := by
  have hs' : (0:ℝ) < s := by positivity
  set α := √(s:ℝ) with hα
  have hα0 : 0 < α := Real.sqrt_pos.2 hs'
  have hsq : (s:ℝ) = α^2 := (Real.sq_sqrt hs'.le).symm
  rw [heat_eq hs]
  have hi : IntegrableOn (fun y => gaussianPDFReal 0 s (y - z) - gaussianPDFReal 0 s (y + z))
      (Icc α (2*α)) := by
    have h1 := (integrable_gaussianPDFReal 0 s).comp_add_right (-z)
    have h2 := (integrable_gaussianPDFReal 0 s).comp_add_right z
    simp only [← sub_eq_add_neg] at h1
    exact (h1.sub h2).integrableOn
  have hv : volume.real (Icc α (2*α)) = α := by
    rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  have e : lineC * (z/α) = ∫ _ in Icc α (2*α), lineC * (z/α) / α := by
    rw [setIntegral_const, hv, smul_eq_mul]; field_simp
  rw [e]
  refine setIntegral_mono_on (integrableOn_const (by simp)) hi measurableSet_Icc fun y hy => ?_
  have hy0 : 0 ≤ y := hα0.le.trans hy.1
  refine le_trans ?_ (pdf_gap hs y z)
  have e1 : √(2 * Real.pi * s) = √(2*Real.pi) * α := Real.sqrt_mul (by positivity) _
  have h1 : Real.exp (-(9/2)) ≤ Real.exp (-(y+z)^2/(2*s)) := by
    refine Real.exp_le_exp.2 ?_
    rw [hsq, neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
    nlinarith [hy.2]
  have h2 : 2*(z/α) ≤ 2*y*z/s := by
    rw [hsq, show 2*(z/α) = 2*α*z/α^2 by field_simp]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hy.1 hz]
  rw [e1, mul_inv, lineC]
  calc _ = (√(2*Real.pi))⁻¹ * α⁻¹ * (Real.exp (-(9/2)) * (2*(z/α))) := by field_simp
    _ ≤ _ := by gcongr

/-! ### Drift -/

/-- An exponential weight is a shift. -/
theorem tilt (c : ℝ) (F : ℝ → ℝ) :
    ∫ z, Real.exp (c*z) * F z ∂nor = Real.exp (c^2/2) * ∫ z, F (z + c) ∂nor := by
  rw [nor, integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul,
    ← integral_sub_right_eq_self
      (fun z => Real.exp (c^2/2) * gaussianPDFReal 0 1 z • F (z + c)) c]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [smul_eq_mul, sub_add_cancel, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  have : Real.exp (-z^2/2) * Real.exp (c*z) = Real.exp (c^2/2) * Real.exp (-(z-c)^2/2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination (√(2*Real.pi))⁻¹ * F z * this

theorem exp_heat_int {h : ℝ → ℝ} (hh : Measurable h) (hK : ∀ y, |h y| ≤ 1) (s : ℝ≥0)
    (A b c d e y : ℝ) :
    Integrable (fun z => A * (Real.exp (b*(y + c*z) - d) * heat h s (y + c*z - e))) nor := by
  have h1 : Integrable (fun z : ℝ => Real.exp ((b*c) * z)) nor := integrable_exp_mul_gaussianReal _
  have h2 : Measurable fun z => heat h s (y + c*z - e) := (heat_meas hh s).comp (by fun_prop)
  have h3 := (h1.mul_const (Real.exp (b*y - d))).mul_bdd (c := 1) h2.aestronglyMeasurable
    (ae_of_all _ fun z => heat_abs hK s _)
  refine (h3.const_mul A).congr (ae_of_all _ fun z => ?_)
  simp only
  rw [← Real.exp_add]
  congr 3; ring

/-! ### The walk above a line -/

/-- Time after k steps. -/
def clock (a : ℕ → ℝ) (k : ℕ) : ℝ := ∑ l ∈ Finset.range k, a l ^ 2

theorem clock_succ (a : ℕ → ℝ) (k : ℕ) : clock a (k+1) = clock a k + a k ^ 2 :=
  Finset.sum_range_succ _ _

theorem clock_zero (a : ℕ → ℝ) : clock a 0 = 0 := rfl

theorem clock_mono (a : ℕ → ℝ) : Monotone (clock a) :=
  monotone_nat_of_le_succ fun k => by rw [clock_succ]; linarith [sq_nonneg (a k)]

theorem clock_nonneg (a : ℕ → ℝ) (k : ℕ) : 0 ≤ clock a k := clock_mono a (Nat.zero_le k)

/-- Variance of the steps k, …, n-1. -/
def rest (a : ℕ → ℝ) (n k : ℕ) : ℝ≥0 := ∑ l ∈ Finset.Ico k n, sqn (a l)

theorem rest_step (a : ℕ → ℝ) {n k : ℕ} (h : k < n) :
    rest a n k = sqn (a k) + rest a n (k+1) := Finset.sum_eq_sum_Ico_succ_bot h _

theorem rest_self (a : ℕ → ℝ) (n : ℕ) : rest a n n = 0 := by simp [rest]

theorem rest_coe (a : ℕ → ℝ) {n k : ℕ} (h : k ≤ n) :
    (rest a n k : ℝ) = clock a n - clock a k := by
  rw [rest, clock, clock, ← Finset.sum_Ico_eq_sub _ h, NNReal.coe_sum]; rfl

/-- **Staying above a line.** -/
theorem stay_line {n : ℕ} {a : ℕ → ℝ} {b τ x : ℝ} (hb : 0 ≤ b) (hn : clock a n = τ) (hτ : 0 < τ)
    (hx : 0 ≤ x) (hx2 : x ≤ √τ) :
    Real.exp (-(2*b*√τ + b^2*τ)) * (lineC * (x/√τ)) ≤
      stay n a (fun k => if k = n then {y | y - b*τ ∈ Icc (√τ) (2*√τ)} else
        {y | b * clock a k < y}) x := by
  set α := √τ with hα
  have hα0 : 0 < α := Real.sqrt_pos.2 hτ
  have hh := oddInd_meas α
  have hK := oddInd_abs α
  set C := Real.exp (-(2*b*α + b^2*τ/2)) with hC
  have hC0 : 0 < C := Real.exp_pos _
  let v (k : ℕ) (y : ℝ) : ℝ := C * (Real.exp (b*y - b^2 * clock a k/2) *
    heat (oddInd α) (rest a n k) (y - b * clock a k))
  have hv0 : Real.exp (-(2*b*α + b^2*τ)) * (lineC * (x/α)) ≤ v 0 x := by
    have h1 : (rest a n 0 : ℝ) = τ := by rw [rest_coe a (Nat.zero_le n), hn, clock_zero, sub_zero]
    have h2 : rest a n 0 ≠ 0 := fun h => by rw [h] at h1; exact hτ.ne h1
    have h3 := heat_lower h2 hx (by rw [h1]; exact hx2)
    rw [h1] at h3
    simp only [v, clock_zero, mul_zero, sub_zero, zero_div]
    have h4 : 1 ≤ Real.exp (b*x) := Real.one_le_exp (mul_nonneg hb hx)
    have h5 : 0 ≤ lineC * (x/α) := mul_nonneg lineC_pos.le (div_nonneg hx hα0.le)
    refine mul_le_mul (Real.exp_le_exp.2 ?_) ?_ h5 hC0.le
    · have : 0 ≤ b^2*τ := by positivity
      linarith
    · exact h3.trans (le_mul_of_one_le_left (h5.trans h3) h4)
  refine hv0.trans (barrier (v := v) (fun k => ?_) (fun y => ?_) (fun k hk y hy => ?_)
    (fun k _ y => ?_) (fun k hk y _ => le_of_eq ?_) x)
  · split_ifs
    · exact (measurable_id.sub_const _) measurableSet_Icc
    · exact measurableSet_lt measurable_const measurable_id
  · -- at most one
    simp only [v, rest_self, heat_zero, hn]
    by_cases hy : y - b*τ ∈ Icc α (2*α)
    · have h1 := (abs_le.1 (hK (y - b*τ))).2
      have h2 : C * Real.exp (b*y - b^2*τ/2) ≤ 1 := by
        rw [hC, ← Real.exp_add]
        refine Real.exp_le_one_iff.2 ?_
        nlinarith [mul_le_mul_of_nonneg_left hy.2 hb]
      calc _ = C * Real.exp (b*y - b^2*τ/2) * oddInd α (y - b*τ) := by ring
        _ ≤ C * Real.exp (b*y - b^2*τ/2) * 1 := by gcongr
        _ ≤ 1 := by linarith
    · refine le_trans ?_ zero_le_one
      exact mul_nonpos_of_nonneg_of_nonpos hC0.le
        (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (oddInd_nonpos hy))
  · -- outside the sets
    refine mul_nonpos_of_nonneg_of_nonpos hC0.le
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_)
    split_ifs at hy with h
    · subst h
      rw [rest_self, heat_zero, hn]
      exact oddInd_nonpos hy
    · exact heat_nonpos hα0 _ (sub_nonpos.2 (not_lt.1 hy))
  · exact exp_heat_int hh hK _ _ _ _ _ _ _
  · -- the mean after one step
    simp only [v]
    rw [integral_const_mul]
    congr 1
    have e1 (z : ℝ) : Real.exp (b*(y + a k*z) - b^2*clock a (k+1)/2) *
        heat (oddInd α) (rest a n (k+1)) (y + a k*z - b*clock a (k+1)) =
        Real.exp (b*y - b^2*clock a (k+1)/2) * (Real.exp ((b*a k)*z) *
          heat (oddInd α) (rest a n (k+1)) (y + a k*z - b*clock a (k+1))) := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    simp only [e1]
    rw [integral_const_mul,
      tilt (b*a k) fun z => heat (oddInd α) (rest a n (k+1)) (y + a k*z - b*clock a (k+1)),
      ← mul_assoc, ← Real.exp_add]
    have e2 (z : ℝ) : y + a k*(z + b*a k) - b*clock a (k+1) = y - b*clock a k + a k*z := by
      rw [clock_succ]; ring
    simp only [e2]
    rw [heat_step hh hK, ← rest_step a hk, clock_succ]
    congr 2; ring

end OracleCount.MeshExcess
