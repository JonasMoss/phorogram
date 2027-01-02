module

public import TameRisk.Main

/-! # Densities with a pole

`pow a` is (1-a) x^(-a) on (0,1] and 0 elsewhere, for 0 < a < 1/2. It has one piece. Here J is finite for a < 1/4 and
infinite for a ≥ 1/4. No o-minimal structure is used. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TameRisk.Shape
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk RoughRisk SquareRisk

variable {a x : ℝ}

/-- **The example.** -/
def pow (a : ℝ) : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator fun x => (1-a) * x^(-a)

theorem pow_eq (hx : x ∈ Ioc (0:ℝ) 1) : pow a x = (1-a) * x^(-a) := indicator_of_mem hx _

theorem pow_sq (hx : x ∈ Ioc (0:ℝ) 1) : sq (pow a) x = (1-a)^2 * x^(-(2*a)) := by
  change pow a x ^ 2 = _
  rw [pow_eq hx, mul_pow, ← Real.rpow_mul_natCast hx.1.le]; congr 2; push_cast; ring

theorem pow_dens (h : a < 1/2) : L2Dens (pow a) where
  meas := ((measurable_id.pow_const _).const_mul _).indicator measurableSet_Ioc
  nonneg x := by
    refine indicator_nonneg (fun x (hx : x ∈ Ioc (0:ℝ) 1) => ?_) x
    exact mul_nonneg (by linarith) (Real.rpow_nonneg hx.1.le _)
  two := by
    refine (memLp_two_iff_integrable_sq (((measurable_id.pow_const _).const_mul _).indicator
      measurableSet_Ioc).aestronglyMeasurable).2 ?_
    have h1 : IntervalIntegrable (fun x : ℝ => (1-a)^2 * x^(-(2*a))) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h1).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using (pow_sq hx).symm
  mass := by
    rw [intervalIntegral.integral_congr_ae (g := fun x => (1-a) * x^(-a))
      (ae_of_all _ fun x hx => pow_eq (by rwa [uIoc_of_le zero_le_one] at hx)),
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
    rw [Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, neg_add_eq_sub, mul_one_div_cancel (by linarith)]

theorem pow_deriv (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (pow a) ((1-a) * (-a * x^(-a-1))) x :=
  ((Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).const_mul _).congr_of_eventuallyEq <|
    (isOpen_Ioo.eventually_mem hx).mono fun _ hy => pow_eq ⟨hy.1, hy.2.le⟩

theorem pow_sq_deriv (hx : x ∈ Ioo (0:ℝ) 1) :
    deriv (sq (pow a)) x = (1-a)^2 * (-(2*a) * x^(-(2*a)-1)) :=
  (((Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).const_mul _).congr_of_eventuallyEq <|
    (isOpen_Ioo.eventually_mem hx).mono fun _ hy => pow_sq ⟨hy.1, hy.2.le⟩).deriv

/-- **It has one piece.** -/
theorem pow_pieces (h : 0 < a) : Pieces (pow a) := by
  refine ⟨∅, fun l r hl _ hr _ => ?_⟩
  have hs : Ioo l r ⊆ Ioo 0 1 := Ioo_subset_Ioo hl hr
  refine ⟨fun x hx => (pow_deriv (hs hx)).differentiableAt.differentiableWithinAt,
    Or.inr fun x hx y hy hxy => ?_, Or.inl fun x hx y hy hxy => ?_⟩
  · rw [pow_sq ⟨(hs hx).1, (hs hx).2.le⟩, pow_sq ⟨(hs hy).1, (hs hy).2.le⟩]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hs hx).1 hxy (by linarith)) (sq_nonneg _)
  · rw [pow_sq_deriv (hs hx), pow_sq_deriv (hs hy)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_left
      (Real.rpow_le_rpow_of_nonpos (hs hx).1 hxy (by linarith)) (by linarith)) (sq_nonneg _)

theorem pow_rate (h0 : 0 < a) (h1 : a < 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    rate (pow a) x = (a * (1-a)^2)^(2/3:ℝ) * x^(-((4*a+2)/3)) := by
  have hx0 := hx.1
  have h2 : 0 < 1 - a := by linarith
  have e : pow a x * |deriv (pow a) x| = a * (1-a)^2 * x^(-(2*a)-1) := by
    rw [(pow_deriv hx).deriv, pow_eq ⟨hx.1, hx.2.le⟩, abs_mul, abs_of_pos h2, abs_mul, abs_neg,
      abs_of_pos h0, abs_of_pos (by positivity), show -(2*a)-1 = -a + (-a-1) by ring, Real.rpow_add hx0]
    ring
  rw [rate, e, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0.le]
  congr 2; ring

/-- **J is finite for a < 1/4 only.** -/
theorem pow_finite (h0 : 0 < a) (h1 : a < 1) : Integrable (rate (pow a)) unitVol ↔ a < 1/4 := by
  have h2 : (a * (1-a)^2)^(2/3:ℝ) ≠ 0 := by
    have : 0 < 1 - a := by linarith
    positivity
  change IntegrableOn _ _ _ ↔ _
  rw [integrableOn_Ioc_iff_integrableOn_Ioo,
    integrableOn_congr_fun (fun x hx => pow_rate h0 h1 hx) measurableSet_Ioo, IntegrableOn,
    integrable_const_mul_iff h2.isUnit]
  change IntegrableOn _ _ _ ↔ _
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff one_pos]
  constructor <;> intro h <;> linarith

/-- The integral J. -/
theorem pow_J (h0 : 0 < a) (h1 : a < 1/4) : J (pow a) = (a * (1-a)^2)^(2/3:ℝ) * (3/(1-4*a)) := by
  rw [J, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo fun x hx => pow_rate h0 (by linarith) hx,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), Real.one_rpow,
    Real.zero_rpow (by linarith), sub_zero, show -((4*a+2)/3)+1 = (1-4*a)/3 by ring, one_div_div]

/-- **The limits for a weak pole**, a < 1/4. -/
theorem pow_limits (hC : PiecesCheap) (hI : LowerInfinite) (hF : SquareFixed) (h0 : 0 < a) (h1 : a < 1/4) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss (pow a) X ∂GeneralPilot.sampleLaw (pow a) n) atTop
      (𝓝 (sharpC * ((a * (1-a)^2)^(2/3:ℝ) * (3/(1-4*a))))) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * fixedLoss (pow a) n) atTop
      (𝓝 (fixedC * ((a * (1-a)^2)^(2/3:ℝ) * (3/(1-4*a))))) := by
  rw [← pow_J h0 h1]
  exact (limits_of_pieces hC hI hF (pow_dens (by linarith)) (pow_pieces h0)).1
    ((pow_finite h0 (by linarith)).2 h1)

/-- **A strong pole**, 1/4 ≤ a < 1/2: all histograms lose the rate. -/
theorem pow_lost (hC : PiecesCheap) (hI : LowerInfinite) (hF : SquareFixed) (h0 : 1/4 ≤ a) (h1 : a < 1/2) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss (pow a) X ∂GeneralPilot.sampleLaw (pow a) n) atTop
      atTop ∧ Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * fixedLoss (pow a) n) atTop atTop :=
  (limits_of_pieces hC hI hF (pow_dens h1) (pow_pieces (by linarith))).2
    fun h => not_lt.2 h0 ((pow_finite (by linarith) (by linarith)).1 h)

/-- The density (4/5) x^(-1/5) has a finite J. -/
theorem fifth : L2Dens (pow (1/5)) ∧ Pieces (pow (1/5)) ∧ Integrable (rate (pow (1/5))) unitVol :=
  ⟨pow_dens (by norm_num), pow_pieces (by norm_num), (pow_finite (by norm_num) (by norm_num)).2 (by norm_num)⟩

/-- The density (7/10) x^(-3/10) has an infinite J. -/
theorem tenths : L2Dens (pow (3/10)) ∧ Pieces (pow (3/10)) ∧ ¬ Integrable (rate (pow (3/10))) unitVol :=
  ⟨pow_dens (by norm_num), pow_pieces (by norm_num), fun h =>
    absurd ((pow_finite (by norm_num) (by norm_num)).1 h) (by norm_num)⟩

end OracleCount.TameRisk.Shape
