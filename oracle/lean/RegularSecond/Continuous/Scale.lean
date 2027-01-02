module

public import RegularSecond.LineFormula.NodeDet
public import RegularSecond.LineGap.Interface

/-! # The two target scales for the continuous mesh -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous

variable {Ω : Set ℝ} {f v : ℝ → ℝ} {θ : ℝ}

/-- At log-moment order 2 the target includes the gap factor. -/
def target (θ : ℝ) (n : ℕ) : ℝ :=
  (n:ℝ)^(-(5/6):ℝ) / (if θ = 2 then √(log n) else 1)

/-- A common positive constant converts both targets into the usual scales. -/
theorem target_gap (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) :
    ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop, target 2 n = c * LineGap.gapScale v n ∧
      target (3/4) n = c * (√(lineCount v n)/n) := by
  have hA := LineH1.slope_pos hΩ hf
  let a := ((∫ x, v x ^ 2) / 6)^(1/3:ℝ)
  have ha : 0 < a := by unfold a;positivity
  refine ⟨(√a)⁻¹,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have e : lineCount v n = a * (n:ℝ)^(1/3:ℝ) := by
    rw [lineCount,mul_div_right_comm,mul_rpow (by positivity) (by positivity)]
  have e1 : √(lineCount v n) = √a * (n:ℝ)^(1/6:ℝ) := by
    rw [e,sqrt_mul ha.le,sqrt_eq_rpow ((n:ℝ)^(1/3:ℝ)),← rpow_mul hn'.le]
    norm_num
  have e2 : (n:ℝ)^(-(5/6):ℝ) = (n:ℝ)^(1/6:ℝ) / n := by
    rw [show (-(5/6):ℝ) = 1/6 - 1 by ring,rpow_sub hn',rpow_one]
  have hs : 0 < √a := by positivity
  constructor
  · rw [target,ite_eq_left rfl,LineGap.gapScale,e1,e2]
    field_simp
  · rw [target,ite_eq_right (by norm_num : (3/4:ℝ) ≠ 2),div_one,e1,e2]
    field_simp

theorem scales (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) (θ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, 0 < target θ n ∧ target 2 n ≤ target θ n ∧
      η * target θ n ≤ 1/200 * lineScale f v n := by
  obtain ⟨c,_,he⟩ := target_gap hΩ hf
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [he,hl.eventually_ge_atTop 1,eventually_gt_atTop 0,
    LineH1.err_small hΩ hf (η*c) (show (0:ℝ) < 1/200 by norm_num)]
      with n ⟨_,he⟩ h1 hn h2
  have h3 := one_le_sqrt.mpr h1
  have h4 : target 2 n ≤ target (3/4) n := by
    rw [target,target,ite_eq_left rfl,ite_eq_right (by norm_num : (3/4:ℝ) ≠ 2)]
    exact div_le_div_of_nonneg_left (by positivity) one_pos h3
  have hp : 0 < target θ n := by
    have : 0 < log (n:ℝ) := by linarith
    unfold target;split <;> positivity
  have h5 : target 2 n ≤ target θ n ∧ target θ n ≤ target (3/4) n := by
    by_cases h : θ = 2
    · rw [h];exact ⟨le_rfl,h4⟩
    · rw [show target θ n = target (3/4) n by
        rw [target,target,ite_eq_right h,ite_eq_right (by norm_num : (3/4:ℝ) ≠ 2)]]
      exact ⟨h4,le_rfl⟩
  exact ⟨hp,h5.1,(mul_le_mul_of_nonneg_left h5.2 hη.le).trans (by rw [he,← mul_assoc];exact h2)⟩

/-- Both moment orders suffice for the near comparison and the plain spline rule. -/
theorem weaker (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) (hθ : θ = 3/4 ∨ θ = 2)
    (hm : LogMoment f θ) : LogMoment f (1/4) ∧ LogMoment f (1/2) := by
  have hw := LineH1.weak hΩ hf
  have h {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ θ) : LogMoment f q := by
    have hmeas : Measurable fun x : ℝ => posLog |x| ^ q :=
      ((continuous_posLog.comp continuous_abs).measurable).pow_const q
    refine (hw.integrable.add hm).mono'
      (hmeas.aestronglyMeasurable.mul hw.integrable.aestronglyMeasurable)
      (.of_forall fun x => ?_)
    have hp : 0 ≤ posLog |x| := posLog_nonneg
    have hb : posLog |x| ^ q ≤ 1 + posLog |x| ^ θ := by
      rcases le_total 1 (posLog |x|) with h1 | h1
      · exact (rpow_le_rpow_of_exponent_le h1 hq').trans (le_add_of_nonneg_left zero_le_one)
      · exact (rpow_le_one hp h1 hq).trans (le_add_of_nonneg_right (rpow_nonneg hp _))
    rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg hp q) (hw.nonneg x))]
    simpa only [Pi.add_apply,add_mul,one_mul] using mul_le_mul_of_nonneg_right hb (hw.nonneg x)
  constructor <;> apply h <;> rcases hθ with he | he <;> linarith

end OracleCount.RegularSecond.Continuous
