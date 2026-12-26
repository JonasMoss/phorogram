module
public import Penalised.Estimator
import Mathlib.Tactic

/-! Transfer from a probability bound to a bound on the mean, using a
second moment envelope for the full loss. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem mean_close {M L ε : ℝ} (hm : 0 ≤ M) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {Y Z : Ω → ℝ}, RiskBounds μ Z M M → Measurable Y →
      (∀ x, 0 ≤ Y x ∧ Y x ≤ Z x) → μ.real {x | ε/2 < |Y x - L|} ≤ η →
      |(∫ x, Y x ∂μ) - L| ≤ ε := by
  let R := (M+L^2+1)/(ε/4)
  have hr : 0 < R := by unfold R; positivity
  have hR : (M+L^2)/R ≤ ε/4 := by
    rw [div_le_iff₀ hr,mul_comm (ε/4)]
    unfold R
    rw [div_mul_cancel₀ _ (by positivity)]
    linarith
  refine ⟨ε/4/R,by positivity,?_⟩
  intro Ω _ μ _ Y Z hZ hY hy hbad
  let s := {x | ε/2 < |Y x - L|}
  have hs : MeasurableSet s :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hY.sub_const L))
  have hi : Integrable (s.indicator fun _ => R) μ := (integrable_const _).indicator hs
  have hj : Integrable (fun x => Z x^2 + L^2) μ := hZ.int_sq.add (integrable_const _)
  have hY' : Integrable Y μ := hZ.int.mono' hY.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (hy x).1).le.trans (hy x).2)
  have heq : (∫ x, Y x - L ∂μ) = (∫ x, Y x ∂μ) - L := by
    rw [integral_sub hY' (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [← heq]
  apply (abs_integral_le_integral_abs).trans
  have hi' : Integrable (fun x => ε/2 + s.indicator (fun _ => R) x) μ :=
    (integrable_const _).add hi
  have hk := integral_mono ((hY'.sub (integrable_const L)).abs) (hi'.add (hj.div_const R))
  simp only [Pi.add_apply, Pi.sub_apply] at hk
  refine (hk ?_).trans ?_
  · intro x
    simp only [Pi.add_apply]
    have hn : 0 ≤ (Z x^2 + L^2)/R := by positivity
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      have hd : |Y x - L| ≤ R + (Z x^2 + L^2)/R := by
        rw [← sub_le_iff_le_add',le_div_iff₀ hr]
        nlinarith [sq_abs (Y x - L),sq_nonneg (Y x + L),sq_nonneg (|Y x - L|-R),
          pow_le_pow_left₀ (hy x).1 (hy x).2 2]
      linarith
    · rw [indicator_of_notMem hx]
      have he' : |Y x - L| ≤ ε/2 := le_of_not_gt hx
      linarith
  · rw [integral_add hi' (hj.div_const R),integral_add (integrable_const _) hi,
      integral_indicator_const _ hs,integral_const,integral_div,integral_add hZ.int_sq (integrable_const _),
      integral_const,probReal_univ,one_smul,one_smul,smul_eq_mul]
    have h₁ : μ.real s * R ≤ ε/4 := (le_div_iff₀ hr).mp hbad
    have h₂ := div_le_div_of_nonneg_right (add_le_add_left hZ.second (L^2)) hr.le
    linarith

end OracleCount.Penalised.Local
