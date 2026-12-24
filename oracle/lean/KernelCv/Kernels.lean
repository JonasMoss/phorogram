module

public import KernelCv.Rule
public import KernelCv.Half
public import KernelPilot.Rule

/-! # Two kernels: the normal density and the hat

`gauss_symKernel` and `hat_symKernel` check the assumptions. With the normal density the rule is the
Gaussian kernel estimate with a cross-validated bandwidth. `gauss_cv_rule` states the result for it
without a kernel in the hypotheses. -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.KernelCv
open GeneralPilot LineRisk

/-- The normal density is a symmetric kernel. -/
theorem gauss_symKernel : SymKernel (gaussKernel 1) := by
  have h0 := gaussKernel_integrable one_pos
  refine ⟨(gaussKernel_continuous 1).measurable, gaussKernel_nonneg zero_le_one, fun u => ?_, ?_,
    gaussKernel_sq_integrable one_pos, ?_⟩
  · unfold gaussKernel; congr 3; ring
  · have h1 := integral_gaussianPDFReal_eq_one 0 (v := 1) one_ne_zero
    refine (integral_congr_ae (ae_of_all _ fun u => ?_)).trans h1
    simp only [gaussKernel_eq, div_one]
  · have h1 := integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (by norm_num)
      (s := 2) (by norm_num)
    refine (h1.div_const (√(2 * Real.pi))).congr (ae_of_all _ fun u => ?_)
    simp only [gaussKernel, div_one, one_mul, Real.rpow_two]
    rw [mul_div_assoc]
    congr 3; ring

/-- The estimate with the normal kernel is the Gaussian pilot. -/
theorem gauss_cvPilot (n : ℕ) (s : (Fin n → ℝ) → Fin (levels n)) (X : Fin n → ℝ) :
    cvPilot (scaled (gaussKernel 1)) n s X = gaussPilot (width (s X)) X := by
  funext x
  simp only [cvPilot, linPilot, gaussPilot, scaled]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gaussKernel_eq, gaussKernel_eq, div_one, div_one]

/-- The hat max(0, 1 - |u|). -/
def hatBump (u : ℝ) : ℝ := max 0 (1 - |u|)

theorem hatBump_cont : Continuous hatBump := by unfold hatBump; fun_prop

theorem hatBump_support : HasCompactSupport hatBump := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (-1:ℝ)) (b := 1)) fun u hu => ?_
  refine max_eq_left ?_
  by_contra h
  exact hu (abs_le.mp (by linarith [not_le.mp h]))

/-- The hat is a symmetric kernel. Its estimate is continuous and piecewise linear. -/
theorem hat_symKernel : SymKernel hatBump := by
  have hc : Continuous fun u => hatBump u ^ 2 := hatBump_cont.pow 2
  have hs : HasCompactSupport fun u => hatBump u ^ 2 :=
    hatBump_support.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
  refine ⟨hatBump_cont.measurable, fun u => le_max_left _ _, fun u => by simp [hatBump], ?_,
    hc.integrable_of_hasCompactSupport hs,
    ((continuous_pow 2).mul hatBump_cont).integrable_of_hasCompactSupport
      hatBump_support.mul_left⟩
  have h1 : ∫ u, hatBump u = ∫ u in (-1:ℝ)..1, hatBump u := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => max_eq_left ?_).symm
    by_contra h
    have h2 := abs_lt.mp (show |u| < 1 by linarith [not_le.mp h])
    exact hu ⟨h2.1, h2.2.le⟩
  have h2 : ∫ u in (-1:ℝ)..0, hatBump u = ∫ u in (-1:ℝ)..0, (1 + u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by norm_num)] at hu
    rw [hatBump, abs_of_nonpos hu.2, max_eq_right (by linarith [hu.1])]; ring
  have h3 : ∫ u in (0:ℝ)..1, hatBump u = ∫ u in (0:ℝ)..1, (1 - u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by norm_num)] at hu
    rw [hatBump, abs_of_nonneg hu.1, max_eq_right (by linarith [hu.2])]
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hatBump_cont.intervalIntegrable _ _) (hatBump_cont.intervalIntegrable _ _), h2, h3,
    intervalIntegral.integral_add (by simp) (by simp),
    intervalIntegral.integral_sub (by simp) (by simp)]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  norm_num

/-- **The Gaussian rule.** The bandwidth is 2^{-j}, 0 ≤ j ≤ log₂ n, chosen by least-squares
cross-validation. The histogram is fitted to the Gaussian kernel estimate from the same sample. For
every density in H¹(ℝ) it has the sharp risk. -/
theorem gauss_cv_rule {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ (s : ∀ n : ℕ, (Fin n → ℝ) → Fin (levels n)) (B : ∀ n : ℕ, (Fin n → ℝ) → Bins),
      (∀ n, CvSelect volume (scaled (gaussKernel 1)) n (s n)) ∧
      (∀ n X, LineNear (gaussPilot (width (s n X)) X) X (τ n) (B n X)) ∧
      ∀ f : ℝ → ℝ, LineH1 f →
        (∀ᶠ n in atTop, Integrable (fun X => lineLoss f X (B n X)) (sampleLaw n (tailLaw f))) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, lineLoss f X (B n X) ∂sampleLaw n (tailLaw f))
          atTop (𝓝 (lineLimit f)) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
          ∫ X, (lineLoss f X (B n X) - lineOracle f X) ∂sampleLaw n (tailLaw f)) atTop (𝓝 0) := by
  obtain ⟨s, B, hs, hB, h⟩ := line_cv_rule gauss_symKernel hτ0 hτ
  exact ⟨s, B, hs, fun n X => gauss_cvPilot n (s n) X ▸ hB n X, fun f hf => (h f hf).2⟩

end OracleCount.KernelCv
