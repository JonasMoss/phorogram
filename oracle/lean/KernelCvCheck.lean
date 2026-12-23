import KernelCv

/-! Audit of the rule on the line and of the pilot on the half-line. Run with
`lake env lean oracle/lean/KernelCvCheck.lean`. -/

open MeasureTheory Set Filter
open OracleCount OracleCount.LineRisk OracleCount.KernelCv
open scoped Topology

#print axioms cv_setup
#print axioms bias_small
#print axioms cv_rate
#print axioms line_cv_pilot
#print axioms pilot_rule
#print axioms line_cv_fits
#print axioms line_cv_rule
#print axioms gauss_cv_rule
#print axioms half_cv_pilot
#print axioms half_cv_exists
#print axioms hat_symKernel

/-! The three results, stated in full. -/

variable {k f : ℝ → ℝ}

example (hk : SymKernel k) (h : LineH1 f)
    {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (levels n)} (hs : ∀ n, CvSelect volume (scaled k) n (s n)) :
    LinePilotRisk f fun n => cvPilot (scaled k) n (s n) :=
  line_cv_pilot hk h hs

example (hk : SymKernel k) {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ (s : ∀ n : ℕ, (Fin n → ℝ) → Fin (levels n)) (B : ∀ n : ℕ, (Fin n → ℝ) → Bins),
      (∀ n, CvSelect volume (scaled k) n (s n)) ∧
      (∀ n X, LineNear (cvPilot (scaled k) n (s n) X) X (τ n) (B n X)) ∧
      ∀ f : ℝ → ℝ, LineH1 f →
        (∀ n, Measurable fun X => lineLoss f X (B n X)) ∧
        (∀ᶠ n in atTop, Integrable (fun X => lineLoss f X (B n X)) (sampleLaw n (tailLaw f))) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, lineLoss f X (B n X) ∂sampleLaw n (tailLaw f))
          atTop (𝓝 (lineLimit f)) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
          ∫ X, (lineLoss f X (B n X) - lineOracle f X) ∂sampleLaw n (tailLaw f)) atTop (𝓝 0) :=
  line_cv_rule hk hτ0 hτ

example (hk : SymKernel k) (h : HalfH1 f)
    {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (levels n)}
    (hs : ∀ n, CvSelect halfVol (reflected k) n (s n)) :
    HalfPilotRisk f fun n => cvPilot (reflected k) n (s n) :=
  half_cv_pilot hk h hs

/-- The score minimum is over the candidates 1, 1/2, …, 2^{-⌊log₂ n⌋}, and one exists. -/
example (n : ℕ) (hk : SymKernel k) : ∃ s, CvSelect volume (scaled k) n s :=
  exists_cvSelect volume (scaled_joint hk) n

/-- The class on the half-line contains a density with f(0) = 1: the exponential. -/
theorem exp_half : HalfH1 fun x => Real.exp (-x) := by
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-x) ^ 2) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).congr_fun (fun x _ => ?_)
      measurableSet_Ioi
    simp only
    rw [← Real.exp_natCast_mul]
    congr 1; push_cast; ring
  have hs : ContDiff ℝ 1 fun x : ℝ => Real.exp (-x) := by fun_prop
  have hd (x : ℝ) : deriv (fun x : ℝ => Real.exp (-x)) x = -Real.exp (-x) := by
    have := ((hasDerivAt_id x).neg.exp).deriv
    simpa using this
  refine ⟨fun x _ => (Real.exp_pos _).le, fun b _ =>
    hs.contDiffOn.absolutelyContinuousOnInterval, ?_, hi, ?_⟩
  · rw [integral_Ici_eq_integral_Ioi]; exact integral_exp_neg_Ioi_zero
  · simpa only [hd, neg_sq] using hi

/-- The rule with the hat kernel on that density. -/
example : ∃ s : ∀ n : ℕ, (Fin n → ℝ) → Fin (levels n),
    HalfPilotRisk (fun x => Real.exp (-x)) fun n => cvPilot (reflected hatBump) n (s n) :=
  let ⟨s, _, h⟩ := half_cv_exists hat_symKernel
  ⟨s, h _ exp_half⟩
