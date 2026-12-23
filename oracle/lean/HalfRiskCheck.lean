import HalfRisk

/-! Audit of the theorems on the half-line. Run with
`lake env lean oracle/lean/HalfRiskCheck.lean`. -/

open MeasureTheory ProbabilityTheory Set Filter
open OracleCount OracleCount.GeneralPilot OracleCount.LineRisk OracleCount.HalfRisk
open OracleCount.KernelCv hiding HalfH1 halfLaw HalfPilotRisk
open scoped Topology

#print axioms half_sharp_risk
#print axioms half_any_knots
#print axioms half_pilot_risk
#print axioms half_cv_rule

/-! The statements. -/

variable {f k : ℝ → ℝ}

example (h : HalfH1 f) :
    IntegrableOn (fun x => (f x * |deriv f x|)^(2/3:ℝ)) (Ici 0) ∧ 0 < halfLimit f ∧
    (∀ n : ℕ, Integrable (halfOracle f (n := n)) (sampleLaw n (halfLaw f))) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, halfOracle f X ∂sampleLaw n (halfLaw f)) atTop
      (𝓝 (halfLimit f)) :=
  half_sharp_risk h

example (h : HalfH1 f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : HalfPilotRisk f g)
    {A : ℝ} (hA : 0 < A) {d K τ : ℕ → ℝ} (hd0 : ∀ n, 0 ≤ d n) (hτ0 : ∀ n, 0 ≤ τ n)
    (hK : Tendsto K atTop atTop)
    (hd : Tendsto (fun n : ℕ => d n * (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0))
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ R : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ n X, 0 ≤ R n X) ∧
      (∀ᶠ n in atTop, Integrable (R n) (sampleLaw n (halfLaw f))) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, R n X ∂sampleLaw n (halfLaw f)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw n (halfLaw f), ∀ (S : Set ℝ) (B : Bins),
        HalfFine S (d n) (K n) (A * (n:ℝ)^(-(1/3):ℝ)) → HalfKnotFit (g n X) X S (τ n) B →
          halfLoss f X B ≤ halfOracle f X + R n X :=
  half_any_knots h hg hA hd0 hτ0 hK hd hτ

example (h : HalfH1 f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : HalfPilotRisk f g)
    {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hB : ∀ n, ∀ᵐ X ∂sampleLaw n (halfLaw f), HalfKnotFit (g n X) X univ (τ n) (B n X))
    (hm : ∀ n, AEStronglyMeasurable (fun X => halfLoss f X (B n X)) (sampleLaw n (halfLaw f))) :
    (∀ᶠ n in atTop, Integrable (fun X => halfLoss f X (B n X)) (sampleLaw n (halfLaw f))) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, halfLoss f X (B n X) ∂sampleLaw n (halfLaw f))
      atTop (𝓝 (halfLimit f)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, (halfLoss f X (B n X) - halfOracle f X) ∂sampleLaw n (halfLaw f)) atTop (𝓝 0) :=
  half_pilot_risk h hg hτ0 hτ hB hm

example (hk : SymKernel k) {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ (s : ∀ n : ℕ, (Fin n → ℝ) → Fin (levels n)) (B : ∀ n : ℕ, (Fin n → ℝ) → Bins),
      (∀ n, CvSelect halfVol (reflected k) n (s n)) ∧
      (∀ n X, ∀ e ∈ B n X, 0 ≤ e.1) ∧
      (∀ n X, (∀ i, 0 ≤ X i) →
        HalfKnotFit (cvPilot (reflected k) n (s n) X) X univ (τ n) (B n X)) ∧
      ∀ f : ℝ → ℝ, HalfH1 f →
        (∀ n, Measurable fun X => halfLoss f X (B n X)) ∧
        (∀ᶠ n in atTop, Integrable (fun X => halfLoss f X (B n X)) (sampleLaw n (halfLaw f))) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, halfLoss f X (B n X) ∂sampleLaw n (halfLaw f))
          atTop (𝓝 (halfLimit f)) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
          ∫ X, (halfLoss f X (B n X) - halfOracle f X) ∂sampleLaw n (halfLaw f)) atTop (𝓝 0) :=
  half_cv_rule hk hτ0 hτ
