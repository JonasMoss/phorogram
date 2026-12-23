import LineRisk

/-! Audit of the theorems on the line. Run with `lake env lean oracle/lean/LineRiskCheck.lean`. -/

open MeasureTheory ProbabilityTheory Set Filter
open OracleCount OracleCount.LineRisk
open scoped Topology

#print axioms line_sharp_risk
#print axioms line_knots_uniform
#print axioms line_any_knots
#print axioms line_scale_knots
#print axioms gauss_pilot_sharp

/-! The statements, as fixed before the proofs. -/

variable {f : ℝ → ℝ}

example (h : LineH1 f) :
    Integrable (fun x => (f x * |deriv f x|)^(2/3:ℝ)) ∧ 0 < lineLimit f ∧
    (∀ n : ℕ, 1 ≤ n → Integrable (lineOracle f (n := n)) (sampleLaw n (tailLaw f))) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, lineOracle f X ∂sampleLaw n (tailLaw f)) atTop
      (𝓝 (lineLimit f)) :=
  line_sharp_risk h

example (h : LineH1 f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : LinePilotRisk f g)
    {A : ℝ} (hA : 0 < A) {d K τ : ℕ → ℝ} (hd0 : ∀ n, 0 ≤ d n) (hτ0 : ∀ n, 0 ≤ τ n)
    (hK : Tendsto K atTop atTop)
    (hd : Tendsto (fun n : ℕ => d n * (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0))
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ R : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ n X, 0 ≤ R n X) ∧
      (∀ᶠ n in atTop, Integrable (R n) (sampleLaw n (tailLaw f))) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, R n X ∂sampleLaw n (tailLaw f)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw n (tailLaw f), ∀ (S : Set ℝ) (B : Bins),
        LineFine S (d n) (K n) (A * (n:ℝ)^(-(1/3):ℝ)) → LineKnotFit (g n X) X S (τ n) B →
          lineLoss f X B ≤ lineOracle f X + R n X :=
  line_any_knots h hg hA hd0 hτ0 hK hd hτ

example (h : LineH1 f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : LinePilotRisk f g)
    {a s : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hs : ∀ η : ENNReal, 0 < η → ∃ Λ : ℝ, 0 < Λ ∧ ∀ᶠ n in atTop, sampleLaw n (tailLaw f)
      {X | ¬(|a n X| ≤ Λ ∧ Λ⁻¹ ≤ s n X ∧ s n X ≤ Λ)} ≤ η)
    {ε M τ : ℕ → ℝ} (hε0 : ∀ n, 0 < ε n) (hτ0 : ∀ n, 0 ≤ τ n) (hM : Tendsto M atTop atTop)
    (hε : Tendsto (fun n : ℕ => ε n * (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0))
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => sampleLaw n (tailLaw f) {X | ∃ B : Bins, LineKnotFit (g n X) X
      (scaleKnots (a n X) (s n X) (ε n) (M n) ((n:ℝ)^(-(1/3):ℝ))) (τ n) B ∧
        lineOracle f X + δ * (n:ℝ)^(-(2/3):ℝ) < lineLoss f X B}) atTop (𝓝 0) :=
  line_scale_knots h hg hs hε0 hτ0 hM hε hτ hδ
