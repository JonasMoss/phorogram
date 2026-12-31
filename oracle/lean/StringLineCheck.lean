import StringLine.Examples
import StringLine.Half

/-! Audit of the risk of the taut string on the line and on the half line. Run with
`lake env lean oracle/lean/StringLineCheck.lean`. -/

open MeasureTheory ProbabilityTheory Set Filter
open OracleCount OracleCount.StringLine OracleCount.TautString OracleCount.HalfRisk
open scoped Topology ENNReal

#print axioms string_line_exists
#print axioms string_line_risk
#print axioms string_line
#print axioms string_normal
#print axioms string_half_risk
#print axioms string_half
#print axioms string_exponential

/-- The standard normal density with radius n^(-1/2). The strings in the statement exist. -/
example : ∃ (B : (n : ℕ) → (Fin n → ℝ) → Bins) (v : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ),
    (∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂Measure.pi fun _ : Fin n => gaussianReal 0 1,
      IsStringOn X (1*(n:ℝ)^(-(1/2):ℝ)) (least X) (greatest X) (B n X) (v n X)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, (∫ x, (tautHist X (B n X) (v n X) x -
      gaussianPDFReal 0 1 x)^2) ∂Measure.pi fun _ : Fin n => gaussianReal 0 1) atTop
      (𝓝 (tautG * ∫ x, (gaussianPDFReal 0 1 x * |deriv (gaussianPDFReal 0 1) x|)^(2/3:ℝ))) := by
  obtain ⟨⟨B, v, h1⟩, h2⟩ := string_normal (μ := 0) one_ne_zero (root_radius one_pos)
  have h3 := h2 B v h1
  simp only [normal_sample one_ne_zero] at h1 h3
  exact ⟨B, v, h1, h3⟩

/-- On the half line the class contains the exponential density, and the strings exist. -/
example : ∃ (B : (n : ℕ) → (Fin n → ℝ) → Bins) (v : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ),
    ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂OracleCount.sampleLaw n (halfLaw fun x => Real.exp (-x)),
      IsStringOn X (1*(n:ℝ)^(-(1/2):ℝ)) 0 (greatest X) (B n X) (v n X) :=
  (string_half exp_half exp_pieces (root_radius one_pos)).1

/-- If f(0) = 0, the string between the least and the greatest observation is covered too. -/
example {f : ℝ → ℝ} (h : HalfH1 f) (hp : HalfPieces f) (h0 : f 0 = 0) {ε : ℕ → ℝ} (hε : Radius ε)
    (B : (n : ℕ) → (Fin n → ℝ) → Bins) (v : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ)
    (hB : ∀ᶠ n in atTop, ∀ᵐ X ∂lineSample (half f) n,
      IsStringOn X (ε n) (least X) (greatest X) (B n X) (v n X)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, (∫ x, (tautHist X (B n X) (v n X) x - half f x)^2) ∂lineSample (half f) n) atTop
      (𝓝 (tautG * ∫ x, (half f x * |deriv (half f) x|)^(2/3:ℝ))) :=
  (string_line (half_line h h0) (hp.line h) hε).2 B v hB
