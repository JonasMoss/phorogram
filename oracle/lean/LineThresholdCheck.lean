import LineThreshold

/-! Audit of the threshold on ℝ and [0,∞). Run with
`lake env lean oracle/lean/LineThresholdCheck.lean`. -/

open MeasureTheory ProbabilityTheory Set Filter
open OracleCount OracleCount.LineRisk OracleCount.HalfRisk OracleCount.LineThreshold
open scoped Topology

#print axioms line_not_enough
#print axioms line_enough
#print axioms line_threshold_iff
#print axioms half_not_enough
#print axioms half_enough
#print axioms half_threshold_iff

/-! The definitions. -/

variable {f : ℝ → ℝ} {K : ℕ → ℕ}

example (D : Set ℝ) : MonoTails D f ↔
    (∃ R, AntitoneOn f (D ∩ Ici R)) ∧ ∃ R, MonotoneOn f (D ∩ Iic R) :=
  ⟨fun h => ⟨h.right, h.left⟩, fun h => ⟨h.1, h.2⟩⟩

example (μ : Measure ℝ) (P : ∀ n : ℕ, (Fin n → ℝ) → Prop) :
    Likely μ P ↔ Tendsto (fun n => sampleLaw n μ {X | ¬ P n X}) atTop (𝓝 0) := Iff.rfl

/-! The statements. -/

example (h : LineH1 f) (l : ℝ) : ∃ η : ℝ, 0 < η ∧
    Likely (tailLaw f) fun n X => ∀ B : Bins, LineFit X B →
      (B.card : ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) → (1 + η) * lineOracle f X ≤ lineLoss f X B :=
  line_not_enough h l

example (h : LineH1 f) (ht : MonoTails univ f)
    (hK : Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    Likely (tailLaw f) fun n X => ∃ B : Bins, LineFit X B ∧ B.card ≤ K n ∧
      lineLoss f X B ≤ (1 + δ) * lineOracle f X :=
  line_enough h ht hK hδ

example (h : LineH1 f) (ht : MonoTails univ f) (K : ℕ → ℕ) :
    (∀ δ : ℝ, 0 < δ → Likely (tailLaw f) fun n X => ∃ B : Bins, LineFit X B ∧ B.card ≤ K n ∧
      lineLoss f X B ≤ (1 + δ) * lineOracle f X) ↔
    Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop :=
  line_threshold_iff h ht K

example (h : HalfH1 f) (l : ℝ) : ∃ η : ℝ, 0 < η ∧
    Likely (halfLaw f) fun n X => ∀ B : Bins, HalfFit X B →
      (B.card : ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) → (1 + η) * halfOracle f X ≤ halfLoss f X B :=
  half_not_enough h l

example (h : HalfH1 f) (ht : MonoTails (Ici 0) f)
    (hK : Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    Likely (halfLaw f) fun n X => ∃ B : Bins, HalfFit X B ∧ B.card ≤ K n ∧
      halfLoss f X B ≤ (1 + δ) * halfOracle f X :=
  half_enough h ht hK hδ

example (h : HalfH1 f) (ht : MonoTails (Ici 0) f) (K : ℕ → ℕ) :
    (∀ δ : ℝ, 0 < δ → Likely (halfLaw f) fun n X => ∃ B : Bins, HalfFit X B ∧ B.card ≤ K n ∧
      halfLoss f X B ≤ (1 + δ) * halfOracle f X) ↔
    Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop :=
  half_threshold_iff h ht K
