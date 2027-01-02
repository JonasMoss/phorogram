import BinNumber.Main

/-! # Axiom audit for Corollary 3 of oracle/entries/bin-number.md -/

open OracleCount OracleCount.BinNumber GeneralPilot MeasureTheory Set Filter
open scoped Topology

/-- The definitions, written out. -/
example {n k : ℕ} (c : Fin (k+1) → ℝ) (X : Fin n → ℝ) :
    FrequencyRule.score X (cutBins c) = (∫ x in (0:ℝ)..1, histogram X (cutBins c) x ^ 2) -
      2 * ((∑ i, histogram X (cutBins c) (X i)) / n) := rfl

example {n k : ℕ} (f : ℝ → ℝ) (c : Fin (k+1) → ℝ) (X : Fin n → ℝ) :
    histLoss f X (cutBins c) = ∫ x in (0:ℝ)..1, (histogram X (cutBins c) x - f x) ^ 2 := rfl

/-- All hypotheses hold together for f = 1/2 + x, w = (n+1)⁻⁵ and τ = 1/(n+1). -/
example : ∃ (w : ℕ → ℝ) (c : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (K : ∀ n, (Fin n → ℝ) → Numbers (w n)),
    Tendsto (fun n => (∫ X, listLoss (fun x => 1/2 + x) (c n) (K n X) X
        ∂sampleLaw (fun x => 1/2 + x) n) /
      ∫ X, hindsight (fun x => 1/2 + x) (c n) X ∂sampleLaw (fun x => 1/2 + x) n) atTop (𝓝 1) := by
  have hw (n : ℕ) : 0 < 1/((n:ℝ)+1)^5 ∧ 1/((n:ℝ)+1)^5 ≤ 1 := by
    refine ⟨by positivity, div_le_one_of_le₀ (one_le_pow₀ ?_) (by positivity)⟩
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨c, K, h1, h2, h3⟩ := exists_fits hw (τ := fun n => 1/((n:ℝ)+1)) fun n => by positivity
  exact ⟨_, c, K, (spline_count linear_example.1 linear_example.2 hw h1 h2 h3).2⟩

#check @spline_count
#check @list_attains

#print axioms spline_count
#print axioms exists_fits
#print axioms list_attains
#print axioms list_risk
#print axioms linear_example
#print axioms distance_eq
