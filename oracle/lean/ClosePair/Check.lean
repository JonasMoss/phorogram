import ClosePair.Main

/-! # Axiom audit for the least width where the perfect correction fails

Section 2 of oracle/entries/bin-number.md. -/

open OracleCount OracleCount.ClosePair FactorFour GeneralPilot MeasureTheory Set

/-- The definitions, written out. -/
example (x : ℝ) : line x = 1/2 + x := rfl
example {n : ℕ} (f g : ℝ → ℝ) (X : Fin n → ℝ) :
    loss f g = (∫ x in (0:ℝ)..1, (g x - f x)^2) ∧
    score X g = (∫ x in (0:ℝ)..1, g x^2) - 2 * ((∑ i, g (X i)) / n) := ⟨rfl, rfl⟩

/-- All hypotheses hold together, for every n ≥ 200, with w = 1/(1000 n²) and tolerance 1/n. -/
example {n : ℕ} (hn : 200 ≤ n) :
    ∃ (T : ∀ k, (Fin n → ℝ) → Fin (k+1) → ℝ) (K : (Fin n → ℝ) → ℕ),
      (∀ k ∈ counts (1/(1000*(n:ℝ)^2)), Fits (1/(1000*(n:ℝ)^2)) (1/n) (T k)) ∧
      PerfectChoice line (1/(1000*(n:ℝ)^2)) T K ∧
      20 * ∫ X, hindsight line (1/(1000*(n:ℝ)^2)) T X ∂sampleLaw line n ≤
        ∫ X, loss line (fitted X (T (K X) X)) ∂sampleLaw line n := by
  have hn' : (200:ℝ) ≤ n := by exact_mod_cast hn
  have hw : 0 < 1/(1000*(n:ℝ)^2) := by positivity
  obtain ⟨T, K, hT, hK⟩ := exists_perfect line n hw
    (div_le_one_of_le₀ (by nlinarith) (by positivity)) (show (0:ℝ) < 1/n by positivity)
  exact ⟨T, K, hT, hK, factor_twenty hn hw le_rfl le_rfl hT hK⟩

#check @perfect_fails
#check @factor_twenty

#print axioms perfect_fails
#print axioms factor_twenty
#print axioms exists_perfect
