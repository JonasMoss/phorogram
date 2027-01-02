import Greedy.SafeRate

/-! # Axiom audit for the safe start in section 1 of oracle/entries/greedy.md -/

open GreedySafe GreedyStuck OracleCount OracleCount.GeneralPilot OracleCount.FrequencyRule MeasureTheory Set

/-- The loss at the start is the loss of the usual histogram with k equal bins. -/
example {f : ℝ → ℝ} (h : H1Density f) {n : ℕ} (X : Fin n → ℝ) {k : ℕ} (hk : 0 < k) :
    loss f (cutAt X 0) (evenStart X k) (cutAt X 1) =
      ∫ x in (0:ℝ)..1, (histogram X (evenBins k) x - f x) ^ 2 := even_loss h X hk

/-- The hypotheses hold for f = 1/2 + x: it is in the class, it is not uniform, and for every
n ≥ 1 there is a best number of equal bins. -/
example : H1Density (fun x => 1/2 + x) ∧ (∃ x ∈ Icc (0:ℝ) 1, 1/2 + x ≠ 1) ∧
    ∀ n : ℕ, 0 < n → ∃ k, BestEven (fun x => 1/2 + x) n k := by
  have hs : ContDiff ℝ 1 fun x : ℝ => 1/2 + x := by fun_prop
  have h : H1Density (fun x => 1/2 + x) := by
    refine ⟨hs.contDiffOn.absolutelyContinuousOnInterval, ?_, fun x hx => by linarith [hx.1], ?_⟩
    · exact ((hs.continuous_deriv le_rfl).pow 2).intervalIntegrable _ _
    · rw [intervalIntegral.integral_add (by simp) (by simp)]; norm_num
  exact ⟨h, ⟨0, by simp, by norm_num⟩, fun n hn => exists_bestEven h hn⟩

#check @safe_start
#check @safe_rate

#print axioms Splitting.tendsto
#print axioms safe_start
#print axioms safe_rate
#print axioms exists_bestEven
#print axioms oracle_le
