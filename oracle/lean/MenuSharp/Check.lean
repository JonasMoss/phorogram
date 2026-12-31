import MenuSharp.Main
import BinNumber.Main

/-! # Axiom audit for the bound for every menu, and an example -/

open OracleCount OracleCount.MenuSharp OracleCount.SharpRisk OracleCount.ScoreWeight
open MeasureTheory Set Filter

/-- J is positive for f = 1/2 + x, so the term of order 1/√l is positive. -/
theorem linear_score : 0 < scoreJ (fun x => 1/2 + x) := by
  unfold scoreJ
  have hd (x : ℝ) : deriv (fun x : ℝ => 1/2 + x) x = 1 := by simp
  simp only [hd, abs_one, Real.one_rpow, mul_one]
  have hc : Continuous fun x : ℝ => (1/2 + x)^(1/3:ℝ) :=
    (continuous_const.add continuous_id).rpow_const fun _ => Or.inr (by norm_num)
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
    (fun x hx => Real.rpow_pos_of_pos (by linarith [hx.1]) _) one_pos

/-- All hypotheses hold for f = 1/2 + x. The excess over free cuts is at least
lawC·J^(3/2)/√l, up to ε/√l, and lawC·J^(3/2) > 0. -/
example : 0 < PhiFinite.lawC * (scoreJ fun x => 1/2 + x)^(3/2:ℝ) ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ l : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ M : Finset ℝ, (M : Set ℝ) ⊆ Icc 0 1 →
      (M.card : ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) →
      freeConst (fun x => 1/2 + x) +
          (PhiFinite.lawC * (scoreJ fun x => 1/2 + x)^(3/2:ℝ) - ε)/√l ≤
        (n:ℝ)^(2/3:ℝ) * ∫ X, knotLoss (fun x => 1/2 + x) X (M ∪ {0,1})
          ∂GeneralPilot.sampleLaw (fun x => 1/2 + x) n :=
  ⟨mul_pos PhiFinite.lawC_pos (Real.rpow_pos_of_pos linear_score _),
    fun _ hε => menu_sharp BinNumber.linear_example.1 hε⟩

#check @menu_sharp
#check @menu_gap
#print axioms menu_sharp
#print axioms menu_gap
#print axioms menu_mean
#print axioms linear_score
