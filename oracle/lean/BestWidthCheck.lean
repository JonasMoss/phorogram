import BestWidth

/-! Checks for the least constant over widths and prices. Run with
`lake env lean oracle/lean/BestWidthCheck.lean`. -/
open OracleCount OracleCount.BestWidth OracleCount.Penalised OracleCount.Penalised.Local
open MeasureTheory Filter

/-- The hypotheses of `bias_third` can be met: a best width and price exist, and so do exact fits. -/
example : ∃ δ p : ℝ, 0 < δ ∧ 0 ≤ p ∧ unitRisk δ p = bestUnitRisk ∧ ∃ l : ℕ → Path → List Bin,
    ∀ a < bestUnitRisk*δ/3, ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (a*n) ≤
      ∫⁻ W, ENNReal.ofReal (total (bias (δ^(3/2:ℝ))) (l n W)) ∂wiener := by
  obtain ⟨δ,p,h1,h2,h3⟩ := best_attained
  choose l hl he using fun n W => attained (δ^(3/2:ℝ)) p 0 n W
  exact ⟨δ,p,h1,h2,h3,l,fun a ha => bias_third h1 h2 h3 l
    (fun n => ae_of_all _ fun W => ⟨hl n W,(he n W).symm⟩) (by rw [h3]; linarith)⟩

/-- Hindsight over all exact fits, and over all fits within √L of the best score. The set of fits is not empty. -/
example : Tendsto (fun L => ∫⁻ W, ENNReal.ofReal |hindsight 0 L W-bestUnitRisk| ∂wiener) atTop (nhds 0) :=
  hindsight_l1 (s := fun _ => 0) (fun _ => le_rfl) (by simp)

example : Tendsto (fun L => ∫⁻ W, ENNReal.ofReal |hindsight √L L W-bestUnitRisk| ∂wiener) atTop (nhds 0) := by
  refine hindsight_l1 (s := fun L => √L) (fun L => Real.sqrt_nonneg L) ?_
  refine (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop : Tendsto (fun L => 1/√L) atTop (nhds 0)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [div_eq_div_iff (Real.sqrt_pos.mpr hL).ne' hL.ne',one_mul,Real.mul_self_sqrt hL.le]

example (W : Path) : ∃ l, Fitted 0 1 W l :=
  (exact_fit (d := 1) (p := 0) one_pos le_rfl le_rfl le_rfl W).imp fun _ h => h.1

#print axioms hindsight_limit
#print axioms hindsight_l1
#print axioms value_l1
#print axioms loss_continuous
#print axioms best_attained
#print axioms density_attained
#print axioms square_attained
#print axioms risk_identity
#print axioms risk_free
#print axioms bias_third
