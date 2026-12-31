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

/-- The same for the strict bound `bias_strict`. -/
example : ∃ δ p a : ℝ, 0 < δ ∧ 0 ≤ p ∧ unitRisk δ p = bestUnitRisk ∧ bestUnitRisk*δ/3 < a ∧ ∃ l : ℕ → Path → List Bin,
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (a*n) ≤
      ∫⁻ W, ENNReal.ofReal (total (bias (δ^(3/2:ℝ))) (l n W)) ∂wiener := by
  obtain ⟨δ,p,h1,h2,h3⟩ := best_attained
  obtain ⟨a,ha,h⟩ := bias_strict h1 h2 h3
  choose l hl he using fun n W => attained (δ^(3/2:ℝ)) p 0 n W
  exact ⟨δ,p,a,h1,h2,h3,by rw [← h3]; linarith,l,h l fun n => ae_of_all _ fun W => ⟨hl n W,(he n W).symm⟩⟩

/-- Width one at price zero, and a positive rate of decrease at price two. -/
example : bestScore 1 0 < 3*unitRisk 1 0 := by simpa using score_lt_risk one_pos (le_refl (0:ℝ))

/-- Width one at price two: both derivatives exist, and exact fits have the stated number of bins. -/
example : HasDerivAt (fun d => bestScore d 2) ((bestScore 1 2-3*unitRisk 1 2+3*(2*binRate 1 2))/(2*1)) 1 ∧
    HasDerivAt (bestScore 1) (-binRate 1 2) 2 ∧ ∃ l : ℕ → Path → List Bin,
      (∀ n : ℕ, ∀ W, Tiles 0 n (l n W) ∧ total (cost W (1^(3/2:ℝ)) 2 0) (l n W) = value (1^(3/2:ℝ)) 2 0 n W) ∧
      Tendsto (fun n : ℕ => (∫ W, ((l n W).length:ℝ) ∂wiener)/(n*1)) atTop (nhds (binRate 1 2)) := by
  choose l hl he using fun n W => attained (1^(3/2:ℝ)) 2 0 n W
  exact ⟨width_deriv one_pos zero_le_two,price_deriv 1 two_pos,l,fun n W => ⟨hl n W,(he n W).symm⟩,
    binRate_limit 1 two_pos l fun n => ae_of_all _ fun W => ⟨hl n W,(he n W).symm⟩⟩

/-- At a best width and price the score and the bins bound the least loss from below. -/
example : ∃ δ p : ℝ, 0 < δ ∧ 0 ≤ p ∧ unitRisk δ p = bestUnitRisk ∧
    bestScore δ p+3*(p*binRate δ p) < 3*bestUnitRisk := by
  obtain ⟨δ,p,h1,h2,h3⟩ := best_attained
  exact ⟨δ,p,h1,h2,h3,h3 ▸ score_lt_risk h1 h2⟩

example : ∃ c > 0, ∀ᶠ h in nhdsWithin (0:ℝ) (Set.Ioi 0), c*h ≤ bestScore 1 2-bestScore ((1+h)*1) 2 :=
  width_gain one_pos zero_le_two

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
#print axioms width_gain
#print axioms width_deriv_neg
#check @width_deriv
#check @width_deriv_continuous
#check @price_deriv
#check @binRate_continuous
#check @binRate_limit
#check @score_lt_risk
#print axioms width_deriv
#print axioms width_deriv_continuous
#print axioms price_deriv
#print axioms binRate_continuous
#print axioms binRate_limit
#print axioms score_lt_risk
#print axioms gap_mass
#print axioms bias_strict
