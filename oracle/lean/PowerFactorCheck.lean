import HistogramAIC.PowerFactor

/-! Checks for the factor 2r. Run with `lake env lean oracle/lean/PowerFactorCheck.lean`. Near maximizers exist for every r > 1/2. The concrete case is r = 2. -/
open OracleCount.HistogramAIC.Linear MeasureTheory Filter
open scoped Topology

/-- The gain is the two-sided path from its value at 0, minus a|u|^r. The two halves are independent. -/
example (r a : ℝ) (p : Pair) (u : ℝ) : gainAt r a p u =
    (p.1 (max u 0) + p.2 (max (-u) 0)) - (p.1 (max 0 0) + p.2 (max (-0) 0)) - a * |u|^r := rfl

/-- Any power r > 1/2: near maximizers exist, and the factor is 2r. -/
theorem power_example {r : ℝ} (hr : 1/2 < r) : ∃ T : ℕ → Pair → ℝ, (∀ n : ℕ, NearMax r (1/((n:ℝ)+1)) (T n)) ∧
    Tendsto (fun n => (∫ p, (W p (T n p) - W p 0) ∂law) / ∫ p, |T n p|^r ∂law) atTop (𝓝 (2*r)) := by
  choose T hT using fun n : ℕ => exists_nearMax hr (show (0:ℝ) < 1/((n:ℝ)+1) by positivity)
  exact ⟨T, hT, (power_factor hr tendsto_one_div_add_atTop_nhds_zero_nat hT).2⟩

/-- For r = 2 the factor is four. -/
example : ∃ T : ℕ → Pair → ℝ, (∀ n : ℕ, NearMax 2 (1/((n:ℝ)+1)) (T n)) ∧
    Tendsto (fun n => (∫ p, (W p (T n p) - W p 0) ∂law) / ∫ p, |T n p|^(2:ℝ) ∂law) atTop (𝓝 4) := by
  have h := power_example (r := 2) (by norm_num)
  norm_num at h ⊢; exact h

/-- For r = 2 four times the price divides M by the cube root of four. -/
example : meanMax 2 4 = (4:ℝ)^(-(1/3):ℝ) * meanMax 2 1 := by
  rw [meanMax_scale (by norm_num) (by norm_num)]; norm_num

#print axioms meanMax_scale
#print axioms meanMax_pos
#print axioms gainMax_int
#print axioms exists_nearMax
#print axioms power_factor
#print axioms power_factor_exact
#print axioms power_example
