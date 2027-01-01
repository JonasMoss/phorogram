import Survey.FlatPrice

/-! `Survey.flat_tree` and `Survey.flat_rate` at the pole (4/5) x^(-1/5), which has no bound, and the axioms. Run with
`lake env lean oracle/lean/Survey/FlatPriceCheck.lean`. -/

open Survey MeasureTheory Set
open OracleCount.SquareRisk (Facts.pole Facts.pole_dens Facts.pole_rough Facts.pole_eq)

theorem flatFifth : RoughOf (7/10) Facts.pole :=
  .of_qdens Facts.pole_dens ⟨350, (roughLE_iff Facts.pole_dens.memLp.integrable_sq).mp Facts.pole_rough⟩

/-- This pole is at least 4/5. -/
theorem fifth_ge {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : 4/5 ≤ Facts.pole x := by
  rw [Facts.pole_eq hx]
  have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hx.2 (show (-(1/5):ℝ) ≤ 0 by norm_num)
  linarith

/-- No logarithm is left at this pole. -/
example : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ FlatRule 2500 100 B ∧ ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    ∫ X, loss Facts.pole (hist X (B n X)) ∂samples Facts.pole n ≤ C * (1/n:ℝ)^(2/3:ℝ) := by
  obtain ⟨B, h1, h2, -, -, h5⟩ := flat_rate (lam := 2500) (K := 100) le_rfl le_rfl
  obtain ⟨C, hC⟩ := h5 (7/10) (by norm_num) (4/5) (by norm_num) (roughness (7/10) fun x => Facts.pole x ^ 2)
  exact ⟨B, h1, h2, C, hC _ flatFifth (fun x hx => fifth_ge hx) le_rfl⟩

/-- The first part also holds there. -/
example : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    ∫ X, loss (pole (1/5)) (hist X (B n X)) ∂samples (pole (1/5)) n ≤ C * (Real.log n / n)^(2/3:ℝ) := by
  obtain ⟨B, h1, -, -, h4, -⟩ := flat_rate (lam := 2500) (K := 100) le_rfl le_rfl
  exact ⟨B, h1, _, h4 _ (pole_two_thirds (by norm_num) (by norm_num))⟩

/-- The tree with the one cut at 1/2 is allowed in `flat_tree` with K = 100 from n = 160000 on. -/
example {n : ℕ} (hn : 160000 ≤ n) : CutTree n {(0,0)} ∧ ∀ i ∈ ({(0,0)} : Finset (ℕ × ℕ)),
    2 * 100 * Real.log n / n ≤ ∫ x in (dyad i).1..(dyad i).2, Facts.pole x := by
  have hn' : (160000:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [Finset.mem_singleton.mp hi]
    exact ⟨⟨by norm_num, Nat.one_le_pow _ _ (by omega)⟩, fun h => absurd rfl h⟩
  · rw [Finset.mem_singleton.mp hi]
    have e : ∫ x in (dyad (0,0)).1..(dyad (0,0)).2, Facts.pole x = 1 := by
      simpa [dyad] using Facts.pole_dens.mass
    rw [e, div_le_one hn0]
    have h1 := Real.log_le_rpow_div hn0.le (show (0:ℝ) < 1/2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have h2 : (400:ℝ) ≤ √n := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    have h3 : √(n:ℝ) * √n = n := Real.mul_self_sqrt hn0.le
    nlinarith

#print axioms Survey.flat_tree
#print axioms Survey.flat_rate
#print axioms OracleCount.PrunedTree.Flat.flat_bound
#print axioms OracleCount.PrunedTree.Flat.joint_square
#print axioms OracleCount.PrunedTree.Flat.rough_flat
#print axioms OracleCount.PrunedTree.Flat.power_flat
