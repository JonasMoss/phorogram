import NearZero

/-! Checks for fits that merge bins near a zero of the density. Run with
`lake env lean oracle/lean/NearZeroCheck.lean`. -/
open OracleCount OracleCount.Penalised OracleCount.NearZero Filter
open scoped Topology

/-- Fitting power 3, width n^(-1/3) and price 2. -/
example : ∃ m : ℕ, H1Density (fun x => (m+1)*x^m) ∧ ∃ fit : ∀ n : ℕ, (Fin n → ℝ) → Bins,
    (∀ᶠ n : ℕ in atTop, Coded (fit n) ∧
      ∀ X, NearMax ((n:ℝ)^(-(1/3):ℝ)) 1 (Extreme.Fast.criterion 3 2 X) (fit n X)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*mise (fun x => (m+1)*x^m) (fit n)) atTop atTop := by
  obtain ⟨m,h1,h2⟩ := one_unit_fails (α := 3) (by norm_num)
  refine ⟨m,h1,h2 2 1 (fun n => (n:ℝ)^(-(1/3):ℝ)) zero_le_two one_pos (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← Real.rpow_add (by exact_mod_cast hn)]; norm_num

#check @one_unit_fails
#print axioms one_unit_fails
