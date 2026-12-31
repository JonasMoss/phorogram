import NearZero

/-! Checks for fits that merge bins near a zero of the density. Run with
`lake env lean oracle/lean/NearZeroCheck.lean`. -/
open OracleCount OracleCount.Penalised OracleCount.NearZero Filter
open scoped Topology

/-- The density 2x, fitting power 3, width n^(-1/3) and price 2. -/
example : H1Density (fun x => 2*x) ∧ ∃ fit : ∀ n : ℕ, (Fin n → ℝ) → Bins,
    (∀ᶠ n : ℕ in atTop, Coded (fit n) ∧
      ∀ X, NearMax ((n:ℝ)^(-(1/3):ℝ)) 1 (Extreme.Fast.criterion 3 2 X) (fit n X)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*mise (fun x => 2*x) (fit n)) atTop atTop := by
  have e : (fun x : ℝ => ((1:ℕ)+1:ℝ)*x^1) = fun x => 2*x := by ext x; norm_num
  rw [← e]
  refine ⟨powDens_h1 1,one_unit_fails (α := 3) (c := 1) (by norm_num) (by norm_num) zero_le_two one_pos
    (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← Real.rpow_add (by exact_mod_cast hn)]; norm_num

#check @powDens_h1
#check @one_unit_fails
#print axioms one_unit_fails
