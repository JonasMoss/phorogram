import Survey.Tails

/-! `Survey.heavy_tails` for the rate n^(9/10), and the axioms. The theorem gives the density, so there is nothing else
to check. Run with `lake env lean oracle/lean/Survey/TailsCheck.lean`. -/

open Survey Filter
open scoped Topology

example := heavy_tails (r := fun n => ((n:ℝ)+1)^(9/10:ℝ)) (fun n => by positivity) (by
  have h := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/10 by norm_num)).comp
    (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul 2
  rw [mul_zero] at h
  refine squeeze_zero' (.of_forall fun n => by positivity) ?_ h
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < (n:ℝ)+1 := by positivity
  simp only [Function.comp]
  rw [div_le_iff₀ (by linarith), show (9/10:ℝ) = -(1/10) + 1 by norm_num, Real.rpow_add h0, Real.rpow_one]
  have := Real.rpow_pos_of_pos h0 (-(1/10))
  nlinarith)

#print axioms heavy_tails
