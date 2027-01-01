import Survey.FlatPieces

/-! `Survey.birthdays` for two observations, and the axioms. The uniform density is the concrete density.
Run with `lake env lean oracle/lean/Survey/FlatPiecesCheck.lean`. -/

open Survey

/-- The uniform density is a density in the sense of Basic.lean. -/
example : Density uniform where
  nonneg := fun _ _ => zero_le_one
  mass := by simp [uniform]
  smooth := (LipschitzWith.const (1:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  slope := by simp [show deriv uniform = 0 from funext fun x => deriv_const x 1]

/-- With two observations the finest best partition has two bins with probability 1/2. -/
example : (samples uniform 2).real {X | ∃ B, Finest uniform X B ∧ B.card = 2} = 1/2 := by
  rw [(birthdays two_pos).2 2 one_le_two le_rfl]
  norm_num [Nat.descFactorial]

#print axioms flat_best
#print axioms birthdays
#print axioms flat_numbers
