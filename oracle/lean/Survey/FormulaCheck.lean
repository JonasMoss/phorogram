import Survey.Formula

/-! The hypotheses of `Survey.Formula` hold for f = ½ + x, and the axioms. Run with
`lake env lean oracle/lean/Survey/FormulaCheck.lean`. -/

open MeasureTheory Set Filter Survey

private theorem line_pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < line x := fun x hx => by unfold line; linarith [hx.1]

private theorem line_deriv (x : ℝ) : deriv line x = 1 := by
  unfold line; simp

/-- Bins fixed before the data, s n^(1/3) per unit of x, cost a²/(12 s²) + b s. In natural lengths this is the
curve ψ(r) = r + 1/(12 r²). With s = 1 the cost of ½ + x is its value there. -/
example : ∫ x in Icc (0:ℝ) 1, (|deriv line x|^2/(12*1^2) + line x*1) =
    (∫ x in Icc (0:ℝ) 1 ∩ {x | deriv line x ≠ 0}, perUnit (deriv line x) (line x) * line x *
      (1 / perUnit (deriv line x) (line x) + 1/(12*(1 / perUnit (deriv line x) (line x))^2))) +
    ∫ x in Icc (0:ℝ) 1 ∩ {x | deriv line x = 0}, ((0:ℝ)^2/(12*1^2) + line x*1) :=
  one_formula (c := fun a b s => a^2/(12*s^2) + b*s) (ψ := fun r => r + 1/(12*r^2)) (s := fun _ => 1)
    line_density (by
      intro a b s ha hb hs
      have hu : 0 < perUnit a b := by unfold perUnit; positivity
      have e : (perUnit a b)^3 * b = a^2 := by
        rw [perUnit, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
        field_simp
      rw [← e]; field_simp; ring)
    (ae_of_all _ fun _ => one_pos) (by
      simp only [line_deriv]
      exact (by unfold line; fun_prop : Continuous fun x => |(1:ℝ)|^2/(12*1^2) + line x*1).continuousOn.integrableOn_Icc)

/-- The weights 1 and 1/f. -/
example := weighted_loss line_density (v := fun _ => 1) continuousOn_const fun _ _ => one_pos
example := weighted_loss line_density (v := fun x => 1/line x)
  (continuousOn_const.div ((by unfold line; fun_prop : Continuous line).continuousOn) fun x hx => (line_pos x hx).ne')
  fun x hx => one_div_pos.mpr (line_pos x hx)

#print axioms Survey.one_formula
#print axioms weighted_loss
