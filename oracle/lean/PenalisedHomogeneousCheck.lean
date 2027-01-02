import Penalised.HomogeneousFloor

/-! Checks for the best width and price. Run with
`lake env lean oracle/lean/PenalisedHomogeneousCheck.lean`. -/
open OracleCount OracleCount.Penalised MeasureTheory Filter
open scoped Topology

/-- The linear density 1/2 + x satisfies the hypotheses. No width or price beats a positive bound. -/
example {c p : ℝ} (hc : 0 < c) (hp : 0 ≤ p) :
    bestUnitRisk * (∫ x in (0:ℝ)..1, (1/2+x)^(2/3:ℝ)) ≤ miseConstant density c p := by
  have hd : deriv density = fun _ => 1 :=
    funext fun x => ((hasDerivAt_id' x).const_add (1/2:ℝ)).deriv
  simpa [hd, density] using miseConstant_ge density_h1 hc hp

#check @miseConstant_ge
#check @bestMise_eq
#print axioms lossConstant_neg
#print axioms miseConstant_ge
#print axioms estimator_mise_ge
#print axioms bestMise_ge
#print axioms bestMise_eq
#print axioms square_best
#print axioms bestUnitRisk_pos
