import RandomCuts.Wave

/-! # Check: the wave of the midpoint rule

The statement has no hypotheses. The first line below shows what `midCost` is. -/

open OracleCount OracleCount.RandomCuts MeasureTheory
open Penalised.Local (Path wiener)

example (l : ℝ) : midCost l = ∫ W : Path, final W (fun _ (_ : Fin 1) => 1/2) 0 l ∂wiener := rfl

#check @midpoint_wave
#check @midpoint_no_limit
#print axioms midpoint_wave
#print axioms midpoint_no_limit
