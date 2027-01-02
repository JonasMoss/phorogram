module

public import SquareRisk.Facts.Pole

/-! # Check of the two theorems and the example -/

open OracleCount.SquareRisk

#check (squareSlope : SquareSlope)
#check (squareCheap : SquareCheap)
#check (Facts.pole_dens : QDens Facts.pole)
#check (Facts.pole_rough : OracleCount.RoughRisk.RoughLE (sq Facts.pole) (7/10) 350)
#print axioms squareSlope
#print axioms squareCheap
#print axioms Facts.pole_cheap
#print axioms Facts.pole_sloped
#print axioms Facts.pole_unbounded
