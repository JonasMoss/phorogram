module

public import RegularSecond.Spline.Ident

/-! # Population part of the spline criterion -/

open OracleCount.GeneralPilot
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open Spline

/-- The deterministic score, up to terms constant in m and a correction of order 1/n. -/
def trend (f : ℝ → ℝ) (J n m : ℕ) : ℝ :=
  m / n + bias f (1 / m) 0 + 2 * cross f m (fun x => hatProj J f x - f x)

end OracleCount.RegularSecond.Counter
