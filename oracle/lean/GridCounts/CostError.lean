module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The deterministic errors in the window cost comparison

For oracle/notes/ratio-one-general.md, §5, Step 1, (5.1).
Here w is the natural window length, p the signed fee per bin and
L the reciprocal mesh. The path tolerance is ρ, the slope tolerance ω.
In the rate, u stands for log(sample size)/T.
-/

open Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def stepError (D w p L ρ ω : ℝ) (n : ℕ) : ℝ :=
  4*ρ*(6*D*w+n*√(2*max (-p) 0*L)) + 16*ρ^2*L*n +
    (ω*w*(D^2*w^3+n*max (-p) 0+w)+w*(ω*w)^2)

def stepRate (L β u ω : ℝ) : ℝ :=
  ω + u*(1+if β = 0 then 0 else L^((1:ℝ)/10)) + L^((6:ℝ)/5)*u^2

end OracleCount.GridCone
