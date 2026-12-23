module

public import CountClt.PiecesApprox
import CountClt.PiecesCrit

/-! # An example with a smooth maximum

The density f(x) = 1 - cos(2πx)/2 has the critical points 0, 1/2 and 1. Its maximum is at 1/2, which
is also its median. The number of bins has a normal limit (`count_normal_cos`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure

/-- **The smooth bump has the normal limit.** -/
theorem count_normal_cos {count : (ℝ → ℝ) → ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hc : IsExtreme count)
    (x : ℝ) :
    let f : ℝ → ℝ := fun x => 1 - Real.cos (2*Real.pi*x)/2
    Tendsto (fun n : ℕ => (sampleLaw f n).real {X | count f n X ≤
      (∫ Y, count f n Y ∂sampleLaw f n) + x * √(Var[count f n; sampleLaw f n])}) atTop
      (𝓝 ((gaussianReal 0 1).real (Iic x))) :=
  count_normal_bumpy_cdf bumpy_cos hc x

end OracleCount.CLT
