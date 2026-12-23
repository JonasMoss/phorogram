module

public import CountClt.NormalInput
import CountClt.VarianceSum
import CountClt.BlockCut
import CountClt.OnePointDefect
import CountClt.DefectVar

/-! # Proposition 13

The lower bound for the variance of m - βN, for all densities of the class (`variance_lower`). The
proof is in `CountClt/VarianceSum`. The inputs are `block_cut`, `run_prob` and `point_defect`. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.CLT

/-- **Proposition 13.** In the Poisson model the variance of m - βN is at least cn, with one c for
all β. -/
theorem variance_lower {f : ℝ → ℝ} (h : Sloped f) (hf : Continuous f) : VarianceLow f := by
  have hK := block_cut h hf
  obtain ⟨b, C, hb, hD⟩ := point_defect (h.regular hf) hK
  exact variance_lower_of h hf (exists_sideCuts h.h1 hK) ⟨b, C, hb, hD⟩

end OracleCount.CLT
