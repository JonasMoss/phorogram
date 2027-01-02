module
public import HaarRisk.WhiteBasis
public import GeneralPilot.Interpolate

/-! Differences of cut amplitudes driven by the same white noise. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

variable {v u : ℝ → ℝ}

theorem whiteCut_sub (hv : IntervalIntegrable v volume 0 1)
    (hv2 : IntervalIntegrable (fun x => v x ^ 2) volume 0 1)
    (hu : IntervalIntegrable u volume 0 1)
    (hu2 : IntervalIntegrable (fun x => u x ^ 2) volume 0 1) (s : ℝ) :
    whiteCut (fun x => v x-u x) s = whiteCut v s - whiteCut u s := by
  apply Lp.ext
  refine (whiteCut_coe (hv.sub hu) (GeneralPilot.sub_sq_integrable hv hv2 hu hu2) s).trans ?_
  rw [indicator_sub]
  exact ((whiteCut_coe hv hv2 s).symm.sub (whiteCut_coe hu hu2 s).symm).trans
    (Lp.coeFn_sub _ _).symm

/-- When both clocks use the same white noise, the difference has the
clock given by the square of the amplitude difference. -/
theorem whiteKernel_diff (hv : IntervalIntegrable v volume 0 1)
    (hv2 : IntervalIntegrable (fun x => v x ^ 2) volume 0 1)
    (hu : IntervalIntegrable u volume 0 1)
    (hu2 : IntervalIntegrable (fun x => u x ^ 2) volume 0 1) (s t : ℝ) :
    whiteKernel (whiteCut v s) (whiteCut v t) - whiteKernel (whiteCut v s) (whiteCut u t) -
      whiteKernel (whiteCut u s) (whiteCut v t) + whiteKernel (whiteCut u s) (whiteCut u t) =
        ∫ x in (0:ℝ)..whiteEnd (min s t), (v x-u x)^2 := by
  have h := whiteKernel_self (hv.sub hu) (GeneralPilot.sub_sq_integrable hv hv2 hu hu2) s t
  change whiteKernel (whiteCut (fun x => v x-u x) s) (whiteCut (fun x => v x-u x) t) = _ at h
  rw [whiteCut_sub hv hv2 hu hu2,whiteCut_sub hv hv2 hu hu2,whiteKernel,
    inner_sub_left,inner_sub_right,inner_sub_right] at h
  exact Eq.trans (by unfold whiteKernel; ring) h

end OracleCount.HaarRisk
