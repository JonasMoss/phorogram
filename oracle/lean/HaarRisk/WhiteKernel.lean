module
public import HaarRisk.WhiteEnd
public import Mathlib.MeasureTheory.Function.L2Space
public import GeneralPilot.Interpolate

/-! White noise indexed by vectors of the real Hilbert space L²(0,1).
Covariances of cut amplitudes are the primitives of their products. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

abbrev WhiteVec := Lp ℝ 2 (volume.restrict (Ioc (0:ℝ) 1))

def whiteKernel (x y : WhiteVec) := inner ℝ x y

theorem whiteKernel_psd (J : Finset WhiteVec) :
    (Matrix.of fun s t : J => whiteKernel s.val t.val).PosSemidef :=
  Matrix.posSemidef_gram ℝ (fun j : J => j.val)

/-- Cut off an amplitude after t. Values outside [0,1] are irrelevant. -/
def whiteCut (v : ℝ → ℝ) (t : ℝ) : WhiteVec := by
  classical
  exact if h : MemLp v 2 (volume.restrict (Ioc (0:ℝ) 1)) then
    MemLp.toLp ((Ioc 0 (whiteEnd t)).indicator v)
      (h.indicator measurableSet_Ioc.nullMeasurableSet)
  else 0

variable {v u : ℝ → ℝ}

theorem whiteCut_coe (hv : IntervalIntegrable v volume 0 1)
    (hv2 : IntervalIntegrable (fun x => v x ^ 2) volume 0 1) (t : ℝ) :
    ⇑(whiteCut v t) =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] (Ioc 0 (whiteEnd t)).indicator v := by
  have h : MemLp v 2 (volume.restrict (Ioc (0:ℝ) 1)) :=
    (memLp_two_iff_integrable_sq
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hv).1).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hv2)
  rw [whiteCut,dite_eq_left h]
  exact MemLp.coeFn_toLp _

theorem whiteKernel_cut (hv : IntervalIntegrable v volume 0 1)
    (hv2 : IntervalIntegrable (fun x => v x ^ 2) volume 0 1)
    (hu : IntervalIntegrable u volume 0 1)
    (hu2 : IntervalIntegrable (fun x => u x ^ 2) volume 0 1) (s t : ℝ) :
    whiteKernel (whiteCut v s) (whiteCut u t) =
      ∫ x in (0:ℝ)..whiteEnd (min s t), v x * u x := by
  rw [whiteKernel,L2.inner_def,intervalIntegral.integral_of_le (whiteEnd_mem _).1]
  let S := Ioc (0:ℝ) (whiteEnd s)
  let T := Ioc (0:ℝ) (whiteEnd t)
  have h : S ∩ T = Ioc 0 (whiteEnd (min s t)) := by
    rw [whiteEnd_mono.map_min]
    exact Ioc_inter_Ioc.trans (by rw [max_self])
  calc
    _ = ∫ x in Ioc (0:ℝ) 1, (S ∩ T).indicator (fun x => v x * u x) x := by
      apply integral_congr_ae
      filter_upwards [whiteCut_coe hv hv2 s,whiteCut_coe hu hu2 t] with x h₁ h₂
      rw [Real.inner_apply,h₁,h₂]
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;>
        simp only [← show S = Ioc 0 (whiteEnd s) from rfl,← show T = Ioc 0 (whiteEnd t) from rfl,
          indicator,mem_inter_iff,hs,ht] <;> simp
    _ = _ := by
      rw [h,integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict_of_subset (Ioc_subset_Ioc le_rfl (whiteEnd_mem _).2)]

theorem whiteKernel_self (hv : IntervalIntegrable v volume 0 1)
    (hv2 : IntervalIntegrable (fun x => v x ^ 2) volume 0 1) (s t : ℝ) :
    whiteKernel (whiteCut v s) (whiteCut v t) =
      ∫ x in (0:ℝ)..whiteEnd (min s t), v x ^ 2 := by
  simp only [whiteKernel_cut hv hv2 hv hv2, pow_two]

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
