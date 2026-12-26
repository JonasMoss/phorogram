module
public import Penalised.FastScanMinimum
import Mathlib.Tactic

/-! Brownian scaling of the terminal value, minimum and minimum time.
This transports mark integrals on varying horizons to one fixed law. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanMarkScale
open MeasureTheory ProbabilityTheory Filter Set Real
open ScanRebuild ScanMinimum ScanUnique ScanArgmin ScanRescale OracleCount.Penalised.Local

variable {T : ℝ}

def stretch (T : ℝ) (p : Mark) : Mark := (√T*p.1, √T*p.2.1, T*p.2.2)

theorem stretch_meas (T : ℝ) : Measurable (stretch T) := by
  unfold stretch
  fun_prop

theorem data_scale (hT : 0 < T) :
    (stretch T ∘ data zero_lt_one) =ᵐ[wiener] (data hT ∘ scale T) := by
  filter_upwards [unique_min 1,(scale_law hT).quasiMeasurePreserving.ae (unique_min T),
    wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with W hu hv h0
  have hw : W 0 = 0 := h0
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) W.continuous.continuousOn
  have ht : T*z ∈ Icc 0 T := ⟨mul_nonneg hT.le hz.1, mul_le_of_le_one_right hT.le hz.2⟩
  have he (s : ℝ) (hs : 0 ≤ s) : scale T W s = √T * W (s/T) := by
    simp [scale,max_eq_left hs,hw]
  have hz' : scale T W (T*z) = √T * W z := by
    rw [he _ ht.1,show T*z/T = z by field_simp]
  have hm' : IsMinOn (scale T W) (Icc 0 T) (T*z) := by
    refine isMinOn_iff.mpr fun t h => ?_
    rw [hz',he _ h.1]
    exact mul_le_mul_of_nonneg_left (isMinOn_iff.mp hm _ ⟨div_nonneg h.1 hT.le,
      (div_le_one hT).mpr h.2⟩) (sqrt_nonneg _)
  simp only [Function.comp_apply,data,mark_eq zero_lt_one W hz hm hu,
    mark_eq hT (scale T W) ht hm' hv,hz',he T hT.le,div_self hT.ne',stretch]

theorem stretch_law (hT : 0 < T) :
    MeasurePreserving (stretch T) (marks 1 0) (marks T 0) := by
  refine ⟨stretch_meas T,?_⟩
  rw [← (data_law zero_lt_one).map_eq, Measure.map_map (stretch_meas T)
    (data_meas zero_lt_one),Measure.map_congr (data_scale hT),
    ← Measure.map_map (data_meas hT) (scale_law hT).measurable,
    (scale_law hT).map_eq,(data_law hT).map_eq]

theorem unit_integral (hT : 0 < T) {F : Mark → ENNReal} (hf : Measurable F) :
    (∫⁻ p, F p ∂marks T 0) = ∫⁻ p, F (stretch T p) ∂marks 1 0 :=
  ((stretch_law hT).lintegral_comp hf).symm

end OracleCount.Penalised.Extreme.Fast.ScanMarkScale
