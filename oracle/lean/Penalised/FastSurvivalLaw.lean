module
public import Penalised.FastSurvivalEvents
public import Penalised.FastScanGaussian
import Mathlib.Tactic

/-! Stationarity, left to right reversal, and a fresh Gaussian jump of fixed probability. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalLaw
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local SurvivalEvents
open scoped Classical

open scoped NNReal
variable {x h u b D : ℝ} {n : ℕ}

theorem right_law (hx : 0 ≤ x) (hh : 0 ≤ h) :
    wiener.real (right x h n u b) = wiener.real (right 0 h n u b) := by
  have e : right x h n u b = ScanGaussian.advance x ⁻¹' right 0 h n u b := by
    ext W
    simp [right,ScanGaussian.advance,show ∀ i : ℕ, max ((i:ℝ)*h) 0 = i*h from
      fun i => max_eq_left (by positivity)]
  unfold Measure.real
  rw [e,← Measure.map_apply (ScanGaussian.advance_meas _) (span_right hh).meas,
    ScanGaussian.advance_map hx]

theorem left_law (hx : n*h ≤ x) (hh : 0 < h) (hn : 0 < n) :
    wiener.real (left x h n u b) = wiener.real (right 0 h n u b) := by
  let L := ((n:ℝ)*h)⁻¹
  have hl : 0 < L := by unfold L; positivity
  have he : L*(n*h) = 1 := inv_mul_cancel₀ (by positivity)
  have h1 : 1 ≤ L*x := he ▸ mul_le_mul_of_nonneg_left hx hl.le
  have ht (i : ℕ) (hi : i ≤ n) : L*(i*h) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh.le) hl.le).trans_eq he⟩
  let A : Set Short := {Y | ∀ (i : ℕ) (hi : i ≤ n),
      √L * (-(u+b*(i*h))) ≤ Y ⟨_,ht i hi⟩}
  have hm : MeasurableSet A := by
    simp only [A,ofPred_forall]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (ContinuousMap.measurable_eval _)
  have e₁ : left x h n u b = ScanRescale.scale L ⁻¹' (backwards (L*x) ⁻¹' A) := by
    ext W
    simp only [left,A,mem_preimage,mem_ofPred_eq,backwards,ScanRescale.scale,ContinuousMap.coe_mk]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    have hy := (ht i hi).2.trans h1
    rw [max_eq_left (sub_nonneg.mpr hy), max_eq_left (by linarith : 0 ≤ L*x),
      ← mul_sub L x, mul_div_cancel_left₀ _ hl.ne',mul_div_cancel_left₀ _ hl.ne',
      ← mul_sub,sub_sub_sub_cancel_right,mul_le_mul_iff_right₀ (sqrt_pos.mpr hl)]
  have e₂ : right 0 h n u b = ScanRescale.scale L ⁻¹' (short ⁻¹' A) := by
    ext W
    simp only [right,A,mem_preimage,mem_ofPred_eq,short,ScanRescale.scale,ContinuousMap.coe_mk]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [max_eq_left (ht i hi).1,mul_div_cancel_left₀ _ hl.ne',zero_add,
      mul_le_mul_iff_right₀ (sqrt_pos.mpr hl)]
  unfold Measure.real
  have hs := ScanRescale.scale_law hl
  rw [e₁,e₂,hs.measure_preimage (hm.preimage (backwards_measurable _)).nullMeasurableSet,
    hs.measure_preimage (hm.preimage short_measurable).nullMeasurableSet,
    ← Measure.map_apply (backwards_measurable _) hm, backwards_law_of_one_le _ h1,
    Measure.map_apply short_measurable hm]

def jump (x D : ℝ) : Set Path := {W | 2 * √D ≤ W (x+D) - W x}
def chance := (gaussianReal 0 1).real (Ici 2)

theorem chance_pos : 0 < chance := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  exact (ne_of_gt (isOpen_Ioi.measure_pos (μ := volume) (show (Ioi (2:ℝ)).Nonempty from nonempty_Ioi)))
    (measure_mono_null Ioi_subset_Ici_self (gaussianReal_absolutelyContinuous' 0 one_ne_zero h))

theorem span_jump (hd : 0 ≤ D) : onSpan x (x+D) (jump x D) :=
  fun _ hm => measurableSet_le measurable_const
    (hm _ _ ⟨le_add_of_nonneg_right hd,le_rfl⟩ ⟨le_rfl,le_add_of_nonneg_right hd⟩)

theorem jump_law (hx : 0 ≤ x) (hd : 0 < D) : wiener.real (jump x D) = chance := by
  let A : Set Path := {W | 2 ≤ W 1}
  have hm : MeasurableSet A := measurableSet_le measurable_const (ContinuousMap.measurable_eval _)
  have e : jump x D = ScanGaussian.advance x ⁻¹' (ScanRescale.scale D⁻¹ ⁻¹' A) := by
    ext W
    simp [jump,A,ScanGaussian.advance,ScanRescale.scale,max_eq_left hd.le,sqrt_inv,
      inv_mul_eq_div,le_div_iff₀ (sqrt_pos.mpr hd)]
  have hs := ScanRescale.scale_law (inv_pos.mpr hd)
  have he : wiener.map (fun W : Path => W 1) = gaussianReal 0 1 := by
    simpa using (wiener_brownian.hasLaw_eval 1).map_eq
  unfold chance Measure.real
  rw [e, ← Measure.map_apply (ScanGaussian.advance_meas _) (hm.preimage hs.measurable),
    ScanGaussian.advance_map hx, hs.measure_preimage hm.nullMeasurableSet,
    ← he,Measure.map_apply (ContinuousMap.measurable_eval _) measurableSet_Ici]
  rfl

end OracleCount.Penalised.Extreme.Fast.SurvivalLaw
