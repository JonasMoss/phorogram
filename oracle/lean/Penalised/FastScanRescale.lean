module
public import Penalised.FastScanJoin
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! The Brownian clock change for the two halves of the reconstructed
path at its minimum. The parameter c in bridges scales heights. The
clock change instead acts on all the time arguments and durations. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanRescale
open MeasureTheory ProbabilityTheory Filter Set Real
open ScanPin ScanJoin ScanBessel ScanRadial ScanTrim OracleCount.Penalised.Local
open scoped NNReal

variable {L T t z : ℝ}

def scale (L : ℝ) (W : Path) : Path :=
  ⟨fun s => √L * (W (max s 0 / L) - W 0), by fun_prop⟩

def scaleTriple (L : ℝ) : Paths → Paths := Prod.map (scale L) (Prod.map (scale L) (scale L))
def scalePair (L : ℝ) : Pair → Pair := Prod.map (scaleTriple L) (scaleTriple L)

theorem scale_law (hL : 0 < L) : MeasurePreserving (scale L) wiener wiener := by
  constructor
  · refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
    simp only [scale,ContinuousMap.coe_mk]
    fun_prop
  refine Eq.trans (Measure.map_congr ?_) (scaledPath_map wiener_brownian
    (le_refl (0:ℝ)) (inv_pos.mpr hL))
  filter_upwards with W
  have hc : Continuous (fun t =>
      clock (fun s : ℝ≥0 => fun X : Path => X s) 0 L⁻¹ t W) := by
    unfold clock
    fun_prop
  ext t
  rw [scaledPath,dite_eq_left hc]
  simp [clock,scale,Real.coe_toNNReal _ (inv_pos.mpr hL).le,Real.coe_toNNReal',sqrt_inv,
    div_eq_inv_mul]

theorem scalePair_law (hL : 0 < L) : MeasurePreserving (scalePair L) pairLaw pairLaw := by
  have h := scale_law hL
  have ht := h.prod (h.prod h)
  exact ht.prod ht

theorem sample_scale (hL : 0 < L) (ht : 0 ≤ t) (X : Paths) :
    sample (L*t) (scaleTriple L X) = √L • sample t X := by
  have he : L*t/L = t := by field_simp
  ext <;> simp [sample,incr,scaleTriple,Prod.map,scale,max_eq_left (mul_nonneg hL.le ht),he]

theorem radius_smul (a : ℝ) (ha : 0 ≤ a) (v : Triple) :
    radius (a • v) = a * radius v := by
  have he : ScanRadial.sq (a • v) = a^2 * ScanRadial.sq v := by
    simp only [ScanRadial.sq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [radius,he,sqrt_mul (by positivity),sqrt_sq ha,radius]

theorem ray_scale (hL : 0 < L) (hT : 0 ≤ T) (ht : 0 ≤ t) (v : Triple) (X : Paths) :
    ray (scaleTriple L X) (ScanPin.slope (L*T) (√L • v) (scaleTriple L X)) (L*t) =
      √L * ray X (ScanPin.slope T v X) t := by
  rw [bridge_formula,bridge_formula,sample_scale hL ht,sample_scale hL hT,
    mul_div_mul_left _ _ hL.ne',← radius_smul _ (sqrt_nonneg _),smul_add,smul_sub,
    smul_comm (√L) (t/T),smul_comm (√L) (t/T)]


def scaledEnds (L a b m : ℝ) : Ends := (axis (√L * (a-m)), axis (√L * (b-m)))

theorem axis_smul (a x : ℝ) : axis (a*x) = a • axis x := by
  ext <;> simp [axis]

/-- H is the centre in the scaled clock and c is a height multiplier.
The identity holds for every real observation time. -/
theorem rescale (hL : 0 < L) (hz : z ∈ Icc 0 T) (a b m H c : ℝ) (X : Pair) (t : ℝ) :
    bridges H c (L*z) (L*(T-z)) (scaledEnds L a b m) (scalePair L X) (H+L*(t-z)) =
      c * (√L * (path T a b m z X t - m)) := by
  have he : path T a b m z X t - m =
      bridges z 1 z (T-z) (axis (a-m),axis (b-m)) X t := by
    simp only [path,ContinuousMap.coe_mk,add_sub_cancel_left]
  rw [he]
  rcases le_total t z with h | h
  · have hh : H+L*(t-z) ≤ H := add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos hL.le (sub_nonpos.mpr h))
    rw [left_value _ hh,left_value _ h,show H-(H+L*(t-z)) = L*(z-t) by ring,one_mul]
    simp only [scaledEnds,scalePair,Prod.map,axis_smul]
    exact congrArg (c * ·) (ray_scale hL hz.1 (sub_nonneg.mpr h) (axis (a-m)) X.1)
  have hh : H ≤ H+L*(t-z) := le_add_of_nonneg_right (mul_nonneg hL.le (sub_nonneg.mpr h))
  rw [right_value _ hh,right_value _ h,add_sub_cancel_left,one_mul]
  simp only [scaledEnds,scalePair,Prod.map,axis_smul]
  exact congrArg (c * ·) (ray_scale hL (sub_nonneg.mpr hz.2) (sub_nonneg.mpr h)
    (axis (b-m)) X.2)

theorem scaled_value (hL : 0 < L) (hz : z ∈ Icc 0 T) (a b m : ℝ) (X : Pair) (t : ℝ) :
    √L * (path T a b m z X t - m) =
      bridges (L*z) 1 (L*z) (L*(T-z)) (scaledEnds L a b m) (scalePair L X) (L*t) := by
  simpa only [one_mul, show L*z+L*(t-z) = L*t by ring] using
    (rescale hL hz a b m (L*z) 1 X t).symm

def centred (T a b m z L : ℝ) (X : Pair) : Path :=
  ⟨fun t => √L * (path T a b m z X t - m), by fun_prop⟩

def scaled (T a b m z L : ℝ) (X : Pair) : Path :=
  ⟨fun t => bridges (L*z) 1 (L*z) (L*(T-z)) (scaledEnds L a b m) X (L*t), by fun_prop⟩

theorem scaled_meas (T a b m z L : ℝ) : Measurable (scaled T a b m z L) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  exact ContinuousMap.measurable_iff_eval.mp
    (ScanPin.meas (L*z) 1 (L*z) (L*(T-z)) (scaledEnds L a b m)) (L*t)

theorem rescaled_law (hL : 0 < L) (hz : z ∈ Icc 0 T) (a b m : ℝ) :
    HasLaw (centred T a b m z L) (pairLaw.map (scaled T a b m z L)) pairLaw := by
  have he : centred T a b m z L = (scaled T a b m z L) ∘ scalePair L := by
    ext X t
    exact scaled_value hL hz a b m X t
  rw [he]
  have hm := scaled_meas T a b m z L
  have h := scalePair_law hL
  refine ⟨(hm.comp h.measurable).aemeasurable,?_⟩
  rw [← Measure.map_map hm h.measurable,h.map_eq]

end OracleCount.Penalised.Extreme.Fast.ScanRescale
