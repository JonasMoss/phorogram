module
public import Penalised.FastWienerCost
import Mathlib.Tactic

/-! Wiener paths under translation and dilation, with moments on deterministic windows. See oracle/notes/response-dilation.md, Model and finite horizons. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerClock
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost
open scoped Classical

open scoped NNReal
variable {a d x y : ℝ}

def look (a d : ℝ) (W : Path) : Path :=
  ⟨fun x => (W (a+d*max x 0) - W a)/√d,by fun_prop⟩

theorem law (ha : 0 ≤ a) (hd : 0 < d) : MeasurePreserving (look a d) wiener wiener := by
  constructor
  · refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
    simp only [look,ContinuousMap.coe_mk]
    fun_prop
  refine Eq.trans (Measure.map_congr ?_) (scaledPath_map wiener_brownian ha hd)
  filter_upwards with W
  have hc : Continuous (fun t => Local.clock (fun s : ℝ≥0 => fun X : Path => X s) a d t W) := by
    unfold Local.clock
    fun_prop
  ext t
  rw [scaledPath,dite_eq_left hc]
  simp [Local.clock,look,Real.coe_toNNReal _ hd.le,Real.coe_toNNReal _ ha,
    Real.coe_toNNReal',div_eq_inv_mul]

theorem avg {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {u : Ω → Ω'} {f : Ω' → ℝ}
    (h : MeasurePreserving u μ ν) (hi : Integrable f ν) :
    (∫ w, f (u w) ∂μ) = ∫ w, f w ∂ν := by
  have hi' : Integrable f (μ.map u) := by rw [h.map_eq]; exact hi
  rw [← integral_map h.measurable.aemeasurable hi'.aestronglyMeasurable,h.map_eq]

def amp (a d : ℝ) (W : Path) := √d * Local.osc (look a d W)
def moment (n : ℕ) := ∫ W, Local.osc W ^ n ∂wiener

theorem amp_int (ha : 0 ≤ a) (hd : 0 < d) (n : ℕ) :
    Integrable (fun W => amp a d W ^ n) wiener := by
  simp only [amp,mul_pow]
  exact ((law ha hd).integrable_comp_of_integrable (osc_pow_int n)).const_mul _

theorem amp_avg (ha : 0 ≤ a) (hd : 0 < d) (n : ℕ) :
    (∫ W, amp a d W ^ n ∂wiener) = (√d)^n * moment n := by
  simp only [amp,mul_pow,integral_const_mul]
  exact congrArg ((√d)^n * ·) (avg (law ha hd) (osc_pow_int n))

theorem point (W : Path) (hd : 0 < d) (hx : x ∈ Icc a (a+d)) :
    |W x - W a| ≤ amp a d W := by
  let V := look a d W
  let z : Icc (0:ℝ) 1 := ⟨(x-a)/d,div_nonneg (sub_nonneg.mpr hx.1) hd.le,
    (div_le_one hd).mpr (by linarith [hx.2])⟩
  have hf : BddAbove (range (fun v : Icc (0:ℝ) 1 => |V v - V 0|)) :=
    (isCompact_range (show Continuous (fun v : Icc (0:ℝ) 1 => |V v - V 0|) by fun_prop)).bddAbove
  have h : |V z - V 0| ≤ Local.osc V := le_ciSup hf z
  have e : |V z - V 0| = |W x - W a| / √d := by
    have he : a+d*(z:ℝ) = x := by
      change a+d*((x-a)/d) = x
      rw [mul_div_cancel₀ _ hd.ne']; ring
    simp [V,look,max_eq_left z.2.1,he,abs_div,abs_of_pos (sqrt_pos.mpr hd)]
  rw [e,div_le_iff₀ (sqrt_pos.mpr hd),mul_comm] at h
  exact h

theorem nonneg (W : Path) (a : ℝ) (hd : 0 < d) : 0 ≤ amp a d W :=
  (abs_nonneg _).trans (point W hd (x := a) ⟨le_rfl,by linarith⟩)

end OracleCount.Penalised.Extreme.Fast.WienerClock
