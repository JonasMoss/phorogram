module
public import Penalised.FastScanRescale
public import Penalised.Outward
public import Penalised.Fourth
import Mathlib.Tactic

/-! One-sided discrete barriers and independence across any deterministic split of the Wiener path. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalEvents
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local
open scoped Classical
open scoped NNReal

def right (x h : ℝ) (n : ℕ) (u b : ℝ) : Set Path :=
  {W | ∀ i : ℕ, i ≤ n → -(u + b*(i*h)) ≤ W (x+i*h) - W x}

def left (x h : ℝ) (n : ℕ) (u b : ℝ) : Set Path :=
  {W | ∀ i : ℕ, i ≤ n → -(u + b*(i*h)) ≤ W (x-i*h) - W x}

def onSpan (s t : ℝ) (E : Set Path) : Prop :=
  ∀ m : MeasurableSpace Path,
    (∀ x y : ℝ, x ∈ Icc s t → y ∈ Icc s t → Measurable[m] (fun W : Path => W x - W y)) →
    MeasurableSet[m] E

variable {s t a d x h u b : ℝ} {n : ℕ} {E F : Set Path}

theorem onSpan.meas (he : onSpan s t E) : MeasurableSet E :=
  he _ fun _ _ _ _ => by fun_prop

theorem onSpan.extend (he : onSpan s t E) (ha : a ≤ s) (hd : t ≤ d) : onSpan a d E :=
  fun m hm => he m fun x y hx hy => hm x y (Icc_subset_Icc ha hd hx) (Icc_subset_Icc ha hd hy)

theorem onSpan.inter (he : onSpan s t E) (hf : onSpan s t F) : onSpan s t (E ∩ F) :=
  fun m hm => (he m hm).inter (hf m hm)

theorem span_right (hh : 0 ≤ h) : onSpan x (x+n*h) (right x h n u b) := by
  intro m hm
  simp only [right,ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
    measurableSet_le measurable_const (hm _ _ ⟨by simp; positivity, ?_⟩ ⟨le_rfl,by simp; positivity⟩)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh)

theorem span_left (hh : 0 ≤ h) : onSpan (x-n*h) x (left x h n u b) := by
  intro m hm
  simp only [left,ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
    measurableSet_le measurable_const (hm _ _ ⟨?_,sub_le_self _ (by positivity)⟩
      ⟨sub_le_self _ (by positivity),le_rfl⟩)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh) _

theorem split (he : onSpan s t E) (hf : onSpan a d F) (hs : 0 ≤ s)
    (ha : 0 ≤ a) (hta : t ≤ a) :
    wiener.real (E ∩ F) = wiener.real E * wiener.real F := by
  let T : ℝ≥0 := ⟨a,ha⟩
  let past (W : Path) (z : Iic T) := W z.val
  let after (W : Path) (z : ℝ≥0) := W (T+z : ℝ≥0) - W T
  have hi : IndepFun past after wiener :=
    (wiener_brownian.toIsPreBrownianReal.indepFun_shift T).symm
  unfold Measure.real
  rw [← ENNReal.toReal_mul]
  refine congrArg ENNReal.toReal ((Indep_iff _ _ _).mp
    ((IndepFun_iff_Indep _ _ _).mp hi) _ _ (he _ ?_) (hf _ ?_))
  · let m := MeasurableSpace.comap past inferInstance
    have hm : Measurable[m] past := measurable_iff_comap_le.mpr le_rfl
    have hv (z : ℝ) (hz : z ∈ Icc s t) : Measurable[m] (fun W : Path => W z) :=
      (measurable_pi_apply (⟨⟨z,hs.trans hz.1⟩,hz.2.trans hta⟩ : Iic T)).comp hm
    exact fun x y hx hy => (hv x hx).sub (hv y hy)
  let m := MeasurableSpace.comap after inferInstance
  have hm : Measurable[m] after := measurable_iff_comap_le.mpr le_rfl
  have hv (z : ℝ) (hz : z ∈ Icc a d) : Measurable[m] (fun W : Path => W z - W a) := by
    let i : ℝ≥0 := ⟨z-a,sub_nonneg.mpr hz.1⟩
    have eq : ((T+i : ℝ≥0) : ℝ) = z := by change a + (z-a) = z; ring
    simpa only [Function.comp_def,after,eq,show (T:ℝ) = a from rfl] using (measurable_pi_apply i).comp hm
  intro x y hx hy
  have hv' : Measurable[m] (fun W : Path => W x - W a - (W y - W a)) := (hv x hx).sub (hv y hy)
  simpa only [sub_sub_sub_cancel_right] using hv'

end OracleCount.Penalised.Extreme.Fast.SurvivalEvents
