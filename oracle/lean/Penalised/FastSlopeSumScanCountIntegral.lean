module
public import Penalised.FastSlopeSumScanCountBase
import Mathlib.Tactic

/-! Integrate over the physical window start. A retained point contributes the scaled volume of the scan region. See oracle/notes/response-profile.md,
Two tests on interior short counts. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumScanCountIntegral
open Real Set MeasureTheory Filter Topology ShapeReplace SlopeSumRunScale
  SlopeSumBounds SlopeSumFit SlopeSumSelector SlopeSumScanCountBase
open scoped Classical

variable {n k : ℕ} {μ : Measure (Fin n → ℝ)} {f : ℝ → ℝ} {Y : Fin n → ℝ} {D : Bins}
  {x h L p δ R T M α γ w K c q v τ r y z u t a b B : ℝ}
  {E : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → Bins}
  {I J : Set ℝ} {m : Bool} {e d : ℝ × ℝ}

def hit (h z : ℝ) (J : Set ℝ) (y : ℝ) :=
  J.indicator (1 : ℝ → ℝ) ((z-y)/h)

def window (x h L τ r : ℝ) := Icc (x+r*h) (x+tileWidth h L-r*h-h*τ)

theorem hit_int (hm : MeasurableSet J) (h z a b : ℝ) :
    IntegrableOn (hit h z J) (Icc a b) := by
  have hmeas : Measurable (hit h z J) :=
    ((measurable_one.indicator hm).comp ((measurable_const.sub measurable_id).div_const h))
  refine (integrable_const (1:ℝ)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with y
  by_cases hy : (z-y)/h ∈ J <;> simp [hit,hy]

theorem hit_center (hh : 0 < h) (ht : 0 < τ) (hm : MeasurableSet J)
    (hJ : J ⊆ Ioo 0 τ) (z : ℝ) :
    (∫ y in Icc (z-h*τ) z, hit h z J y) = h*volume.real J := by
  have heq := EventPhase.phase_integral hh ht hm hJ z (z-h*τ)
  rw [sub_add_cancel,integral_Ico_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at heq
  rw [← heq]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  have hc := EventPhase.central hh ht hJ hy
  by_cases he : (z-y)/h ∈ J
  · rw [hit,indicator_of_mem he,indicator_of_mem (hc.mpr he)]
    rfl
  rw [hit,indicator_of_notMem he,indicator_of_notMem (mt hc.mp he)]

theorem hit_eq (hh : 0 < h) (ht : 0 < τ) (hm : MeasurableSet J)
    (hJ : J ⊆ Ioo 0 τ) (hsub : Icc (z-h*τ) z ⊆ Icc a b) :
    (∫ y in Icc a b, hit h z J y) = h*volume.real J := by
  rw [← hit_center hh ht hm hJ z]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hsub ?_
  intro y hy
  refine indicator_of_notMem (fun hmem => hy.2 ?_) _
  obtain ⟨hl,hr⟩ := hJ hmem
  exact ⟨by linarith only [(div_lt_iff₀ hh).mp hr],by linarith only [(lt_div_iff₀ hh).mp hl]⟩

theorem hit_le (hh : 0 < h) (ht : 0 < τ) (hm : MeasurableSet J)
    (hJ : J ⊆ Ioo 0 τ) (z a b : ℝ) :
    (∫ y in Icc a b, hit h z J y) ≤ h*volume.real J := by
  have hsub : Icc (z-h*τ) z ⊆ Icc (min a (z-h*τ)) (max b z) :=
    Icc_subset_Icc (min_le_right ..) (le_max_right ..)
  rw [← hit_eq hh ht hm hJ hsub]
  refine setIntegral_mono_set (hit_int hm ..) ?_
    (Eventually.of_forall fun _ hx => Icc_subset_Icc (min_le_left ..) (le_max_left ..) hx)
  filter_upwards with y
  by_cases hy : (z-y)/h ∈ J <;> simp [hit,hy]

theorem integrate (hm : MeasurableSet J) (m : Bool) (I : Set ℝ) (D : Bins) (x h L τ r : ℝ) :
    (∫ y in window x h L τ r, ((samples m h L I y J D).card:ℝ)) =
      ∑ e ∈ chosen m h L I D, ∫ y in window x h L τ r, hit h (EventRaw.point m e) J y := by
  have heq (y : ℝ) : ((samples m h L I y J D).card:ℝ) =
      ∑ e ∈ chosen m h L I D, hit h (EventRaw.point m e) J y := by
    simp only [samples,← Finset.sum_boole,hit,indicator,Pi.one_apply]
  simp_rw [heq]
  exact integral_finsetSum _ fun _ _ => hit_int hm ..

theorem count_eq (hh : 0 < h) (ht : 0 < τ) (hm : MeasurableSet J) (hJ : J ⊆ Ioo 0 τ)
    (hM : r+τ ≤ M) (x L : ℝ) (m : Bool) (D : Bins) :
    (∫ y in window x h L τ r, ((samples m h L (trim x h L M) y J D).card:ℝ)) =
      h*volume.real J*((chosen m h L (trim x h L M) D).card:ℝ) := by
  rw [integrate hm,mul_comm,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_congr rfl fun e he => hit_eq hh ht hm hJ ?_
  have hz := (Finset.mem_filter.mp he).2
  apply Icc_subset_Icc <;>
    linarith only [hz.1,hz.2,mul_le_mul_of_nonneg_right hM hh.le]

theorem count_le (hh : 0 < h) (ht : 0 < τ) (hm : MeasurableSet J) (hJ : J ⊆ Ioo 0 τ)
    (x L r : ℝ) (m : Bool) (I : Set ℝ) (D : Bins) :
    (∫ y in window x h L τ r, ((samples m h L I y J D).card:ℝ)) ≤
      h*volume.real J*((chosen m h L I D).card:ℝ) := by
  rw [integrate hm,mul_comm,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun _ _ => hit_le hh ht hm hJ ..

theorem window_le (hh : 0 < h) (ht : 0 < τ) (hr : 0 ≤ r) (x L : ℝ) :
    volume.real (window x h L τ r) ≤ h*L^4 := by
  rw [window,Real.volume_real_Icc,tileWidth]
  exact max_le (by linarith only [mul_nonneg hr hh.le,mul_pos hh ht]) (by positivity)

end OracleCount.Penalised.Extreme.Fast.SlopeSumScanCountIntegral
