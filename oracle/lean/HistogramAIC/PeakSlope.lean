module
public import HistogramAIC.PeakAtom
public import HistogramAIC.Truncated
import Mathlib.Tactic

/-! Derivatives of the mean of the Brownian maximum above a threshold. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.Linear
open Penalised.Local

/-- The chance that the maximum exceeds t. -/
def tail (t : ℝ) : ℝ := law.real {p | t < peak p}
/-- The mean of the maximum on the event that it exceeds t. -/
def tailMean (t : ℝ) : ℝ := ∫ p in {p | t < peak p}, peak p ∂law

theorem tail_null (t : ℝ) : NullMeasurableSet {p | t < peak p} law :=
  nullMeasurableSet_lt aemeasurable_const peak_int.aemeasurable

theorem pos_deriv {g : ℝ → ℝ} {g' x : ℝ} (h : HasDerivAt g g' x) (h0 : g x ≠ 0) :
    HasDerivAt (fun y => max (g y) 0) (if 0 < g x then g' else 0) x := by
  rcases h0.lt_or_gt with h1 | h1
  · rw [ite_eq_right h1.not_gt]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [h.continuousAt.eventually_lt_const h1] with y hy
    exact max_eq_right hy.le
  · rw [ite_eq_left h1]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [h.continuousAt.eventually_const_lt h1] with y hy
    exact max_eq_left hy.le

theorem max_lip (a b : ℝ) : |max a 0 - max b 0| ≤ |a-b| := abs_max_sub_max_le_abs a b 0

theorem slope_scale {t : ℝ} (ht : 0 < t) : HasDerivAt (fun r => abovePeak r t) (tailMean t) 1 := by
  have h := hasDerivAt_integral_of_dominated_loc_of_lip (μ := law) (x₀ := (1:ℝ)) (s := univ)
    (F := fun r p => above (r * peak p) t) (bound := peak)
    (F' := {p | t < peak p}.indicator peak) univ_mem
    (Eventually.of_forall fun r => (above_int (peak_int.const_mul r) t).aestronglyMeasurable)
    (above_int (peak_int.const_mul 1) t)
    (peak_int.aestronglyMeasurable.indicator₀ (tail_null t))
    (ae_of_all _ fun p => LipschitzOnWith.of_dist_le_mul fun a _ b _ => by
      rw [Real.dist_eq,Real.dist_eq,Real.coe_nnabs]
      refine (max_lip _ _).trans_eq ?_
      rw [← abs_mul]; congr 1; ring) peak_int (by
      filter_upwards [peak_ne ht] with p hp
      have h1 : HasDerivAt (fun r => r * peak p - t) (peak p) 1 := by
        simpa using ((hasDerivAt_id (1:ℝ)).mul_const (peak p)).sub_const t
      have h2 := pos_deriv h1 (by simpa [sub_eq_zero] using hp)
      simpa [above,indicator_apply] using h2)
  have h3 := h.2
  rw [integral_indicator₀ (tail_null t)] at h3
  exact h3

theorem slope_threshold {t : ℝ} (ht : 0 < t) : HasDerivAt (fun c => abovePeak 1 c) (-tail t) t := by
  have h := hasDerivAt_integral_of_dominated_loc_of_lip (μ := law) (x₀ := t) (s := univ)
    (F := fun c p => above (1 * peak p) c) (bound := fun _ => 1)
    (F' := {p | t < peak p}.indicator fun _ => (-1:ℝ)) univ_mem
    (Eventually.of_forall fun c => (above_int (peak_int.const_mul 1) c).aestronglyMeasurable)
    (above_int (peak_int.const_mul 1) t)
    (aestronglyMeasurable_const.indicator₀ (tail_null t))
    (ae_of_all _ fun p => LipschitzOnWith.of_dist_le_mul fun a _ b _ => by
      rw [Real.dist_eq,Real.dist_eq,Real.coe_nnabs,abs_one,one_mul]
      refine (max_lip _ _).trans_eq ?_
      rw [abs_sub_comm a b]; congr 1; ring) (integrable_const _) (by
      filter_upwards [peak_ne ht] with p hp
      have h1 : HasDerivAt (fun c => 1 * peak p - c) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 * peak p)
      have h2 := pos_deriv h1 (by simpa [sub_eq_zero] using hp)
      simpa [above,indicator_apply] using h2)
  have h3 := h.2
  rw [integral_indicator₀ (tail_null t),setIntegral_const] at h3
  rw [smul_eq_mul,mul_neg_one] at h3
  exact h3

theorem slope_tilt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun q => -abovePeak (factor (1+q)) t) (tailMean t/3) 0 := by
  have h1 : HasDerivAt (fun q : ℝ => factor (1+q)) (-1/3) 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).const_add 1).rpow_const (p := (-1/3:ℝ)) (Or.inl (by simp))
    simpa [factor] using h
  have h0 : factor (1+0) = 1 := by simp [factor]
  have h2 := (HasDerivAt.comp (0:ℝ) (h₂ := fun r => abovePeak r t) (by rw [h0]; exact slope_scale ht) h1).neg
  exact h2.congr_deriv (by ring)

theorem slope_shift {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun q => -abovePeak 1 (t+q)) (tail t) 0 := by
  have h1 : HasDerivAt (fun q : ℝ => t+q) 1 0 := (hasDerivAt_id (0:ℝ)).const_add t
  have h2 := (HasDerivAt.comp (0:ℝ) (h₂ := fun r => abovePeak 1 r)
    (by rw [add_zero]; exact slope_threshold ht) h1).neg
  exact h2.congr_deriv (by ring)

theorem tail_pos (t : ℝ) : 0 < tail t := by
  refine measureReal_nonneg.lt_of_ne fun h => peak_unbounded t ?_
  have h' : law {p | t < peak p} = 0 := (measureReal_eq_zero_iff).mp h.symm
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h'] with p hp
  exact not_lt.mp hp

theorem tailMean_ge (t : ℝ) : t * tail t ≤ tailMean t := by
  have h : (∫ _ in {p | t < peak p}, t ∂law) ≤ tailMean t :=
    setIntegral_mono_on₀ (integrable_const _).integrableOn peak_int.integrableOn (tail_null t)
      fun p hp => (show t < peak p from hp).le
  rwa [setIntegral_const,smul_eq_mul,mul_comm] at h

theorem tail_lt_one {t : ℝ} (ht : constant < t) : tail t < 1 := by
  refine lt_of_not_ge fun h => ?_
  have h1 : tail t = 1 := le_antisymm measureReal_le_one h
  have h2 := tailMean_ge t
  have h3 : tailMean t ≤ constant := setIntegral_le_integral peak_int peak_nonneg
  rw [h1] at h2
  linarith

end OracleCount.HistogramAIC.Linear
