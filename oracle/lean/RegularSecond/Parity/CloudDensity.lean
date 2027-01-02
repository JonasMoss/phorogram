module

public import RegularSecond.Parity.CloudStage
public import RegularSecond.GoalsLine

/-! # A density on both line domains with all subcritical log moments

The stages are locally finite. Their enlarged supports remain disjoint,
including translations by up to one, so their squared envelopes add.
In particular the L² modulus of the slope is O(t). -/

open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Parity.Plan

variable (P : Plan)

def f (x : ℝ) := ∑' i, P.stage i x
def v (x : ℝ) := ∑' i, P.speed i x
def H (x : ℝ) := ∑' i, P.envelope i x ^ 2

def past (k : ℕ) (x : ℝ) := ∑ i ∈ Finset.range k, P.stage i x
def pastSlope (k : ℕ) (x : ℝ) := ∑ i ∈ Finset.range k, P.speed i x

theorem index_le {i : ℕ} {x : ℝ} (hx : x ∈ P.zone i) : (i:ℝ) ≤ x := by
  have h (j : ℕ) : j+1 ≤ P.n j := by
    induction j with
    | zero => simp [P.first]
    | succ j ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (P.mono (Nat.lt_succ_self j)))
  have ha : (i:ℝ)+1 ≤ P.R i := by
    unfold R
    exact_mod_cast (h i).trans (Nat.le_self_pow (by norm_num : (8:ℕ) ≠ 0) (P.n i))
  linarith [hx.1]

theorem separate {x : ℝ} {i j : ℕ} (hx : x ∈ P.zone i) (hy : x ∈ P.zone j) : i = j := by
  have h : ∀ i j : ℕ, i < j → x ∈ P.zone i → x ∈ P.zone j → False := by
    intro i j hij h1 h2
    have ha : 2 * (P.n i : ℝ) ≤ P.n j := by
      exact_mod_cast ((P.step i).grow.le.trans (P.mono.monotone hij))
    have hb : 256 * P.R i ≤ P.R j := by
      have := pow_le_pow_left₀ (by positivity) ha 8
      rw [mul_pow] at this
      norm_num at this
      exact this
    linarith [P.big_R i,h1.2,h2.1]
  exact le_antisymm (not_lt.mp (fun h0 => h j i h0 hy hx)) (not_lt.mp (fun h0 => h i j h0 hx hy))

theorem vanish {x : ℝ} {i : ℕ} (hx : x ∉ P.zone i) :
    P.stage i x = 0 ∧ P.speed i x = 0 ∧ ∀ t ∈ Icc (0:ℝ) 1, P.speed i (x+t) = 0 := by
  have h := P.bounds i x 0 ⟨le_rfl,zero_le_one⟩
  rw [envelope,indicator_of_notMem hx] at h
  have hv := abs_nonpos_iff.mp h.2.1
  refine ⟨abs_nonpos_iff.mp h.1,hv,fun t ht => ?_⟩
  have h1 := (P.bounds i x t ht).2.2
  rw [envelope,indicator_of_notMem hx,zero_mul,hv,sub_zero] at h1
  exact abs_nonpos_iff.mp h1

theorem finite {x : ℝ} {k : ℕ} (hx : x < k) :
    P.f x = P.past k x ∧ P.v x = P.pastSlope k x := by
  have h (j : ℕ) (hj : j ∉ Finset.range k) : x ∉ P.zone j := by
    have h0 : (k:ℝ) ≤ j := by exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hj)
    exact fun h1 => by linarith [P.index_le h1]
  exact ⟨tsum_eq_sum fun j hj => (P.vanish (h j hj)).1,
    tsum_eq_sum fun j hj => (P.vanish (h j hj)).2.1⟩

theorem past_deriv (k : ℕ) (x : ℝ) : HasDerivAt (P.past k) (P.pastSlope k x) x :=
  HasDerivAt.fun_sum fun _ _ => P.stage_deriv _ _

theorem past_cont (k : ℕ) : Continuous (P.pastSlope k) :=
  continuous_finsetSum _ fun _ _ => P.speed_cont _

theorem deriv (x : ℝ) : HasDerivAt P.f (P.v x) x := by
  obtain ⟨k,hk⟩ := Layout.eventually_lt x
  rw [(P.finite hk.self_of_nhds).2]
  exact (P.past_deriv k x).congr_of_eventuallyEq (hk.mono fun y hy => (P.finite hy).1)

theorem f_cont : Continuous P.f :=
  continuous_iff_continuousAt.mpr fun x => (P.deriv x).continuousAt

theorem v_cont : Continuous P.v := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨k,hk⟩ := Layout.eventually_lt x
  exact (P.past_cont k).continuousAt.congr (hk.mono fun y hy => (P.finite hy).2.symm)

theorem f_nonneg (x : ℝ) : 0 ≤ P.f x := tsum_nonneg fun _ => P.stage_nonneg _ _

theorem f_int : Integrable P.f :=
  integrable_tsum_nonneg P.stage_nonneg P.stage_int
    (by simpa only [P.stage_mass] using P.mass.summable) P.f_cont.aestronglyMeasurable

theorem f_mass : ∫ x, P.f x = 1 := by
  have h := hasSum_integral_of_summable_integral_norm P.stage_int (by
    simpa only [Real.norm_of_nonneg (P.stage_nonneg _ _),P.stage_mass] using P.mass.summable)
  simp only [P.stage_mass] at h
  exact h.unique P.mass

theorem H_int : Integrable P.H := by
  refine integrable_tsum_nonneg (fun _ _ => sq_nonneg _) P.env_sq_int P.env_L2 ?_
  exact (Measurable.tsum fun _ =>
    (measurable_const.indicator measurableSet_Icc).pow_const (2:ℕ)).aestronglyMeasurable

theorem H_nonneg (x : ℝ) : 0 ≤ P.H x := tsum_nonneg fun _ => sq_nonneg _

theorem total_bounds (x t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    P.f x ^ 2 ≤ P.H x ∧ P.v x ^ 2 ≤ P.H x ∧
      (P.v (x+t) - P.v x)^2 ≤ P.H x * t^2 := by
  have h : ∃ i, ∀ j, j ≠ i → x ∉ P.zone j := by
    by_cases h0 : ∃ i, x ∈ P.zone i
    · obtain ⟨i,hi⟩ := h0
      exact ⟨i,fun j hj hx => hj (P.separate hx hi)⟩
    · push Not at h0; exact ⟨0,fun j _ => h0 j⟩
  obtain ⟨i,hi⟩ := h
  have hf : P.f x = P.stage i x := tsum_eq_single i fun j hj => (P.vanish (hi j hj)).1
  have hv : P.v x = P.speed i x := tsum_eq_single i fun j hj => (P.vanish (hi j hj)).2.1
  have ht' : P.v (x+t) = P.speed i (x+t) :=
    tsum_eq_single i fun j hj => (P.vanish (hi j hj)).2.2 t ht
  have hH : P.H x = P.envelope i x ^ 2 :=
    tsum_eq_single i fun j hj => by simp [envelope,hi j hj]
  rw [hf,hv,ht',hH,← mul_pow]
  obtain ⟨h1,h2,h3⟩ := P.bounds i x t ht
  have aux {a b : ℝ} (h : |a| ≤ b) : a^2 ≤ b^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) h 2
  exact ⟨aux h1,aux h2,aux h3⟩

theorem smooth (Ω : Set ℝ) : HalfSmooth Ω P.v := by
  refine ⟨∫ x, P.H x, fun t ht => ?_⟩
  have h := P.H_int.mul_const t
  rw [← integral_mul_const]
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) h.integrableOn ?_).trans
    (setIntegral_le_integral h (.of_forall fun x => mul_nonneg (P.H_nonneg x) ht.1.le))
  exact .of_forall fun x => (P.total_bounds x t (Ioc_subset_Icc_self ht)).2.2.trans
    (mul_le_mul_of_nonneg_left (by nlinarith [ht.1,ht.2]) (P.H_nonneg x))

theorem line {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) : LineH1 Ω P.f P.v where
  outside x hx := by
    have hx0 : x < 0 := by
      simp only [lineDomains,mem_insert_iff,mem_singleton_iff] at hΩ
      rcases hΩ with rfl | rfl
      · exact False.elim (hx (mem_univ x))
      · exact not_le.mp hx
    have h := P.finite (k := 0) (by simpa using hx0 : x < (0:ℕ))
    simpa only [past,pastSlope,Finset.range_zero,Finset.sum_empty] using h
  nonneg := P.f_nonneg
  integrable := P.f_int
  mass := P.f_mass
  sq := by
    rw [memLp_two_iff_integrable_sq P.f_cont.aestronglyMeasurable]
    refine P.H_int.mono' (P.f_cont.pow 2).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (P.total_bounds x 0 ⟨le_rfl,zero_le_one⟩).1
  slope := by
    rw [memLp_two_iff_integrable_sq P.v_cont.aestronglyMeasurable]
    refine P.H_int.mono' (P.v_cont.pow 2).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (P.total_bounds x 0 ⟨le_rfl,zero_le_one⟩).2.1
  ftc x _ y _ := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => P.deriv z)
    (P.v_cont.intervalIntegrable x y)).symm

theorem log_moment {θ : ℝ} (hθ : 0 < θ) (hl : θ < 1/2) : LogMoment P.f θ := by
  have he : (fun x => posLog |x| ^ θ * P.f x) =
      fun x => ∑' i, posLog |x| ^ θ * P.stage i x := by
    ext x; rw [tsum_mul_left]; rfl
  have hm : Measurable fun x : ℝ => posLog |x| ^ θ :=
    ((continuous_posLog.comp continuous_abs).measurable).pow_const θ
  have h0 (i : ℕ) (x : ℝ) : 0 ≤ posLog |x| ^ θ * P.stage i x :=
    mul_nonneg (rpow_nonneg posLog_nonneg θ) (P.stage_nonneg i x)
  have hle (i : ℕ) (x : ℝ) :
      posLog |x| ^ θ * P.stage i x ≤ posLog (3 * P.R i) ^ θ * P.stage i x := by
    by_cases hx : x ∈ P.zone i
    · have h1 : 0 ≤ x := (Nat.cast_nonneg _).trans (P.index_le hx)
      have h2 : |x| ≤ 3 * P.R i := by rw [abs_of_nonneg h1]; exact hx.2
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow posLog_nonneg
        (posLog_le_posLog (by linarith [abs_nonneg x]) h2) hθ.le) (P.stage_nonneg i x)
    · simp [(P.vanish hx).1]
  have hi (i : ℕ) : Integrable fun x => posLog |x| ^ θ * P.stage i x :=
    ((P.stage_int i).const_mul _).mono'
      (hm.mul (P.stage_cont i).measurable).aestronglyMeasurable (.of_forall fun x => by
        rw [Real.norm_of_nonneg (h0 i x)]; exact hle i x)
  unfold LogMoment
  rw [he]
  refine integrable_tsum_nonneg h0 hi (.of_nonneg_of_le (fun i => integral_nonneg (h0 i))
    (fun i => ?_) (P.moments hθ hl)) (by
      rw [← he]; exact (hm.mul P.f_cont.measurable).aestronglyMeasurable)
  rw [← P.stage_mass i,← integral_const_mul]
  exact integral_mono (hi i) ((P.stage_int i).const_mul _) (hle i)

end OracleCount.RegularSecond.Parity.Plan
