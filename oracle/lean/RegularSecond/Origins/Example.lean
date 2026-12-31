module

public import RegularSecond.Origins.Main
import Mathlib.Tactic

/-! # An example for the rule with finitely many origins

The density 6x(1-x) on [0,1], zero elsewhere, as a density on ℝ. Its slope jumps by 6 at 0 and at 1. -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Origins

def bump : ℝ → ℝ := (Icc (0:ℝ) 1).indicator fun x => 6*x*(1-x)
def bumpSlope : ℝ → ℝ := (Icc (0:ℝ) 1).indicator fun x => 6-12*x

theorem bump_max : bump = fun x => max 0 (6*x*(1-x)) := by
  funext x
  by_cases h : x ∈ Icc (0:ℝ) 1
  · rw [bump, indicator_of_mem h, max_eq_right]
    exact mul_nonneg (by linarith [h.1]) (by linarith [h.2])
  · rw [bump, indicator_of_notMem h, max_eq_left]
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h <;> nlinarith

theorem bump_cont : Continuous bump := by rw [bump_max]; fun_prop

theorem slope_deriv {x : ℝ} (h0 : x ≠ 0) (h1 : x ≠ 1) : HasDerivAt bump (bumpSlope x) x := by
  by_cases h : x ∈ Icc (0:ℝ) 1
  · have h' : x ∈ Ioo (0:ℝ) 1 := ⟨h.1.lt_of_ne' h0, h.2.lt_of_ne h1⟩
    rw [bumpSlope, indicator_of_mem h]
    have hd : HasDerivAt (fun x : ℝ => 6*x*(1-x)) (6-12*x) x := by
      have := ((hasDerivAt_id x).const_mul 6).mul ((hasDerivAt_id x).const_sub 1)
      refine this.congr_deriv ?_
      simp only [id]; ring
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds h'.1 h'.2] with y hy using indicator_of_mem hy _
  · rw [bumpSlope, indicator_of_notMem h]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with y hy using indicator_of_notMem hy _

theorem cut_memLp {u : ℝ → ℝ} (hu : Continuous u) {K : ℝ} (hK : ∀ x ∈ Icc (0:ℝ) 1, |u x| ≤ K) :
    MemLp ((Icc (0:ℝ) 1).indicator u) 2 volume := by
  refine (memLp_indicator_iff_restrict (μ := volume) (s := Icc (0:ℝ) 1)
    measurableSet_Icc.nullMeasurableSet).mpr ?_
  refine MemLp.of_bound hu.aestronglyMeasurable K ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hK x hx

theorem slope_int : Integrable bumpSlope :=
  ((by fun_prop : Continuous fun x : ℝ => 6-12*x).continuousOn.integrableOn_Icc).integrable_indicator
    measurableSet_Icc

theorem bump_line : LineH1 univ bump bumpSlope where
  outside x hx := (hx (mem_univ x)).elim
  nonneg x := indicator_nonneg (fun x hx => mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])) x
  integrable := ((by fun_prop : Continuous fun x : ℝ => 6*x*(1-x)).continuousOn.integrableOn_Icc).integrable_indicator
    measurableSet_Icc
  mass := by
    rw [bump, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    rw [intervalIntegral.integral_congr (g := fun x => 6*x-6*x^2) fun x _ => by ring]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num
  sq := cut_memLp (K := 6) (by fun_prop) fun x hx => abs_le.mpr
    ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
  slope := cut_memLp (K := 6) (by fun_prop) fun x hx => abs_le.mpr
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  ftc x _ y _ := by
    refine (integral_eq_of_hasDerivAt_off_countable bump bumpSlope (s := {0,1}) (by simp)
      bump_cont.continuousOn (fun z hz => ?_) slope_int.intervalIntegrable).symm
    have h := hz.2
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
    exact slope_deriv h.1 h.2

theorem bump_half : HalfSmooth univ bumpSlope := by
  refine ⟨216, fun t ht => ?_⟩
  let g : ℝ → ℝ := fun x => (Icc (0:ℝ) 1).indicator (fun _ => 144*t^2) x +
    (Icc (-t) 0).indicator (fun _ => 36) x + (Icc (1-t) 1).indicator (fun _ => 36) x
  have i1 : Integrable ((Icc (0:ℝ) 1).indicator fun _ => 144*t^2) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have i2 (a b : ℝ) : Integrable ((Icc a b).indicator fun _ => (36:ℝ)) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hs : ∀ x, (bumpSlope (x+t) - bumpSlope x)^2 ≤ g x := by
    intro x
    simp only [g, bumpSlope, indicator_apply, mem_Icc]
    have := ht.1; have := ht.2
    split_ifs <;> first
      | nlinarith [sq_nonneg t]
      | (exfalso; simp only [not_and_or, not_le] at *; grind)
  rw [Measure.restrict_univ]
  have i3 : Integrable g := (i1.add (i2 (-t) 0)).add (i2 (1-t) 1)
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) i3 (ae_of_all _ hs)).trans ?_
  have e : ∫ x, g x = 144*t^2 + 36*t + 36*t := by
    have e1 := integral_add (i1.add (i2 (-t) 0)) (i2 (1-t) 1)
    simp only [Pi.add_apply] at e1
    rw [integral_add i1 (i2 (-t) 0)] at e1
    refine e1.trans ?_
    simp only [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, measureReal_def,
      Real.volume_Icc]
    rw [ENNReal.toReal_ofReal, ENNReal.toReal_ofReal, ENNReal.toReal_ofReal] <;> linarith [ht.1]
  rw [e]
  nlinarith [ht.1, ht.2]

/-- For 6x(1-x) and the three origins 0, 1/(3m) and 2/(3m), the rule matches hindsight over all widths 1/m
and these origins up to o(γ). -/
theorem bump_regret :
    Tendsto (fun n => (∫ X, selected (q := 2) (fun m p => p.val/(3*m:ℝ)) bump X -
        bestLoss (grids (q := 2) fun m p => p.val/(3*m:ℝ)) bump X ∂sampleLaw bump n) /
      lineScale bump bumpSlope n) atTop (𝓝 0) :=
  (finite_origins _ (fun m => by simp) bump_line bump_half).1

end OracleCount.RegularSecond.Aggregate.Origins
