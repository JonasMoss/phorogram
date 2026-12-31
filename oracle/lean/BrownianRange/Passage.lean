module

public import BrownianRange.Crossing
public import TauCeti.Probability.Distributions.Levy.Basic
import TauCeti.Probability.Distributions.Levy.Transforms
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-! # The first time a Brownian path reaches the line m + ds

`pass_law`: on the event that the line is reached the time has density
m/√(2π s³) e^{-(m+ds)²/(2s)}. The Laplace transforms agree. -/

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open Penalised.Local (Path wiener wiener_brownian)

variable {d m s : ℝ} {W : Path}

/-- The path started at zero, less the line. -/
def lift (d : ℝ) (s : ℝ≥0) (W : Path) : ℝ := driftedBrownian (-d) 1 (fun s W => W s - W 0) s W

theorem lift_eq (d : ℝ) (s : ℝ≥0) (W : Path) : lift d s W = W s - W 0 - d*s := by
  rw [lift, driftedBrownian_apply]; ring

/-- The first passage time; zero if there is none. -/
def pass (d m : ℝ) (W : Path) : ℝ≥0 := (levelPassageTime (lift d) m W).untopD 0

private theorem lift_cont (d : ℝ) (W : Path) : Continuous (lift d · W) := by
  simp only [lift_eq]
  exact ((W.continuous.comp NNReal.continuous_coe).sub continuous_const).sub (by fun_prop)

private theorem lift_meas (d : ℝ) (s : ℝ≥0) : Measurable (lift d s) := by
  simp only [funext (lift_eq d s)]
  exact ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).sub_const _

private theorem level_meas (d m : ℝ) : Measurable (levelPassageTime (lift d) m) :=
  measurable_levelPassageTime (lift_meas d) (lift_cont d) m

theorem pass_meas (d m : ℝ) : Measurable (pass d m) := (level_meas d m).untopD 0

theorem reach_iff (hm : 0 < m) (h0 : W 0 = 0) :
    W ∈ Reach d m ↔ levelPassageTime (lift d) m W < ⊤ := by
  constructor
  · rintro ⟨s, hs⟩
    refine lt_of_le_of_lt (Function.hittingAfter_le_of_mem (t := s) bot_le ?_) (WithTop.coe_lt_top s)
    rw [mem_Ici, lift_eq, h0, sub_zero]; exact hs
  · intro h
    have h3 := (levelPassageTime_spec_of_lt_top (lift_cont d W) (by simp [lift_eq, hm.le]) h).1
    refine ⟨pass d m W, ?_⟩
    rw [lift_eq, h0, sub_zero] at h3
    exact h3.ge

theorem pass_spec (hm : 0 < m) (h0 : W 0 = 0) (h : W ∈ Reach d m) :
    0 ≤ (pass d m W : ℝ) ∧ m ≤ W (pass d m W) - d * pass d m W := by
  have h3 := (levelPassageTime_spec_of_lt_top (lift_cont d W) (by simp [lift_eq, hm.le])
    ((reach_iff hm h0).1 h)).1
  rw [lift_eq, h0, sub_zero] at h3
  exact ⟨(pass d m W).2, h3.ge⟩

theorem reach_meas (d m : ℝ) : MeasurableSet (Reach d m) := by
  have e : Reach d m = ⋃ n : ℕ, {W : Path | m ≤ dmax W d n} := by
    ext W
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨⌈(s:ℝ)⌉₊, ?_⟩
      have := le_dmax W.continuous d s.2 (Nat.le_ceil (s:ℝ))
      simp only [NNReal.val_eq_coe] at this
      linarith
    · rintro ⟨n, hn⟩
      obtain ⟨s, hs, he⟩ := dmax_attained W.continuous d (Nat.cast_nonneg n)
      exact ⟨⟨s, hs.1⟩, by rw [he] at hn; exact hn⟩
  rw [e]
  refine MeasurableSet.iUnion fun n => measurableSet_le measurable_const ?_
  exact (dmax_continuous (F := fun W : Path => (W : ℝ → ℝ)) (by unfold Function.uncurry; fun_prop)
    continuous_const _).measurable

private def tilt (d m x : ℝ) : ℝ := exp (-(d*m) - d^2/2*x)

private theorem tilt_meas (d m : ℝ) : Measurable fun x => ENNReal.ofReal (tilt d m x) := by
  unfold tilt; fun_prop

private theorem tilt_exp (hd : 0 < d) (hm : 0 < m) {l : ℝ} (hl : 0 ≤ l) :
    ∫ x, tilt d m x * exp (-l*x) ∂levyMeasure 0 (m^2) = exp (m*(-d - √(d^2+2*l))) := by
  have h (x : ℝ) : tilt d m x * exp (-l*x) = exp (-(d*m)) * exp (-(l+d^2/2)*id x) := by
    rw [tilt, ← exp_add, ← exp_add]; congr 1; simp only [id]; ring
  simp only [h]
  rw [integral_const_mul]
  have := mgf_id_levyMeasure (pow_pos hm 2) 0 (t := -(l+d^2/2)) (by have := sq_nonneg d; linarith)
  rw [mgf] at this
  rw [this, ← exp_add, show -2*m^2*(-(l+d^2/2)) = m^2*(d^2+2*l) by ring, sqrt_mul (sq_nonneg m),
    sqrt_sq hm.le]
  congr 1; ring

private theorem law (hd : 0 < d) (hm : 0 < m) :
    (wiener.restrict {W | levelPassageTime (lift d) m W < ⊤}).map (pass d m) =
      ((levyMeasure 0 (m^2)).withDensity fun x => ENNReal.ofReal (tilt d m x)).map Real.toNNReal := by
  have hS : MeasurableSet {W | levelPassageTime (lift d) m W < ⊤} :=
    measurableSet_lt (level_meas d m) measurable_const
  have := isProbabilityMeasure_levyMeasure (pow_pos hm 2) 0
  have hpos := ae_lt_levyMeasure 0 (m^2)
  have hfin : IsFiniteMeasure ((levyMeasure 0 (m^2)).withDensity fun x => ENNReal.ofReal (tilt d m x)) := by
    refine isFiniteMeasure_withDensity_ofReal ?_
    refine (integrable_const (1:ℝ)).mono' (by unfold tilt; fun_prop) ?_ |>.2
    filter_upwards [hpos] with x hx
    rw [tilt, Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    have := mul_pos hd hm
    have : 0 ≤ d^2/2*x := by positivity
    linarith
  refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun l hl => ?_
  rw [integral_map (pass_meas d m).aemeasurable (by fun_prop),
    integral_map measurable_real_toNNReal.aemeasurable (by fun_prop), ← integral_indicator hS,
    integral_withDensity_eq_integral_toReal_smul (tilt_meas d m) (by simp)]
  have h1 := (((wiener_brownian.toIsPreBrownianReal.shift 0).isFilteredPreBrownianReal_natural
    fun t => ((ContinuousMap.measurable_eval _).sub
      (ContinuousMap.measurable_eval _)).stronglyMeasurable)
    ).integral_indicator_exp_neg_mul_levelPassageTime_driftedBrownian
      (fun W => ((W.continuous.comp (NNReal.continuous_coe.comp
        (continuous_const.add continuous_id))).sub continuous_const)) (fun W => by simp) (-d) hm hl
  have e : driftedBrownian (-d) 1 (fun (t : ℝ≥0) (W : Path) => W ((0+t : ℝ≥0):ℝ) - W ((0:ℝ≥0):ℝ)) =
      lift d := by
    funext s W; simp [lift]
  rw [e, neg_sq] at h1
  refine Eq.trans ?_ (h1.trans ?_)
  · rfl
  · rw [← tilt_exp hd hm hl]
    refine integral_congr_ae ?_
    filter_upwards [hpos] with x hx
    rw [ENNReal.toReal_ofReal (show 0 ≤ tilt d m x from (exp_pos _).le), Real.coe_toNNReal _ hx.le, smul_eq_mul]

/-- The density of the first time at which the path reaches m + ds. -/
def dens (d m s : ℝ) : ℝ := m/√(2*π) * s^(-(3/2:ℝ)) * exp (-((m+d*s)^2/(2*s)))

theorem pass_law (hd : 0 < d) (hm : 0 < m) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ W in Reach d m, g (pass d m W) ∂wiener = ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (dens d m s) * g s := by
  have h1 : ∫⁻ W in Reach d m, g (pass d m W) ∂wiener =
      ∫⁻ W in {W | levelPassageTime (lift d) m W < ⊤}, g (pass d m W) ∂wiener := by
    refine setLIntegral_congr ?_
    filter_upwards [start_zero] with W hW
    exact reach_iff hm hW
  have hl : Measurable (levyPDF 0 (m^2)) := by
    rw [funext (levyPDF_eq_ofReal 0 (m^2))]
    exact ENNReal.measurable_ofReal.comp (measurable_levyPDFReal _ _)
  have hg' : Measurable fun x : ℝ≥0 => g x := hg.comp NNReal.continuous_coe.measurable
  rw [h1, ← lintegral_map (f := fun x : ℝ≥0 => g x) hg' (pass_meas d m), law hd hm,
    lintegral_map hg' measurable_real_toNNReal,
    lintegral_withDensity_eq_lintegral_mul _ (tilt_meas d m)
      (g := fun x => g (x.toNNReal:ℝ)) (hg'.comp measurable_real_toNNReal),
    levyMeasure_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _
      hl
      ((tilt_meas d m).mul (show Measurable fun x : ℝ => g (x.toNNReal:ℝ) from
        hg'.comp measurable_real_toNNReal)),
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun x => ?_
  by_cases hx : 0 < x
  · rw [indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx)]
    simp only [Pi.mul_apply, Real.coe_toNNReal _ hx.le]
    rw [← mul_assoc, levyPDF_eq_ofReal, ← ENNReal.ofReal_mul (levyPDFReal_nonneg _ _ _),
      levyPDFReal_of_lt hx]
    congr 2
    have he : -((m+d*x)^2/(2*x)) = -m^2/(2*x) + (-(d*m) - d^2/2*x) := by field_simp; ring
    rw [sub_zero, sqrt_div (sq_nonneg m), sqrt_sq hm.le, tilt, dens, he, exp_add]
    ring
  · rw [indicator_of_notMem (show x ∉ Ioi (0:ℝ) from hx)]
    simp [levyPDF_eq_ofReal, levyPDFReal_of_le (not_lt.1 hx)]

end OracleCount.BrownianRange
