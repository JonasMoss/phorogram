module

public import BrownianC.OpenGrid
public import BrownianC.Extend
public import PseudoRegular.SegmentMoment
import Mathlib.Tactic

/-! # The mean with free ends has the same limit

The comparison on one path is averaged. The mean square of the largest move of W up to time L is
L times a finite number, by scaling and Fernique's theorem. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianC
open AlmostSure SharpRisk PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {S T L θ : ℝ}

/-- The optimum sees the path on [0,T] only, up to a constant. -/
theorem openOpt_congr {w w' : ℝ → ℝ} {c : ℝ} (h : ∀ t ∈ Icc 0 T, w t = w' t - c) :
    openOpt T w = openOpt T w' := by
  refine iInf_congr fun B => Finset.sum_congr rfl fun e he => ?_
  have hp := B.2.proper e he
  rw [openCost, openCost, h _ ⟨hp.1, hp.2.1.le.trans hp.2.2⟩, h _ ⟨hp.1.trans hp.2.1.le, hp.2.2⟩,
    sub_sub_sub_cancel_right]

omit [MeasurableSpace Ω] in
/-- The path after time S, started afresh. -/
theorem openOpt_shift (hS : 0 ≤ S) (ω : Ω) :
    openOpt T (path (fun t ω => W (S.toNNReal + t) ω - W S.toNNReal ω) ω) =
      openOpt T (fun t => path W ω (S+t)) := by
  refine openOpt_congr (c := W S.toNNReal ω) fun t ht => ?_
  simp only [path, Real.toNNReal_add hS ht.1]

/-- Stationarity. -/
theorem open_mean_shift (h : IsBrownianReal W P) (hS : 0 ≤ S) (hT : 0 < T) :
    Integrable (fun ω => openOpt T (fun t => path W ω (S+t))) P ∧
      ∫ ω, openOpt T (fun t => path W ω (S+t)) ∂P = ∫ ω, openOpt T (path W ω) ∂P := by
  have h1 := openOpt_integrable (h.shift S.toNNReal) hT
  have h2 := open_mean_eq (h.shift S.toNNReal) h hT
  simp only [openOpt_shift hS] at h1 h2
  exact ⟨h1, h2⟩

/-- Mean square of the largest move of W on [0,1]. -/
def moveSq (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : ℝ :=
  ∫ x, ‖x‖^2 ∂(P.map (brownianWindow W 0 1))

theorem window_sq (h : IsBrownianReal W P) (hL : 0 < L) :
    Integrable (fun ω => ‖windowMk h 0 L ω‖^2) P ∧
      ∫ ω, ‖windowMk h 0 L ω‖^2 ∂P = L * moveSq W P := by
  refine ⟨(windowMk_memLp h le_rfl hL 2 (by simp)).integrable_norm_pow (by simp), ?_⟩
  rw [← integral_map (f := fun x : C(unitInterval, ℝ) => ‖x‖^2)
    (windowMk_meas h 0 L).aemeasurable (by fun_prop), windowMk_law h le_rfl hL,
    integral_map (by fun_prop) (by fun_prop), moveSq, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq_sqrt hL.le]

theorem window_bound (h : IsBrownianReal W P) (hL : 0 < L) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 L, |path W ω t - path W ω 0| ≤ ‖windowMk h 0 L ω‖ := by
  filter_upwards [windowMk_ae h 0 L] with ω hω t ht
  let u : unitInterval := ⟨t/L, div_nonneg ht.1 hL.le, (div_le_one hL).2 ht.2⟩
  have h1 := hω u
  have h2 : 0 + L * u.val = t := by simp only [u]; field_simp; ring
  rw [h2] at h1
  rw [path, path, ← h1]
  exact (windowMk h 0 L ω).norm_coe_le_norm u

/-- The constant is at most the mean with free ends, plus terms that are small for T ≫ S ≫ 1. -/
theorem sharpC_le_open (h : IsBrownianReal W P) (hT : 0 < T) (hS : 0 < S) (hθ : 0 < θ) :
    sharpC * (T+2*S) ≤ (1+θ)^3 * ∫ ω, openOpt T (path W ω) ∂P +
      ((1+1/θ)^3 * (2*S)^3 / 6 + 8 * moveSq W P * (T+2*S) / S) := by
  have hL : 0 < T+2*S := by positivity
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨i1, m1⟩ := open_mean_shift h hS.le hT
  obtain ⟨i2, m2⟩ := window_sq h hL
  have i4 : Integrable (fun ω => (1+1/θ)^3 * (2*S)^3 / 6 + 8/S * ‖windowMk h 0 (T+2*S) ω‖^2) P :=
    (integrable_const _).add (i2.const_mul (8/S))
  have i3 := (i1.const_mul ((1+θ)^3)).add i4
  refine (sharpC_le_pin h hL).trans ((integral_mono_ae (pinOpt_integrable h _) i3 ?_).trans_eq ?_)
  · filter_upwards [window_bound h hL] with ω hω
    refine (pin_le_open hT hS hθ hω).trans_eq ?_
    simp only [endCost, Pi.add_apply]
    ring
  · simp only [Pi.add_apply]
    rw [integral_add (i1.const_mul _) i4,
      integral_add (integrable_const _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      m1, m2, integral_const, probReal_univ, one_smul]
    ring

/-- **Free ends do not change the limit.** -/
theorem open_tendsto (h : IsBrownianReal W P) :
    Tendsto (fun T : ℝ => (∫ ω, openOpt T (path W ω) ∂P) / T) atTop (𝓝 sharpC) := by
  refine tendsto_order.mpr ⟨fun v hv => ?_, fun v hv => ?_⟩
  · set K := moveSq W P
    have hK : 0 ≤ K := integral_nonneg fun _ => by positivity
    have h1 : Tendsto (fun θ : ℝ => (1+θ)^3 * v) (𝓝[>] 0) (𝓝 v) :=
      (Continuous.tendsto' (by fun_prop) 0 v (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨θ, h2, hθ⟩ := ((h1.eventually_lt_const hv).and self_mem_nhdsWithin).exists
    have hθ' : 0 < θ := hθ
    set g := sharpC - (1+θ)^3 * v
    have hg : 0 < g := sub_pos.2 h2
    let S := 16*K/g + 1
    have hS : 0 < S := by positivity
    have h3 : 8*K/S < g/2 := by
      rw [div_lt_iff₀ hS]
      have : g/2*S = 8*K + g/2 := by simp only [S]; field_simp; ring
      linarith
    let c := (1+1/θ)^3 * (2*S)^3 / 6 + 16*K
    have h4 : Tendsto (fun T : ℝ => c/T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [eventually_gt_atTop 0, h4.eventually_lt_const (half_pos hg)] with T hT h5
    have h6 := sharpC_le_open h hT hS hθ'
    have h7 : 8*K*(T+2*S)/S = 8*K/S*T + 16*K := by field_simp; ring
    have h8 : 8*K/S*T ≤ g/2*T := by gcongr
    have h9 : c < g/2*T := (div_lt_iff₀ hT).1 h5
    have h10 : 0 ≤ sharpC * (2*S) := mul_nonneg sharpC_nonneg (by positivity)
    have h11 : (1+θ)^3 * (v*T) < (1+θ)^3 * ∫ ω, openOpt T (path W ω) ∂P := by
      have : g*T = sharpC*T - (1+θ)^3*(v*T) := by simp only [g]; ring
      simp only [c] at h9
      linarith
    exact (lt_div_iff₀ hT).2 (lt_of_mul_lt_mul_left h11 (by positivity))
  · filter_upwards [(pin_tendsto h).eventually_lt_const hv, eventually_gt_atTop 0] with T h1 hT
    refine lt_of_le_of_lt ?_ h1
    exact div_le_div_of_nonneg_right (integral_mono (openOpt_integrable h hT)
      (pinOpt_integrable h T) fun ω => openOpt_le_pinOpt hT.le _) hT.le

end OracleCount.BrownianC
