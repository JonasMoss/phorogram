module
public import Penalised.FastScanTilt
public import Penalised.FastScanRecords
public import Penalised.FastScanReflection
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! The exponential maximum of Brownian motion with drift -1/2.
The deterministic tilt and running-record sums avoid a random-time tilt. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanRecords
open MeasureTheory Real Set Filter Topology ProbabilityTheory TauCeti.Probability
open OracleCount.Penalised.Local
open scoped NNReal

variable {s t T : ℝ}

private theorem start_ae : ∀ᵐ W : Path ∂wiener, W 0 = 0 :=
  wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero

theorem peak_moment (hT : 0 < T) (a : ℝ) :
    Integrable (fun W => exp (a * (peak 0 T W / √T))) wiener ∧
    (∫ W, exp (a * (peak 0 T W / √T)) ∂wiener) ≤ 2 * exp (a^2/2) := by
  let r : ℝ≥0 := ⟨T,hT.le⟩
  let B := fun t : ℝ≥0 => fun W : Path => W t - W 0
  have hB : IsPreBrownianReal B wiener := by
    simpa only [B, zero_add, NNReal.coe_zero] using
      wiener_brownian.toIsPreBrownianReal.shift 0
  have hm (t : ℝ≥0) : StronglyMeasurable (B t) :=
    (show Measurable (B t) from
      (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).stronglyMeasurable
  have hc (W : Path) : Continuous (B · W) := by unfold B; fun_prop
  have h := ScanReflection.max_moment (hB.isFilteredPreBrownianReal_natural hm)
    hc (fun W => by simp [B]) (T := r) hT a
  have e : (fun W => exp (a * (peak 0 T W / √T))) =ᵐ[wiener]
      (fun W => exp (a * (processRunningMax B r W / √(r:ℝ)))) := by
    filter_upwards [start_ae] with W hw
    have eq : peak 0 T W = processRunningMax B r W := by
      apply le_antisymm
      · refine peak_le W hT.le fun x hx => ?_
        have hle := le_processRunningMax_of_mem_Icc (hc W)
          (show (⟨x,hx.1⟩ : ℝ≥0) ∈ Icc 0 r from ⟨bot_le,hx.2⟩)
        change W x - W 0 ≤ processRunningMax B r W at hle
        simpa [B,hw] using hle
      obtain ⟨x,hx,hx'⟩ := exists_mem_Icc_eq_processRunningMax (hc W) r
      rw [← hx']
      simpa [B,hw] using le_peak W 0 x.val_nonneg (show (x:ℝ) ≤ T from hx.2)
    rw [eq]
    rfl
  exact ⟨h.1.congr e.symm, (integral_congr_ae e).trans_le h.2⟩

theorem peak_exp (hT : 0 < T) (a : ℝ) :
    Integrable (fun W => exp (a * peak 0 T W)) wiener := by
  refine (peak_moment hT (a*√T)).1.congr (Eventually.of_forall fun W => ?_)
  dsimp
  rw [mul_assoc, mul_div_cancel₀ _ (sqrt_pos.mpr hT).ne']

private theorem peak_cmp (W : Path) (hs : 0 ≤ s) (hst : s ≤ T) (c : ℝ) (hc : c ≤ 1) :
    peak c s W ≤ peak 0 T W + T := by
  refine peak_le W hs fun x hx => ?_
  have ht := hx.2.trans hst
  linarith [le_peak W 0 hx.1 ht, mul_le_mul_of_nonneg_right hc hx.1]

theorem peak_integrable (hT : 0 < T) (hs : 0 ≤ s) (hst : s ≤ T)
    (c : ℝ) (hc : c ≤ 1) : Integrable (peak c s) wiener := by
  refine ((peak_exp hT 1).add (integrable_const T)).mono_nonneg
    (measurable_peak ..).aestronglyMeasurable ?_ ?_
  · filter_upwards [start_ae] with W hw
    simpa [hw] using peak_mono W c le_rfl hs
  filter_upwards with W
  simp only [Pi.add_apply, one_mul]
  exact (peak_cmp W hs hst c hc).trans (add_le_add (show peak 0 T W ≤ exp (peak 0 T W) by linarith [add_one_le_exp (peak 0 T W)]) le_rfl)

private theorem peak_neg (W : Path) (hs : 0 ≤ s) (hst : s ≤ T) :
    peak (-1/2) s W ≤ peak 0 T W := by
  refine peak_le W hs fun x hx => ?_
  linarith [le_peak W 0 hx.1 (hx.2.trans hst),hx.1]

private theorem shifted_peak (W : Path) (_hs : 0 ≤ s) (hst : s ≤ t) :
    peak (-1/2) s (W + probe t) = peak (1/2) s W := by
  unfold peak
  apply iSup_congr
  intro x
  simp only [add_apply, probe, ContinuousMap.coe_mk,
    max_eq_left x.2.1, min_eq_left (x.2.2.trans hst)]
  ring

private theorem exp_dom (W : Path) {x y : ℝ}
    (hy : 0 ≤ y) (hx : x ≤ peak 0 T W) (hy' : y ≤ peak 0 T W) :
    ‖exp x * y‖ ≤ exp (2 * peak 0 T W) := by
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le hy), two_mul, exp_add]
  exact mul_le_mul (exp_le_exp.mpr hx)
    (by linarith [add_one_le_exp (peak 0 T W)]) hy (exp_pos _).le

private theorem record_step (hs : 0 ≤ s) (hst : s < t) :
    let D := fun W : Path =>
      exp (W t + (-1/2) * t) * (peak (-1/2) t W - peak (-1/2) s W)
    Integrable D wiener ∧
      (∫ W, D W ∂wiener) =
      (∫ W, peak (1/2) t W ∂wiener) - (∫ W, peak (1/2) s W ∂wiener) := by
  intro D
  have ht := hs.trans_lt hst
  have md : Measurable D := (measurable_exp.comp
      ((ContinuousMap.measurable_eval _).add measurable_const)).mul
        ((measurable_peak ..).sub (measurable_peak ..))
  have hi : Integrable D wiener := by
    refine (peak_exp ht 2).mono' md.aestronglyMeasurable ?_
    filter_upwards [start_ae] with W hw
    apply exp_dom W (sub_nonneg.mpr (peak_mono W _ hs hst.le))
    · exact (le_peak W _ ht.le le_rfl).trans (peak_neg W ht.le le_rfl)
    exact (sub_le_self _ (by simpa [hw] using peak_mono W (-1/2) le_rfl hs)).trans
      (peak_neg W ht.le le_rfl)
  refine ⟨hi, ?_⟩
  let f := fun W => peak (-1/2) t W - peak (-1/2) s W
  have mf : Measurable f := (measurable_peak ..).sub (measurable_peak ..)
  have e : (fun W => f (W + probe t)) = fun W => peak (1/2) t W - peak (1/2) s W := by
    funext W
    exact congrArg₂ (· - ·) (shifted_peak W ht.le le_rfl) (shifted_peak W hs hst.le)
  have e' : D = fun W => exp (W t - t/2) * f W := by
    funext W
    unfold D f
    rw [show W t + -1/2*t = W t - t/2 by ring]
  have it := peak_integrable ht ht.le le_rfl (1/2) (by norm_num)
  have is' := peak_integrable ht hs hst.le (1/2) (by norm_num)
  rw [e'] at hi ⊢
  rw [ScanTilt.ramp ht f mf hi (by rw [e]; exact it.sub is'),e, integral_sub it is']

theorem integral_records (hT : 0 < T) (n : ℕ) :
    (∫ W, records (-1/2) T n W ∂wiener) = ∫ W, peak (1/2) T W ∂wiener := by
  unfold records
  have h (i : ℕ) (hi : i ∈ Finset.range (n+1)) :=
    record_step (step hT hi).1 (step hT hi).2.1
  rw [integral_finsetSum _ (fun i hi => (h i hi).1)]
  refine (Finset.sum_congr rfl (fun i hi => (h i hi).2)).trans ?_
  rw [Finset.sum_range_sub (fun i => ∫ W, peak (1/2) (grid T n i) W ∂wiener)]
  have h0 : (∫ W : Path, W 0 ∂wiener) = 0 :=
    wiener_brownian.toIsPreBrownianReal.integral_eval 0
  simp [h0]

/-- A deterministic-time change of measure on each record increment
turns the exponential maximum into an ordinary maximum with positive drift. -/
theorem exponential_peak (hT : 0 < T) :
    (∫ W, exp (peak (-1/2) T W) ∂wiener) =
      1 + ∫ W, peak (1/2) T W ∂wiener := by
  have hd : ∀ n, ∀ᵐ W ∂wiener,
      ‖records (-1/2) T n W‖ ≤ exp (2 * peak 0 T W) := by
    intro n
    filter_upwards [start_ae] with W hw
    obtain ⟨h₁,h₂⟩ := records_bound W (-1/2) hT n
    rw [Real.norm_of_nonneg h₁]
    refine h₂.trans ?_
    have hp := peak_neg W hT.le le_rfl
    rw [hw, sub_zero, two_mul, exp_add]
    exact mul_le_mul (exp_le_exp.mpr hp) (by linarith [add_one_le_exp (peak 0 T W)])
      (by simpa [hw] using peak_mono W (-1/2) le_rfl hT.le) (exp_pos _).le
  have hl := tendsto_integral_of_dominated_convergence _
    (fun n => (measurable_records (-1/2) T n).aestronglyMeasurable)
    (peak_exp hT 2) hd (Eventually.of_forall (fun W => records_limit W (-1/2) hT))
  have hi : Integrable (fun W => exp (peak (-1/2) T W)) wiener := by
    refine (peak_exp hT 1).mono_nonneg
      (measurable_exp.comp (measurable_peak ..)).aestronglyMeasurable
      (Eventually.of_forall fun _ => (exp_pos _).le) ?_
    filter_upwards with W
    rw [one_mul]
    exact exp_le_exp.mpr (peak_neg W hT.le le_rfl)
  have hz : (fun W : Path => exp (W 0)) =ᵐ[wiener] (fun _ => (1:ℝ)) :=
    start_ae.mono fun W hw => by simp [hw]
  rw [integral_sub hi ((integrable_const _).congr hz.symm),
    integral_congr_ae hz, integral_const] at hl
  simp only [integral_records hT, probReal_univ, one_smul] at hl
  linarith [tendsto_nhds_unique hl tendsto_const_nhds]

/-- One endpoint factor in the local two-endpoint scan. -/
def factor (T : ℝ) := ∫ W, exp (peak (-1/2) T W) ∂wiener

theorem factor_bounds (hT : 0 < T) :
    1 + T/2 ≤ factor T ∧ factor T ≤ 1 + T/2 + 2 * exp (1/2) * √T := by
  unfold factor
  rw [exponential_peak hT]
  have hi := peak_integrable hT hT.le le_rfl (1/2) (by norm_num)
  have hu := peak_integrable hT hT.le le_rfl 0 (by norm_num)
  have hb := wiener_brownian.toIsPreBrownianReal
  let t : ℝ≥0 := ⟨T,hT.le⟩
  have he : Integrable (fun W : Path => W T) wiener := hb.integrable_eval t
  have hz : (∫ W : Path, W T ∂wiener) = 0 := hb.integral_eval t
  constructor
  · have h := integral_mono (he.add (integrable_const ((1:ℝ)/2*T))) hi
      (fun W => le_peak W (1/2) hT.le le_rfl)
    simp only [Pi.add_apply, integral_add he (integrable_const _), hz, integral_const,
      probReal_univ, one_smul] at h
    linarith
  have h : (∫ W, peak 0 T W ∂wiener) / √T ≤ 2 * exp (1/2) := by
    obtain ⟨hm,hb'⟩ := peak_moment hT 1
    simp only [one_mul,one_pow] at hm hb'
    rw [← integral_div]
    refine (integral_mono (hu.div_const _) hm ?_).trans hb'
    intro W
    exact le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)
  have h' : peak (1/2) T ≤ peak 0 T + (fun _ => T/2) := by
    intro W
    refine peak_le W hT.le fun x hx => ?_
    simp only [Pi.add_apply]
    linarith [le_peak W 0 hx.1 hx.2,hx.2]
  have h₁ := integral_mono hi (hu.add (integrable_const _)) h'
  simp only [Pi.add_apply, integral_add hu (integrable_const _), integral_const,
    probReal_univ, one_smul] at h₁
  linarith [(div_le_iff₀ (sqrt_pos.mpr hT)).mp h]

theorem factor_limit : Tendsto (fun T => factor T / T) atTop (𝓝 (1/2)) := by
  have h : Tendsto (fun T : ℝ => 1/2 + 1/T + 2*exp (1/2) / √T) atTop (𝓝 (1/2)) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ)/2)).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_id)).add
        ((tendsto_const_nhds (x := 2*exp (1/2))).div_atTop tendsto_sqrt_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact (le_div_iff₀ hT).mpr (by linarith [(factor_bounds hT).1])
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  refine (div_le_div_of_nonneg_right (factor_bounds hT).2 hT.le).trans_eq ?_
  have hp := sqrt_pos.mpr hT
  field_simp
  linarith [congrArg (fun x => x * exp (1/2)) (sq_sqrt hT.le)]

/-- The square of the endpoint factor on a box of rescaled side S,
with frozen interval length d. -/
theorem square_limit {d : ℝ} (hd : 0 < d) :
    Tendsto (fun S : ℝ => (factor (S/d))^2 / S^2) atTop (𝓝 (1/(4*d^2))) := by
  have h := ((factor_limit.comp (tendsto_id.atTop_div_const hd)).div_const d).pow 2
  rw [show ((1:ℝ)/2/d)^2 = 1/(4*d^2) by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with S hS
  simp only [Function.comp_apply, id_eq]
  field_simp

end OracleCount.Penalised.Extreme.Fast.ScanRecords
