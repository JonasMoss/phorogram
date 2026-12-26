module
public import Penalised.FastScanCapped
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! Uniform upper tails for increments and absolute heights of a Wiener
path. The scan covers all durations above the minimum, including long bins. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanUniform
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open ScanBlocks ScanReflection OracleCount.Penalised.Local
open scoped NNReal

variable {τ a u q L : ℝ}

theorem any_width (ha : 0 ≤ a) (hτ : 0 < τ) (hu : 2 ≤ u) (hq : 0 < q) :
    wiener.real (scan (hit u) a τ q) ≤ τ/q * (4*(scanConst*u^3*exp (-(u^2)/2))) := by
  have hm := scaledPath_aemeasurable wiener_brownian ha hq
  have hs := wiener_scan hu 0 (τ/q) 1 le_rfl (div_pos hτ hq) le_rfl
  rw [div_one] at hs
  refine le_trans ?_ hs
  unfold Measure.real
  conv_rhs => rw [← scaledPath_map wiener_brownian ha hq,
    Measure.map_apply_of_aemeasurable hm (ScanCapped.scan_meas ..)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [scaledPath_ae wiener_brownian ha hq] with W hw h
  obtain ⟨s,d,hs,hd,he,hh⟩ := h
  have hd' := hq.trans_le hd
  have hx := div_nonneg (sub_nonneg.mpr hs) hq.le
  have hy : 1 ≤ d/q := (one_le_div hq).mpr hd
  refine ⟨(s-a)/q,d/q,hx,hy,?_,?_⟩
  · rw [zero_add,← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hq.le
  have hz := add_nonneg hx (zero_le_one.trans hy)
  change u * √d < |W (s+d) - W s| at hh
  simp only [hit,mem_ofPred_eq,hw _ hx,hw _ hz,
    Real.coe_toNNReal _ (ha.trans hs),
    Real.coe_toNNReal _ (add_nonneg (ha.trans hs) hd'.le),mul_add,
    mul_div_cancel₀ _ hq.ne',← add_assoc,add_sub_cancel,← sub_div,sub_sub_sub_cancel_right,
    abs_div,abs_of_nonneg (sqrt_nonneg _),sqrt_div hd'.le,← mul_div_assoc]
  exact div_lt_div_of_pos_right hh (sqrt_pos.mpr hq)

def cap (L : ℝ) := √(L + 24*log L)

def bad (a τ L : ℝ) := scan (hit (cap L)) a τ (width L)

theorem bad_meas (a τ L : ℝ) : MeasurableSet (bad a τ L) := ScanCapped.scan_meas ..

theorem cap_outside {W : Path} (h : W ∉ bad a τ L) {s t : ℝ}
    (hs : a ≤ s) (ht : t ≤ a+τ) (hd : width L ≤ t-s) :
    |(W t-W s)/√(t-s)| ≤ cap L := by
  have hp := lt_of_lt_of_le (exp_pos _) hd
  rw [abs_div,abs_of_nonneg (sqrt_nonneg _),div_le_iff₀ (sqrt_pos.mpr hp)]
  exact le_of_not_gt fun he => h ⟨s,t-s,hs,hd,by rwa [add_sub_cancel],by
    simp only [hit,mem_ofPred_eq,add_sub_cancel]
    exact he⟩

theorem cap_sq (hL : 4 ≤ L) : (cap L)^2 = L+24*log L := by
  have hp := log_nonneg (show 1 ≤ L by linarith)
  rw [cap,sq_sqrt (by linarith)]

theorem cap_ge (hL : 4 ≤ L) : 2 ≤ cap L := by
  have hp := log_nonneg (show 1 ≤ L by linarith)
  rw [cap,le_sqrt (by norm_num) (by linarith)]
  linarith

theorem cap_le (hL : 4 ≤ L) : cap L ≤ 5*L := by
  have hp := log_le_sub_one_of_pos (by linarith : 0 < L)
  rw [cap,sqrt_le_iff]
  constructor <;> nlinarith

private theorem exp_cancel (hL : 4 ≤ L) :
    exp (-((cap L)^2)/2) / width L ≤ 1 / L^11 := by
  have h := log_nonneg (show 1 ≤ L by linarith)
  rw [cap_sq hL,width,← exp_sub,← exp_log (pow_pos (by linarith : 0 < L) 11),
    one_div,← exp_neg,exp_le_exp,log_pow]
  push_cast
  linarith


theorem scan_tail (ha : 0 ≤ a) (hτ : 0 < τ) (hL : 4 ≤ L) :
    wiener.real (bad a τ L) ≤ 500 * scanConst * τ / L^8 := by
  have hp : 0 < L := by linarith
  have hc : 0 ≤ cap L := (by norm_num : (0:ℝ) ≤ 2).trans (cap_ge hL)
  have hA : 0 ≤ scanConst := by unfold scanConst;positivity
  have hw : 0 < width L := exp_pos _
  refine (any_width ha hτ (cap_ge hL) hw).trans ?_
  calc
    _ = 4 * scanConst * τ * (cap L)^3 * (exp (-((cap L)^2)/2) / width L) := by ring
    _ ≤ 4 * scanConst * τ * (5*L)^3 * (1 / L^11) := by
      refine mul_le_mul ?_ (exp_cancel hL) (by positivity) (by positivity)
      gcongr
      exact cap_le hL
    _ = _ := by field_simp; ring

theorem eventual_scan :
    ∀ᶠ L : ℝ in atTop, ∀ a τ : ℝ, 0 ≤ a → 0 < τ →
      wiener.real (bad a τ L) ≤ τ / L^6 := by
  filter_upwards [eventually_ge_atTop (4:ℝ),
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).eventually (eventually_ge_atTop (500*scanConst))]
    with L hl h a τ ha ht
  have hp : 0 < L := by linarith
  refine (scan_tail ha ht hl).trans ?_
  calc
    _ ≤ L^2 * τ / L^8 := by gcongr
    _ = _ := by field_simp

def high (τ y : ℝ) := {W : Path | ∃ s ∈ Icc 0 τ, y * √τ < |W s|}

theorem high_meas (τ y : ℝ) : MeasurableSet (high τ y) := by
  refine IsOpen.measurableSet (isOpen_iff_forall_mem_open.mpr ?_)
  rintro W ⟨s,hs,he⟩
  exact ⟨{p : Path | y * √τ < |p s|},fun p hp => ⟨s,hs,hp⟩,
    isOpen_lt continuous_const (by fun_prop),he⟩

theorem high_tail (hτ : 0 < τ) {y : ℝ} (hy : 0 ≤ y) :
    wiener.real (high τ y) ≤ 4 * exp (-(1/8)*y^2) := by
  let B := fun x : ℝ≥0 => fun W : Path => W (0+x.val) - W 0
  have hb : IsPreBrownianReal B wiener := wiener_brownian.toIsPreBrownianReal.shift 0
  have hm (x) : StronglyMeasurable (B x) :=
    ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).stronglyMeasurable
  have hc (W : Path) : Continuous (B · W) := by unfold B; fun_prop
  let T : ℝ≥0 := ⟨τ,hτ.le⟩
  obtain ⟨hi,hp⟩ := strip_moment (hb.isFilteredPreBrownianReal_natural hm)
    hc (fun W => by simp [B]) (T := T) (show 0 < T from hτ) (y/4)
  let E := {W | exp (y^2/4) ≤ exp (strip B T (y/4) W)}
  have hE : wiener.real E ≤ 4 * exp (-(1/8)*y^2) := by
    apply le_of_mul_le_mul_left _ (exp_pos (y^2/4))
    refine (mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ => (exp_pos _).le) hi _).trans (hp.trans_eq ?_)
    rw [mul_left_comm, ← exp_add]
    congr 2
    ring
  refine le_trans ?_ hE
  unfold Measure.real
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with W h0 h
  obtain ⟨s,hs,h⟩ := h
  have hz : W 0 = 0 := h0
  have aux (x t : ℝ) (hx : x ∈ Icc (0:ℝ) τ) (ht : t ∈ Icc (0:ℝ) τ)
      (hh : y * √τ < W t - W x) : W ∈ E := by
    have he := strip_controls hc (x := ⟨x,hx.1⟩) (y := ⟨t,ht.1⟩) (T := T) hx.2 ht.2 W
    simp only [B,zero_add,sub_sub_sub_cancel_right] at he
    apply exp_le_exp.mpr
    simp only [strip,B,zero_add]
    have ha := (le_div_iff₀ (sqrt_pos.mpr hτ)).mpr (hh.le.trans he)
    change y^2/4 ≤ y/4*(_ / √τ)
    nlinarith [mul_le_mul_of_nonneg_left ha hy]
  have hzero : (0:ℝ) ∈ Icc 0 τ := ⟨le_rfl,hτ.le⟩
  rcases lt_abs.mp h with h|h
  · exact aux 0 s hzero hs (by simpa only [hz,sub_zero] using h)
  exact aux s 0 hs hzero (by linarith)

theorem supremum (hτ : 0 < τ) (hL : 1 ≤ L) :
    wiener.real (high τ (√(48*log L))) ≤ 4/L^6 := by
  have hp := log_nonneg hL
  refine (high_tail hτ (sqrt_nonneg _)).trans_eq ?_
  rw [sq_sqrt (by positivity : 0 ≤ 48*log L),← exp_log (pow_pos (zero_lt_one.trans_le hL) 6),
    div_eq_mul_inv (4:ℝ),← exp_neg,log_pow]
  push_cast
  congr 2
  ring

end OracleCount.Penalised.Extreme.Fast.ScanUniform
