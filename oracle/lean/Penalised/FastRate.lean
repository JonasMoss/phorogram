module
public import Penalised.FastLimit
import Mathlib.Tactic

/-! Explicit error rate in the calibrated noise estimate. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real Filter Topology MeasureTheory

variable {a A M J : ℝ} {w L d : ℕ → ℝ}

private theorem rounding_rate {L v : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hl : 1 ≤ L) (hv : 0 < v) (hx : level L (L^16) ≤ 2*L) :
    slack a A L v * √L ≤ 8*√(2*A/a) + 16*L*√(L/v) := by
  have hl0 : 0 < L := by linarith
  have hk : L^4 ≤ (mesh L : ℝ) := Nat.le_ceil _
  have hk0 : 0 < (mesh L : ℝ) := lt_of_lt_of_le (by positivity) hk
  let ρ := 2*A/(mesh L*a)
  let z := √(L/v)
  let c := √(2*A/a)
  have hz : 0 ≤ z := sqrt_nonneg _
  have hc : 0 ≤ c := sqrt_nonneg _
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have hρ' : ρ*L^2 ≤ c^2 := by
    unfold ρ c
    rw [sq_sqrt (by positivity)]
    field_simp
    exact (pow_le_pow_right₀ hl (by decide : 2 ≤ 4)).trans hk
  have hr : √(ρ+1/v)*L ≤ c + L*z := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),add_sq,mul_pow]
    have hzz : z^2 = L/v := sq_sqrt (by positivity)
    rw [hzz]
    have h1 : 1/v ≤ L/v := div_le_div_of_nonneg_right hl hv.le
    linarith only [hρ',mul_le_mul_of_nonneg_right h1 (sq_nonneg L),
      mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hc) (mul_nonneg hl0.le hz)]
  have h2 : √(2*level L (L^16)) ≤ 2*√L := by
    apply sqrt_le_iff.mpr
    rw [mul_pow,sq_sqrt hl0.le]
    exact ⟨by positivity,by linarith⟩
  have h3 : √(ρ+1/v)*√(2*level L (L^16))*√L ≤ 2*(c+L*z) := by
    calc
      _ ≤ √(ρ+1/v)*(2*√L)*√L := by gcongr
      _ = 2*(√(ρ+1/v)*L) := by
        rw [mul_assoc, mul_assoc,← sq,sq_sqrt hl0.le]; ring
      _ ≤ _ := by gcongr
  have h4 : 2*level L (L^16)/3/√v * √L ≤ 2*L*z := by
    rw [div_mul_eq_mul_div, mul_div_assoc,← sqrt_div hl0.le]
    exact mul_le_mul_of_nonneg_right (by linarith) hz
  change 4*(√(ρ+1/v)*√(2*level L (L^16)) + 2*level L (L^16)/3/√v)*√L ≤ 8*c + 16*L*z
  linarith only [h3,h4]

theorem threshold_bound {w L d v : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hr : Ready a A w L d v) (hl : 1 ≤ log L) (hx : level L (L^16) ≤ 2*L)
    (hc : tiltSize L v ≤ 1/2) :
    threshold a A L v ≤ L + (68+128*√(2*A/a))*log L + 260*L*√(L/v) := by
  have hl1 : 1 ≤ L := by linarith [hr.large]
  have hl0 : 0 < L := by linarith
  have hv : 0 < v := by linarith [hr.mass_min]
  have hlev : 0 < level L (L^16) := by
    unfold level; linarith [log_nonneg hr.overhead]
  have hsize : 2*level L (L^16) ≤ tiltSize L v ^ 2 * v := by
    unfold tiltSize
    rw [mul_pow,sq_sqrt (by positivity),mul_assoc,div_mul_cancel₀ _ hv.ne']
    linarith
  have hc0 : 0 < tiltSize L v := by unfold tiltSize; positivity
  have hb := (calibration hl1 hr.overhead hc0 hc hv hsize).2
  rw [log_pow] at hb
  push_cast at hb
  have hb' : base L v ≤ 2*√L := by
    unfold base cutoff
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt hl0.le,div_le_iff₀ (by linarith : 0 < 1-tiltSize L v)]
    unfold level at hx
    linarith [mul_le_mul_of_nonneg_right hc hl0.le]
  have hs : 0 ≤ slack a A L v := by unfold slack shift; positivity
  have hd : threshold a A L v ≤ base L v^2 + 16*(slack a A L v * √L) := by
    unfold threshold
    linarith only [mul_le_mul_of_nonneg_right hr.rounding hs,
      mul_le_mul_of_nonneg_right hb' hs]
  change base L v^2 ≤ L + 4*(16*log L+log L) + 2*(2*√(L/v))*L at hb
  linarith only [hd,hb,rounding_rate ha hA hl1 hv hx,
    mul_le_mul_of_nonneg_left hl (sqrt_nonneg (2*A/a))]

private theorem Dense.gap_le (h : Dense w) :
    ∀ᶠ n in atTop, gap w n ≤ 2*log n := by
  filter_upwards [h.positive, h.dense.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1),eventually_ge_atTop 1] with n hw hd hl hn
  change 1 ≤ log (n:ℝ) at hl
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hm := (le_div_iff₀ (by linarith : 0 < log (n:ℝ))).mp hd
  have hu := rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num : -(1/3:ℝ) ≤ 0)
  unfold gap
  have hn0 : 0 < (n:ℝ) := by linarith
  exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
    ((div_le_iff₀ hw).mpr (by linarith))) (by norm_num)

theorem Dense.count_large (h : Dense w) :
    ∀ᶠ n in atTop, gap w n ≤ countScale (gap w) n := by
  have hex := (Real.tendsto_exp_div_pow_atTop 4).comp
    (h.gap_top.atTop_div_const (by norm_num : (0:ℝ)<2))
  filter_upwards [h.gap_le,h.gap_top.eventually (eventually_gt_atTop 0),
    hex.eventually (eventually_ge_atTop 16),eventually_ge_atTop 1] with n hl hp he hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  change 16 ≤ exp (gap w n/2)/(gap w n/2)^4 at he
  have h1 : gap w n ^ 4 ≤ (n:ℝ) := by
    have h2 : exp (gap w n/2) ≤ n :=
      (exp_le_exp.mpr (by linarith : gap w n/2 ≤ log (n:ℝ))).trans_eq (exp_log hn0)
    linarith only [h2,(le_div_iff₀ (by positivity : 0 < (gap w n/2)^4)).mp he]
  have h3 : gap w n ^ 3 ≤ (n:ℝ)/gap w n := by
    rw [le_div_iff₀ hp]; linarith only [h1]
  refine le_trans ?_ (rpow_le_rpow (by positivity) h3 (by norm_num : (0:ℝ) ≤ 1/3))
  rw [← rpow_natCast,← rpow_mul hp.le]
  norm_num

def rate (w : ℕ → ℝ) (n : ℕ) := log (gap w n)/gap w n + √(log n/(n*w n))

theorem Dense.rate_zero (h : Dense w) : Tendsto (rate w) atTop (𝓝 0) := by
  unfold rate
  simpa [Pi.inv_apply] using (log_ratio h.gap_top).add h.dense.inv_tendsto_atTop.sqrt

private theorem compare_error {L d v r : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hm : 0 ≤ M) (hj : 0 ≤ J) (hl : 1 ≤ log L) (hl0 : 0 < L) (hd : L ≤ d)
    (hr : 0 ≤ r) (hz : √(L/v) ≤ √(4/a)*r)
    (ht : threshold a A L v/L ≤ 2)
    (ht' : threshold a A L v ≤ L + (68+128*√(2*A/a))*log L + 260*L*√(L/v)) :
    error a A M J L d v ≤
      (68+128*√(2*A/a)+260*√(4/a)+896*(4*A/a+2)+2*M+J)*(log L/L+r) := by
  let c := 68+128*√(2*A/a)
  let k := 896*(4*A/a+2)
  let t := threshold a A L v/L
  have hc : 0 ≤ c := by unfold c; positivity
  have hk : 0 ≤ k := by unfold k; positivity
  have hlog : 0 ≤ log L/L := div_nonneg (by linarith) hl0.le
  have h1 : t-1 ≤ c*(log L/L)+260*√(4/a)*r := by
    unfold t c
    field_simp
    linarith only [ht',mul_le_mul_of_nonneg_left hz hl0.le]
  have h2 : t*(M+J)/2/d ≤ (M+J)*(log L/L) := by
    calc
      _ ≤ (M+J)/d := by
        apply div_le_div_of_nonneg_right _ (hl0.le.trans hd)
        linarith only [mul_le_mul_of_nonneg_right (show t ≤ 2 from ht) (add_nonneg hm hj)]
      _ ≤ (M+J)/L := div_le_div_of_nonneg_left (add_nonneg hm hj) hl0 hd
      _ ≤ _ := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (add_nonneg hm hj) hl) hl0.le
  have h3 : M/L ≤ M*(log L/L) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hm hl) hl0.le
  have h4 : longPrice a A (14*log L)/L = k*(log L/L) := by unfold longPrice k; ring
  change t-1 + _ + _ + M/L ≤ (c+260*√(4/a)+k+2*M+J)*(log L/L+r)
  rw [h4]
  linarith only [h1,h2,h3,mul_nonneg (show 0 ≤ c+k+2*M+J by positivity) hr,
    mul_nonneg (sqrt_nonneg (4/a)) hlog]

theorem Dense.error_rate (h : Dense w) (ha : 0 < a) (hA : 0 < A)
    (hm : 0 ≤ M) (hj : 0 ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      error a A M J (gap w n) (countScale (gap w) n) (mass a w n) ≤ C*rate w n := by
  refine ⟨68+128*√(2*A/a)+260*√(4/a)+896*(4*A/a+2)+2*M+J,by positivity,?_⟩
  have hv := h.scales.mass_ratio ha
  filter_upwards [h.scales.ready ha hA,h.count_large,h.gap_le,
    (Real.tendsto_log_atTop.comp h.gap_top).eventually (eventually_ge_atTop 1),
    (level_ratio h.gap_top).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
    (tilt_zero hv).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    (threshold_ratio ha A h.gap_top hv).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
    eventually_ge_atTop 1] with n hn hd hgap hl hx hc ht hn1
  have hp : 0 < gap w n := by linarith [hn.1.large]
  have hw := hn.1.width
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hln : 0 ≤ log (n:ℝ) := by linarith
  refine compare_error ha hA hm hj hl hp hd (sqrt_nonneg _) ?_ ht.le
    (threshold_bound ha hA hn.1 hl ((div_lt_iff₀ hp).mp hx).le hc.le)
  rw [← sqrt_mul (by positivity : 0 ≤ 4/a)]
  apply sqrt_le_sqrt
  unfold mass
  field_simp
  linarith


/-- The normalized simultaneous noise bound at a deterministic rate.
The outer probability covers all partitions, weights and prices at once. -/
theorem Dense.uniform_rate (h : Dense w) (ha : 0 < a) (hA : 0 < A)
    {f g : ℝ → ℝ} (hf : Dens f g) (hs : Slopes f a A) (hm : 0 ≤ M) (hj : 0 ≤ J) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ᶠ n in atTop,
      (law (densLaw f) n).real {X | ¬ Controls (densLaw f) X (w n) (gap w n)
        (countScale (gap w) n) M J (C*rate w n)} ≤ B/gap w n := by
  have := hf.prob
  obtain ⟨C,hC,he⟩ := h.error_rate ha hA hm hj
  obtain ⟨B,hB,hb⟩ := h.scales.failure ha hA hf hs hm hj
  refine ⟨C,B,hC,hB,?_⟩
  filter_upwards [he,hb,h.scales.count_top.eventually (eventually_gt_atTop 0)]
    with n hn hp hd
  refine (measureReal_mono ?_).trans hp
  intro X hbad hgood
  apply hbad
  intro D hD z hz had p
  have hpos : 0 ≤ total D z := Finset.sum_nonneg fun e he => (hz e he).1
  exact (hgood D hD z hz had p).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hn (add_nonneg zero_le_one (div_nonneg hpos hd.le))))

end OracleCount.Penalised.Extreme.Fast
