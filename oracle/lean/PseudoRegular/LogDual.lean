module

public import PseudoRegular.LogPlacement
public import PseudoRegular.FiniteGap
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

/-- A choice of a supporting price at every positive critical ratio. -/
def Maximizes (f T : ℝ → ℝ) := ∀ l : ℝ, 0 < l → 0 < T l ∧
  ∀ s, 0 ≤ s → runG f s - l*s ≤ runG f (T l) - l*T l

variable {f T : ℝ → ℝ}

theorem exists_maximizes (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ T, Maximizes f T := by
  choose! T ht hm _ using fun l hl => positive_max h hne (l := l) hl
  exact ⟨T,fun l hl => ⟨ht l hl,hm l hl⟩⟩

theorem Maximizes.diverges (hm : Maximizes f T) (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) : Tendsto T (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  have hb' := runG_strict h hne (le_max_right b 0)
  filter_upwards [(capG_tendsto_limitingC h).eventually_const_lt hb',self_mem_nhdsWithin]
    with l h1 hl
  obtain ⟨ht,hm'⟩ := hm l hl
  rw [capG_eq ht.le hm'] at h1
  by_contra! hlt
  have hh := runG_mono h ht.le (le_max_right b 0) (hlt.le.trans (le_max_left _ _))
  linarith [mul_pos (show 0 < l from hl) ht]

/-- The improvement per unit of budget diverges even without an equivalent. -/
theorem saving_per_run (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    Tendsto (fun l => (limitingC f-capG f l)/l) (𝓝[>] 0) atTop := by
  obtain ⟨T,hm⟩ := exists_maximizes h hne
  refine tendsto_atTop_mono' _ ?_ (hm.diverges h hne)
  filter_upwards [self_mem_nhdsWithin] with l hl
  obtain ⟨ht,hm'⟩ := hm l hl
  rw [le_div_iff₀ (show 0 < l from hl),capG_eq ht.le hm']
  linarith [runG_le h ht.le]

theorem Maximizes.balance (hm : Maximizes f T) (hp : LargePrice) (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    Tendsto (fun l => (T l)^2/log (T l)*l) (𝓝[>] 0) (𝓝 (binRate/2*smallB f)) := by
  refine (runG_log_gap hp h).slopes (hm.diverges h hne) ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  intro s hs
  linarith [(hm l hl).2 s hs.le]

theorem Maximizes.logs (hm : Maximizes f T) (hp : LargePrice) (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    Tendsto (fun l => log (1/l)/log (T l)) (𝓝[>] 0) (𝓝 2) := by
  have hv := binRate_pos
  have hb := smallB_pos h hne
  have ht := hm.diverges h hne
  have hl := tendsto_log_atTop.comp ht
  have ha := ((hm.balance hp h hne).log (by positivity)).div_atTop hl
  have hh := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  have hlim := ((tendsto_const_nhds (x := (2:ℝ))).sub hh).sub ha
  rw [sub_zero,sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,ht.eventually (eventually_gt_atTop 1)] with l h0 h1
  have hl0 : 0 < l := h0
  have ht0 : 0 < T l := by linarith
  have hlog := log_pos h1
  simp only [Function.comp_apply,id_eq,log_mul (by positivity : (T l)^2/log (T l) ≠ 0) hl0.ne',
    log_div (by positivity : T l ^ 2 ≠ 0) hlog.ne',log_pow,log_div one_ne_zero hl0.ne',log_one]
  field_simp
  ring


theorem Maximizes.price_term (hm : Maximizes f T) (hp : LargePrice) (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    Tendsto (fun l => l*T l/√(binRate*smallB f*l*log (1/l))) (𝓝[>] 0) (𝓝 (1/2)) := by
  have hv := binRate_pos
  have hb := smallB_pos h hne
  have ht := hm.diverges h hne
  have hh := ((hm.balance hp h hne).div
    ((hm.logs hp h hne).const_mul (binRate*smallB f)) (by positivity)).sqrt
  rw [show √(binRate/2*smallB f/(binRate*smallB f*2)) = 1/2 by
    rw [show binRate/2*smallB f/(binRate*smallB f*2) = (1/2:ℝ)^2 by field_simp,
      sqrt_sq (by norm_num)]] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin,ht.eventually (eventually_gt_atTop 1)] with l hl h1
  have hl0 : 0 < l := hl
  have ht0 : 0 < T l := by linarith
  have hlog := log_pos h1
  simp only [Pi.div_apply]
  rw [show T l ^ 2/log (T l)*l / (binRate*smallB f*(log (1/l)/log (T l))) =
      (l*T l)^2/(binRate*smallB f*l*log (1/l)) by field_simp,
    sqrt_div (sq_nonneg _),sqrt_sq (by positivity)]

theorem Maximizes.price_limit (hm : Maximizes f T) (hp : LargePrice) (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    Tendsto (fun l => T l / √(binRate*smallB f*log (1/l)/l)) (𝓝[>] 0) (𝓝 (1/2)) := by
  refine (hm.price_term hp h hne).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  have hl0 : 0 < l := hl
  rw [show binRate*smallB f*l*log (1/l) = l^2*(binRate*smallB f*log (1/l)/l) by
    field_simp,sqrt_mul (sq_nonneg _),sqrt_sq hl0.le,mul_div_mul_left _ _ hl0.ne']

/-- Equal leading contributions from the price gap and the run charge. -/
theorem Maximizes.gap_ratio (hm : Maximizes f T) (hp : LargePrice) (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    Tendsto (fun l => (limitingC f-runG f (T l))/(l*T l)) (𝓝[>] 0) (𝓝 1) := by
  have hv := binRate_pos
  have hb := smallB_pos h hne
  have ht := hm.diverges h hne
  have hg := runG_log_gap hp h
  unfold LogGap at hg
  have hh := (hg.comp ht).div (hm.balance hp h hne) (by positivity)
  rw [div_self (by positivity)] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin,ht.eventually (eventually_gt_atTop 1)] with l hl h1
  have hl0 : 0 < l := hl
  have ht0 : 0 < T l := by linarith
  have hlog := log_pos h1
  simp only [Pi.div_apply,Function.comp_apply]
  field_simp

theorem small_saving (hp : LargePrice) (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    Tendsto (fun l => (limitingC f-capG f l)/√(binRate*smallB f*l*log (1/l)))
      (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨T,hm⟩ := exists_maximizes h hne
  have hh := ((hm.gap_ratio hp h hne).add_const 1).mul (hm.price_term hp h hne)
  rw [show (1+1:ℝ)*(1/2) = 1 by norm_num] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  have hl0 : 0 < l := hl
  obtain ⟨ht,hm'⟩ := hm l hl
  rw [capG_eq ht.le hm']
  generalize √(binRate*smallB f*l*log (1/l)) = r
  rw [← mul_div_assoc,add_mul,div_mul_cancel₀ _ (by positivity)]
  ring

theorem Maximizes.placement (hm : Maximizes f T) (hp : LargePrice) (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    Tendsto (fun l => ∫ x, |startDens f (T l) x / l - smallWeight f x / smallB f| ∂unitVol)
      (𝓝[>] 0) (𝓝 0) := by
  have hv := binRate_pos
  have hb := smallB_pos h hne
  have ht := hm.diverges h hne
  have hh := start_scaled_l1 hp h ht ((hm.balance hp h hne).inv₀ (by positivity))
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin,ht.eventually (eventually_gt_atTop 1)] with l hl h1
  have hl0 : 0 < l := hl
  have ht0 : 0 < T l := by linarith
  have hlog := log_pos h1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  field_simp

end OracleCount.PseudoRegular
