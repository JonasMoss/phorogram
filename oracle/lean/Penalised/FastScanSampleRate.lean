module
public import Penalised.FastScanBlocks
public import Penalised.FastScale
import Mathlib.Tactic

/-! Sample scales for the empirical coupling. The identities need only
hold eventually, and the sample sizes may run through any subsequence. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanSampleRate
open Filter Topology Real Asymptotics ScanBlocks

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {L h w : ι → ℝ}

structure Regime (l : Filter ι) (n : ι → ℕ) (L h w : ι → ℝ) : Prop where
  size : Tendsto n l atTop
  level : Tendsto L l atTop
  pos : ∀ᶠ i in l, 0 < h i
  cube : ∀ᶠ i in l, (n i : ℝ) * h i ^ 3 = L i
  width_eq : ∀ᶠ i in l, w i = h i * width (L i)
  dense : Tendsto (fun i => (n i : ℝ) * w i / (log (n i)) ^ 3) l atTop

namespace Regime

theorem log_top (r : Regime l n L h w) : Tendsto (fun i => log (n i)) l atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp r.size)

theorem pos_n (r : Regime l n L h w) : ∀ᶠ i in l, 0 < (n i : ℝ) :=
  (tendsto_natCast_atTop_atTop.comp r.size).eventually (eventually_gt_atTop 0)

theorem pos_w (r : Regime l n L h w) : ∀ᶠ i in l, 0 < w i := by
  filter_upwards [r.pos,r.width_eq] with i hi he
  rw [he, width]
  positivity

theorem log_h (r : Regime l n L h w) :
    ∀ᶠ i in l, log (h i) = (log (L i) - log (n i)) / 3 := by
  filter_upwards [r.pos_n,r.pos,r.cube] with i hn hh he
  rw [← he, log_mul hn.ne' (by positivity), log_pow]
  push_cast
  ring

/-- In particular the two terms involving log L cancel exactly. -/
theorem log_mass (r : Regime l n L h w) :
    ∀ᶠ i in l, log ((n i : ℝ) * w i) = (2:ℝ)/3 * log (n i) - L i / 2 := by
  filter_upwards [r.pos_n,r.pos,r.width_eq,r.log_h] with i hn hh he hg
  rw [he, width, log_mul hn.ne' (by positivity), log_mul hh.ne' (by positivity), log_exp,hg]
  ring

theorem level_le (r : Regime l n L h w) :
    ∀ᶠ i in l, L i ≤ (4:ℝ)/3 * log (n i) := by
  filter_upwards [r.log_top.eventually (eventually_ge_atTop 1), r.log_mass,
    r.dense.eventually (eventually_ge_atTop 1)] with i hlog he hd
  have hpos := zero_lt_one.trans_le hlog
  have hn : 1 ≤ (n i : ℝ)*w i := by
    have hg := (le_div_iff₀ (pow_pos hpos 3)).mp hd
    rw [one_mul] at hg
    exact (one_le_pow₀ hlog).trans hg
  linarith only [he,log_nonneg hn]

theorem level_bigO (r : Regime l n L h w) : L =O[l] (fun i => log (n i)) := by
  refine IsBigO.of_bound (4/3) ?_
  filter_upwards [r.level_le, r.level.eventually (eventually_ge_atTop 0),
    r.log_top.eventually (eventually_ge_atTop 0)] with i h₁ h₂ h₃
  simpa only [norm_of_nonneg h₂,norm_of_nonneg h₃] using h₁

private theorem dom (r : Regime l n L h w) :
    Tendsto (fun i => √(8 * ((log (n i))^3 / ((n i : ℝ) * w i)))) l (𝓝 0) := by
  simpa only [Pi.inv_apply,inv_div,mul_zero,sqrt_zero] using
    (r.dense.inv_tendsto_atTop.const_mul 8).sqrt

theorem log_error (r : Regime l n L h w) :
    Tendsto (fun i => log (n i) / √((n i : ℝ)*w i) * √(L i)) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r.dom ?_ ?_
  · filter_upwards [r.log_top.eventually (eventually_ge_atTop 0)] with i hi
    positivity
  filter_upwards [r.level.eventually (eventually_ge_atTop 0),r.level_le,r.pos_n,
    r.pos_w, r.log_top.eventually (eventually_ge_atTop 0)] with i hL hl hn hw ht
  rw [le_sqrt (by positivity) (by positivity),mul_pow,div_pow,sq_sqrt hL,
    sq_sqrt (by positivity),div_mul_eq_mul_div,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_left (show L i ≤ 8 * log (n i) by linarith) (sq_nonneg _)).trans_eq
    (by ring)

theorem level_error (r : Regime l n L h w) :
    Tendsto (fun i => √(L i) / √((n i : ℝ)*w i) * L i) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r.dom ?_ ?_
  · filter_upwards [r.level.eventually (eventually_ge_atTop 0)] with i hi
    positivity
  filter_upwards [r.level.eventually (eventually_ge_atTop 0),r.level_le,r.pos_n,
    r.pos_w, r.log_top.eventually (eventually_ge_atTop 0)] with i hL hl hn hw ht
  rw [le_sqrt (by positivity) (by positivity),mul_pow,div_pow,sq_sqrt hL,
    sq_sqrt (by positivity),div_mul_eq_mul_div,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [show L i * L i ^ 2 = L i ^ 3 by ring,
    show 8 * (log (n i))^3 = (2 * log (n i))^3 by ring]
  exact pow_le_pow_left₀ hL (by linarith) 3


/-- An arbitrary real log-power correction is dominated by any negative
power of the sample size. -/
theorem mixed (r : Regime l n L h w) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun i => exp (a * log (L i) - b * log (n i))) l (𝓝 0) := by
  have hs : Tendsto (fun i => a * (log (L i) / L i)) l (𝓝 0) := by
    simpa only [Function.comp_def, rpow_one, mul_zero] using
      (((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp
        r.level).const_mul a)
  have ht : Tendsto (fun i => -(b/4 * L i)) l atBot :=
    tendsto_neg_atTop_atBot.comp (r.level.const_mul_atTop (show 0 < b/4 by positivity))
  refine tendsto_exp_atBot.comp (tendsto_atBot_mono' l ?_ ht)
  filter_upwards [r.level.eventually (eventually_gt_atTop 0), r.level_le,
    hs.eventually (gt_mem_nhds (show 0 < b/4 by positivity))] with i hL hl hu
  rw [← mul_div_assoc,div_lt_iff₀ hL] at hu
  have hi : L i ≤ 2 * log (n i) := by linarith
  linarith only [hu,mul_le_mul_of_nonneg_left hi hb.le]

theorem h_pow (r : Regime l n L h w) {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    Tendsto (fun i => (h i)^β * (L i)^a) l (𝓝 0) := by
  refine (r.mixed (a+β/3) (show 0 < β/3 by positivity)).congr' ?_
  filter_upwards [r.pos,r.log_h,r.level.eventually (eventually_gt_atTop 0)] with i hh he hL
  rw [rpow_def_of_pos hh,rpow_def_of_pos hL, ← exp_add, he]
  congr 1
  ring

theorem count_pow (r : Regime l n L h w) (a : ℝ) :
    Tendsto (fun i => ((n i : ℝ) * h i)^(-(1:ℝ)/2) * (L i)^a) l (𝓝 0) := by
  refine (r.mixed (a-1/6) (show (0:ℝ) < 1/3 by norm_num)).congr' ?_
  filter_upwards [r.pos_n,r.pos,r.log_h,r.level.eventually (eventually_gt_atTop 0)]
    with i hn hh he hL
  rw [rpow_def_of_pos (mul_pos hn hh),rpow_def_of_pos hL, ← exp_add,
    log_mul hn.ne' hh.ne',he]
  congr 1
  ring

theorem div_sqrt_count (r : Regime l n L h w) (a : ℝ) :
    Tendsto (fun i => (L i)^a / √((n i : ℝ) * h i)) l (𝓝 0) := by
  refine (r.count_pow a).congr' ?_
  filter_upwards [r.pos_n,r.pos] with i hn hh
  rw [neg_div,rpow_neg (mul_pos hn hh).le,sqrt_eq_rpow,div_eq_mul_inv ((L i)^a),mul_comm]

theorem h_zero (r : Regime l n L h w) : Tendsto h l (𝓝 0) := by
  simpa using r.h_pow zero_lt_one 0

theorem count_top (r : Regime l n L h w) :
    Tendsto (fun i => (n i : ℝ)*h i) l atTop := by
  refine tendsto_atTop_mono' l ?_ r.level
  filter_upwards [r.pos,r.cube,r.h_zero.eventually (gt_mem_nhds zero_lt_one)] with i hh he hu
  rw [← he]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simpa only [pow_one] using pow_le_pow_of_le_one hh.le hu.le (by decide : 1 ≤ 3)


/-- Direct entry point for the gap and count scales already used in the
fast-width regime. -/
theorem of_gap {v : ℕ → ℝ} (hn : Tendsto n l atTop)
    (hL : Tendsto (fun i => gap v (n i)) l atTop)
    (hw : ∀ᶠ i in l, 0 < v (n i))
    (hd : Tendsto (fun i => (n i : ℝ)*v (n i) / (log (n i))^3) l atTop) :
    Regime l n (fun i => gap v (n i))
      (fun i => (countScale (gap v) (n i))⁻¹) (fun i => v (n i)) := by
  have hn' : ∀ᶠ i in l, 0 < (n i : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hn).eventually (eventually_gt_atTop 0)
  have hl := hL.eventually (eventually_gt_atTop 0)
  refine ⟨hn,hL,?_,?_,?_,hd⟩
  · filter_upwards [hn',hl] with i hi hg
    unfold countScale
    positivity
  · filter_upwards [hn',hl] with i hi hg
    rw [countScale,inv_pow,← rpow_mul_natCast (by positivity)]
    norm_num
    field_simp
  filter_upwards [hn',hl,hw] with i hi hg hv
  have he : log (v (n i)) = -(1:ℝ)/3 * log (n i) - gap v (n i)/2 := by
    rw [gap,log_div (by positivity) hv.ne',log_rpow hi]
    ring
  rw [countScale,width]
  have hq : 0 < (n i : ℝ) / gap v (n i) := div_pos hi hg
  apply log_injOn_pos hv (show 0 < _ from by positivity)
  rw [log_mul (by positivity) (by positivity),log_exp,log_inv,log_rpow hq,
    log_div hi.ne' hg.ne',he]
  ring

end Regime

end OracleCount.Penalised.Extreme.Fast.ScanSampleRate
