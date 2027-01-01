module
public import RegularSecond.AIC.LogExtrema

/-! # The likelihood level on power windows
See oracle/notes/regular-ranking.md sections 13.3 and 15.4. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

variable {k i j : ℕ}
variable {a : ℕ → ℝ} {R : ℕ → ℕ} {W : ℕ → Finset ℕ} {s t : ℝ}

variable {p : ℝ}

def band (a : ℕ → ℝ) (p : ℝ) (n : ℕ) : Finset ℕ :=
  Icc ⌈a n - a n ^ p⌉₊ ⌊a n + a n ^ p⌋₊

theorem band_card (ha : Tendsto a atTop atTop) (hp : 0 < p) (hp1 : p < 1) :
    ∀ᶠ n in atTop, a n ^ p ≤ (band a p n).card ∧
      ((band a p n).card : ℝ) ≤ 3 * a n ^ p := by
  filter_upwards [ha.eventually_ge_atTop 1] with n hn
  have hw := one_le_rpow hn hp.le
  have hu := rpow_le_rpow_of_exponent_le hn hp1.le
  rw [rpow_one] at hu
  have u := Nat.ceil_lt_add_one (show 0 ≤ a n - a n ^ p by linarith)
  have v := Nat.lt_floor_add_one (a n + a n ^ p)
  have h : ⌈a n - a n ^ p⌉₊ ≤ ⌊a n + a n ^ p⌋₊ + 1 := by
    exact_mod_cast (show (⌈a n - a n ^ p⌉₊:ℝ) ≤ ⌊a n + a n ^ p⌋₊ + 1 by linarith)
  rw [band, Nat.card_Icc, Nat.cast_sub h]
  push_cast
  constructor
  · linarith
  · linarith [Nat.floor_le (show 0 ≤ a n + a n ^ p by linarith), Nat.le_ceil (a n - a n ^ p)]

theorem band_local (ha : Tendsto a atTop atTop) (hp : 0 < p) (hp1 : p < 1) :
    LocalWindow a (band a p) := by
  refine ⟨tendsto_atTop_mono' _ ((band_card ha hp hp1).mono fun _ h => h.1)
    ((tendsto_rpow_atTop hp).comp ha), fun T => ?_⟩
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hp1)).comp ha
  filter_upwards [ht.eventually_ge_atTop T, ha.eventually_gt_atTop 0,
    eventually_ge_atTop T] with n hn hb h m hm
  obtain ⟨u,v⟩ := mem_Icc.mp hm
  have hu := Nat.ceil_le.mp u
  have hv := (Nat.le_floor_iff (by positivity : 0 ≤ a n + a n ^ p)).mp v
  have hdist : |(m:ℝ)-a n| ≤ a n ^ p := by rw [abs_le]; constructor <;> linarith
  refine ⟨h, ?_⟩
  calc
    _ ≤ a n ^ (1-p) * a n ^ p := mul_le_mul hn hdist (abs_nonneg _) (by positivity)
    _ = a n := by rw [← rpow_add hb, sub_add_cancel, rpow_one]

theorem band_log (ha : Tendsto a atTop atTop) (hp : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n => log (band a p n).card / log (a n)) atTop (𝓝 p) := by
  have h := tendsto_const_nhds (x := p) |>.add
    (tendsto_const_nhds (x := log 3) |>.div_atTop (tendsto_log_atTop.comp ha))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [ha.eventually_gt_atTop 1, band_card ha hp hp1] with n hn u
    have hb : 0 < a n := by linarith
    have h1 := log_le_log (by positivity) u.1
    rw [log_rpow hb] at h1
    exact (le_div_iff₀ (log_pos hn)).mpr h1
  · filter_upwards [ha.eventually_gt_atTop 1, band_card ha hp hp1] with n hn u
    have hb : 0 < a n := by linarith
    have h1 := log_le_log ((rpow_pos_of_pos hb p).trans_le u.1) u.2
    rw [log_mul (by norm_num) (by positivity), log_rpow hb] at h1
    change _ ≤ p + log 3 / log (a n)
    rw [div_le_iff₀ (log_pos hn), add_mul, div_mul_cancel₀ _ (log_pos hn).ne']
    linarith

def gainScale (a : ℕ → ℝ) (n : ℕ) := √(a n * log (a n)) / (2*n:ℝ)

theorem band_level (ha : Tendsto a atTop atTop) (hp : 0 < p) (hp1 : p < 1) (t : ℝ) :
    Tendsto (fun n => √(a n / (2*(n:ℝ)^2) * residual t) *
      gLevel (band a p n).card / gainScale a n) atTop (𝓝 (√(4 * residual t * p))) := by
  refine (((band_log ha hp hp1).const_mul (4 * residual t)).sqrt).congr' ?_
  filter_upwards [ha.eventually_gt_atTop 1, eventually_gt_atTop 0] with n hn h
  have hb : 0 < a n := by linarith
  have hl := log_pos hn
  have hd := residual_pos t
  have hn' : (0:ℝ) < n := by positivity
  rw [gainScale, gLevel, ← sqrt_mul (by positivity), div_div_eq_mul_div,
    ← sqrt_sq (show 0 ≤ 2*(n:ℝ) by positivity), ← sqrt_mul' _ (by positivity)]
  rw [← sqrt_div' _ (by positivity)]
  congr 1
  field_simp
  ring

theorem critical_level (ha : Tendsto a atTop atTop) (t : ℝ) :
    Tendsto (fun n => √(a n / (2*(n:ℝ)^2) * residual t) *
      gLevel (band a (3/4) n).card / gainScale a n) atTop (𝓝 (√(4+2*t+t^2))) := by
  convert band_level ha (p := 3/4) (by norm_num) (by norm_num) t using 2
  unfold residual
  congr 1
  ring

end OracleCount.RegularSecond.AIC.LogScore
