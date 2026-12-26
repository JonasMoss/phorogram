module

public import RegularSecond.LineFormula.HalfBias
public import RegularSecond.LineFormula.Interface
public import RegularSecond.LineValues.Main

/-! # Under (S) hindsight is worth exactly γ_n

The grids within tγ_n of the least risk are those with |1/h-m₀| at most about m₀^{3/4}, so there are
$m_0^{3/4+o(1)}$ of them, and the value is √(4/3·3/4) = 1. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
namespace LineH1
open LineFormula Formula
variable {f f' : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
  {𝒢 : Set (ℝ × ℝ)} (h𝒢 : 𝒢 ∈ lineFamilies Ω)
include hΩ hf h𝒢

/-- The least risk. -/
theorem best_half (hs : HalfSmooth Ω f') : ∃ W > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    |bestRisk 𝒢 f n - 3 / 2 * (lineCount f' n / n)| ≤ W * (√(lineCount f' n) / n) := by
  obtain ⟨W, hW, H⟩ := risk_half hΩ hf hs
  refine ⟨W + 4, by positivity, ?_⟩
  filter_upwards [H, scale_facts hΩ hf 2, err_small hΩ hf 1 one_pos,
    level_window hΩ hf h𝒢 (show (0:ℝ) < 1 / 2 by norm_num) 1 zero_le_one]
    with n h1 ⟨hn, hb1, hb2, _, hγ⟩ h2 h3
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set b := lineCount f' n
  have hb0 : 0 < b := by linarith
  have hsb : 1 ≤ √b := one_le_sqrt.mpr hb1.le
  have hd : 0 < √b / n := by positivity
  rw [abs_le]; constructor
  · obtain ⟨G, hG, h4⟩ := exists_risk h𝒢 f n hd
    have h5 := h3 G.1 G.2 (fits_of_mem h𝒢 hG) (by linarith)
    have h6 : |1 / G.1 - b| ≤ b / 2 := by linarith
    have h7 := (abs_le.mp (h1 G.1 G.2 (fits_of_mem h𝒢 hG) h6)).1
    have h8 := (smooth_near hn hb0 h6).1
    have : 0 ≤ (1 / G.1 - b) ^ 2 / (2 * b * n) := by positivity
    linarith
  · have c1 := Nat.le_ceil b; have c2 := Nat.ceil_lt_add_one hb0.le
    set m := ⌈b⌉₊
    have hm : 0 < m := Nat.ceil_pos.mpr hb0
    have hG := nat_mem h𝒢 hm
    have h6 : |1 / (1 / (m:ℝ)) - b| ≤ b / 2 := by
      rw [one_div_one_div, abs_le]; constructor <;> linarith
    have h7 := (abs_le.mp (h1 _ _ (fits_of_mem h𝒢 hG) h6)).2
    have h8 := (smooth_near hn hb0 h6).2
    have h9 := bestRisk_le f n hG
    have h10 : 4 * (1 / (1 / (m:ℝ)) - b) ^ 2 / (b * n) ≤ 4 * (√b / n) := by
      rw [one_div_one_div]
      have : ((m:ℝ) - b) ^ 2 ≤ 1 := by nlinarith
      calc _ ≤ 4 * 1 / (1 * (n:ℝ)) := by gcongr
        _ = 4 * (1 / (n:ℝ)) := by ring
        _ ≤ _ := by gcongr
    simp only at h7 h9
    linarith

theorem value_half_low (hs : HalfSmooth Ω f') {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    1 - ε ≤ lineValue 𝒢 f f' n := by
  classical
  obtain ⟨W, hW, H⟩ := risk_half hΩ hf hs
  obtain ⟨W', hW', H'⟩ := best_half hΩ hf h𝒢 hs
  have hr := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1 / 4 by norm_num)).comp
    (count_tendsto hΩ hf)).eventually_le_const (show (0:ℝ) < 1 / 2 by norm_num)
  filter_upwards [H, H', scale_facts hΩ hf 2, err_small hΩ hf (W + W' + 4) hε,
    value_facts hΩ hf h𝒢 one_pos, hr] with n h1 h2 ⟨hn, hb1, hb2, _, hγ⟩ h3 ⟨_, h4, _⟩ h5
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp] at h5
  obtain ⟨S, hS, hSc⟩ := level_set (f' := f') hΩ hf h𝒢 hn ε
  set b := lineCount f' n
  have hb0 : 0 < b := by linarith
  set r := b ^ (3/4 : ℝ) with hr
  have hr1 : 1 ≤ r := one_le_rpow hb1.le (by norm_num)
  have hrb : r ≤ b / 2 := by
    have : r = b * b ^ (-(1/4) : ℝ) := by
      rw [hr, ← rpow_one_add' hb0.le (by norm_num)]; norm_num
    rw [this]; nlinarith
  have hr2 : r ^ 2 = b * √b := by
    rw [hr, ← rpow_natCast, ← rpow_mul hb0.le, sqrt_eq_rpow, ← rpow_one_add' hb0.le (by norm_num)]
    norm_num
  have sub : Finset.Icc ⌈b - r⌉₊ ⌊b + r⌋₊ ⊆ S := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have m1 : b - r ≤ m := Nat.ceil_le.mp hm.1
    have m2 : (m:ℝ) ≤ b + r := (Nat.le_floor_iff (by positivity)).mp hm.2
    have hm0 : (0:ℝ) < m := by linarith
    have hG := nat_mem h𝒢 (m := m) (by exact_mod_cast hm0)
    have h6 : |1 / (1 / (m:ℝ)) - b| ≤ b / 2 := by
      rw [one_div_one_div, abs_le]; constructor <;> linarith
    refine (hS m).mpr ⟨_, hG, by simp, by simp, ?_⟩
    have h7 := (abs_le.mp (h1 _ _ (fits_of_mem h𝒢 hG) h6)).2
    have h8 := (smooth_near hn hb0 h6).2
    have h9 := (abs_le.mp h2).1
    have h10 : 4 * (1 / (1 / (m:ℝ)) - b) ^ 2 / (b * n) ≤ 4 * (√b / n) := by
      rw [one_div_one_div]
      have : ((m:ℝ) - b) ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith) (by linarith)
      calc _ ≤ 4 * r ^ 2 / (b * n) := by gcongr
        _ = _ := by rw [hr2]; field_simp
    simp only at h7
    linarith
  have hcard : r ≤ S.card := by
    have c1 := Finset.card_le_card sub
    rw [Nat.card_Icc] at c1
    have c2 : (⌊b + r⌋₊:ℝ) + 1 ≤ S.card + ⌈b - r⌉₊ := by exact_mod_cast (by omega)
    have c3 := Nat.lt_floor_add_one (b + r)
    have c4 := Nat.ceil_lt_add_one (show 0 ≤ b - r by linarith)
    linarith
  have h6 := h4 ε hε.le
  rw [← hSc] at h6
  have h7 : 1 ≤ lev b S.card := by
    refine le_trans (le_of_eq ?_) (lev_mono (log_pos hb1) hr1 hcard)
    have := log_pos hb1
    rw [lev, hr, log_rpow hb0, mul_div_assoc, div_self this.ne', eq_comm, sqrt_eq_one]; norm_num
  linarith

theorem value_half_up (hs : HalfSmooth Ω f') {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∀ᶠ n : ℕ in atTop,
    lineValue 𝒢 f f' n ≤ 1 + ε := by
  classical
  obtain ⟨W, hW, H⟩ := risk_half hΩ hf hs
  obtain ⟨W', hW', H'⟩ := best_half hΩ hf h𝒢 hs
  have hQ := sq_pos hf
  set Q := ∫ x, f x ^ 2 with hQd
  have hb := count_tendsto hΩ hf
  set κ := ε / 4 with hκ
  have hκ0 : 0 < κ := by positivity
  have hlg := hb.eventually ((isLittleO_log_rpow_atTop (show 0 < 4 * κ by positivity)).bound
    (show 0 < 1 / (36 * Q) by positivity))
  filter_upwards [H, H', scale_facts hΩ hf 2, err_small hΩ hf (W + W') one_pos,
    level_le hΩ hf h𝒢 one_pos, level_window hΩ hf h𝒢 (show (0:ℝ) < 1 / 2 by norm_num) 2 zero_le_two,
    hlg, ((tendsto_rpow_atTop hκ0).comp hb).eventually_ge_atTop 5]
    with n h1 h2 ⟨hn, hb1, hb2, hl2, hγ⟩ h3 h4 h5 h6 h7
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp] at h7
  set b := lineCount f' n with hbd
  have hb0 : 0 < b := by linarith
  have : Nonempty {t : ℝ // 0 ≤ t} := ⟨⟨0, le_rfl⟩⟩
  refine ciSup_le fun ⟨t, ht⟩ => ?_
  change lev b (lineLevel 𝒢 f f' n t) - t ≤ _
  rcases le_or_gt 2 t with h2t | h2t
  · linarith [(h4 t ht).2 h2t]
  obtain ⟨S, hS, hSc⟩ := level_set (f' := f') hΩ hf h𝒢 hn t
  rw [← hSc]
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)] at h6
  set r := b ^ (3/4 + κ : ℝ) with hr
  have hr1 : 1 ≤ r := one_le_rpow hb1.le (by positivity)
  have hr2 : r ^ 2 = b * √b * b ^ (2 * κ) := by
    rw [hr, ← rpow_natCast, ← rpow_mul hb0.le, sqrt_eq_rpow, ← rpow_one_add' hb0.le (by norm_num),
      ← rpow_add hb0]
    congr 1; push_cast; ring
  have hγn : 6 * b * n * lineScale f f' n ≤ r ^ 2 := by
    rw [lineScale, ← hbd, ← hQd, sqrt_mul hb0.le, hr2]
    have k1 : 6 * (√Q * √(log b)) ≤ b ^ (2 * κ) := by
      rw [← sqrt_mul hQ.le, show (6:ℝ) = √36 by
        rw [show (36:ℝ) = 6 ^ 2 by norm_num, sqrt_sq (by norm_num)], ← sqrt_mul (by norm_num)]
      refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have e : (b ^ (2 * κ)) ^ 2 = b ^ (4 * κ) := by
        rw [← rpow_natCast, ← rpow_mul hb0.le]; congr 1; push_cast; ring
      rw [e]
      calc 36 * (Q * log b) ≤ 36 * (Q * (1 / (36 * Q) * b ^ (4 * κ))) := by gcongr
        _ = _ := by field_simp
    calc _ = b * √b * (6 * (√Q * √(log b))) := by field_simp
      _ ≤ _ := by gcongr
  have sub : S ⊆ Finset.Icc ⌊b - r - 1⌋₊ ⌊b + r⌋₊ := by
    intro m hm
    obtain ⟨G, hG, m1, m2, m3⟩ := (hS m).mp hm
    have hfit := fits_of_mem h𝒢 hG
    have h8 := h5 G.1 G.2 hfit (by
      have : t * lineScale f f' n ≤ 2 * lineScale f f' n := by gcongr
      linarith)
    have h8 : |1 / G.1 - b| ≤ b / 2 := by linarith
    have k1 := (abs_le.mp (h1 G.1 G.2 hfit h8)).1
    have k2 := (smooth_near hn hb0 h8).1
    have k3 := (abs_le.mp h2).2
    have k4 : (1 / G.1 - b) ^ 2 / (2 * b * n) ≤ 3 * lineScale f f' n := by
      have : t * lineScale f f' n ≤ 2 * lineScale f f' n := by gcongr
      linarith
    rw [div_le_iff₀ (by positivity)] at k4
    have k5 : (1 / G.1 - b) ^ 2 ≤ r ^ 2 := by linarith
    have k6 := abs_le.mp (abs_le_of_sq_le_sq k5 (by linarith))
    rw [Finset.mem_Icc]
    exact ⟨Nat.floor_le_of_le (by linarith [k6.1]), Nat.le_floor (by linarith [k6.2])⟩
  have hcard : (S.card:ℝ) ≤ b ^ (3/4 + 2 * κ : ℝ) := by
    have c1 := Finset.card_le_card sub
    rw [Nat.card_Icc] at c1
    have c2 : (S.card:ℝ) ≤ ⌊b + r⌋₊ + 1 - ⌊b - r - 1⌋₊ := by
      have h9 : ⌊b - r - 1⌋₊ ≤ ⌊b + r⌋₊ + 1 := (Nat.floor_le_floor (by linarith)).trans (Nat.le_succ _)
      rw [le_sub_iff_add_le]; exact_mod_cast (by omega)
    have c3 := Nat.floor_le (show 0 ≤ b + r by positivity)
    have c4 := Nat.lt_floor_add_one (b - r - 1)
    calc (S.card:ℝ) ≤ 2 * r + 3 := by linarith
      _ ≤ 5 * r := by linarith
      _ ≤ b ^ κ * r := by gcongr
      _ = _ := by rw [hr, ← rpow_add hb0]; congr 1; ring
  have h8 : lev b S.card ≤ 1 + ε := by
    refine lev_le (log_pos hb1) (by linarith) ?_
    have hlb := log_pos hb1
    have : log S.card ≤ (3/4 + 2 * κ) * log b := by
      rcases Nat.eq_zero_or_pos S.card with h | h
      · rw [h, Nat.cast_zero, log_zero]; positivity
      · rw [← log_rpow hb0]; exact log_le_log (by exact_mod_cast h) hcard
    have e : 4 / 3 * ((3/4 + 2 * κ) * log b) ≤ (1 + ε) ^ 2 * log b := by
      rw [← mul_assoc]; gcongr; rw [hκ]; nlinarith
    linarith
  linarith

end LineH1

/-- **Goal 8**: under (S) hindsight is worth exactly γ_n. -/
theorem hindsight_line : HindsightLine := by
  intro Ω hΩ f f' hf hs 𝒢 h𝒢 h
  have h1 := LineFormula.gainValue_of_formula formula_line Ω hΩ f f' hf 𝒢 h𝒢 h
  have h2 : Tendsto (fun n => lineValue 𝒢 f f' n) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [LineH1.value_half_low hΩ hf h𝒢 hs (half_pos hε),
      LineH1.value_half_up hΩ hf h𝒢 hs (show 0 < min 1 (ε / 2) by positivity) (min_le_left _ _)]
      with n h1 h2
    have := min_le_right 1 (ε / 2)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  simpa using h1.add h2

/-- **Goal 9**: the limit points on ℝ and on [0,∞). -/
theorem limit_points_line : LimitPointsLine := limit_points_line_of_formula formula_line

/-- The first part of Goal 9: the limit points lie in $[0,2/\sqrt3]$. -/
theorem limit_points_line_mem : ∀ Ω ∈ lineDomains, ∀ f f' : ℝ → ℝ, LineH1 Ω f f' →
    ∀ 𝒢 ∈ lineFamilies Ω, LogMoment f (1/4) ∨ 𝒢 = integerGrids → ∀ c,
      MapClusterPt c atTop (fun n => gain 𝒢 f n / lineScale f f' n) → c ∈ Icc 0 (2 / √3) :=
  limit_points_line.1

end OracleCount.RegularSecond
