module

public import RegularSecond.Formula.Level
public import RegularSecond.Formula.Risk

/-! # The level sets of the risk and the size of $\Phi_n$ (section 4, elementary facts) -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Formula

variable {f f' : ℝ → ℝ} {n m : ℕ}

/-- γ_n is small against the least risk. -/
theorem scale_small (hf : UnitH1 f f') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, unitScale f f' n ≤ ε * (bestCount f' n / n) := by
  have hb := Noise.best_tendsto hf
  have hQ : 0 ≤ ∫ x in (0:ℝ)..1, f x ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  set Q := ∫ x in (0:ℝ)..1, f x ^ 2 with hQd
  have h3 := hb.eventually (isLittleO_log_id_atTop.bound (show 0 < ε ^ 2 / (Q + 1) by positivity))
  filter_upwards [h3, hb.eventually_ge_atTop 1] with n h2 h3
  set b := bestCount f' n
  have hl : 0 ≤ log b := log_nonneg h3
  rw [id, Real.norm_of_nonneg hl, Real.norm_of_nonneg (by positivity)] at h2
  have h4 : (Q + 1) * log b ≤ ε ^ 2 * b := by
    calc _ ≤ (Q + 1) * (ε ^ 2 / (Q + 1) * b) := by gcongr
      _ = _ := by field_simp
  have h5 : √Q * √(b * log b) ≤ ε * b := by
    rw [← sqrt_mul hQ]
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith
  calc unitScale f f' n = √Q * √(b * log b) / n := rfl
    _ ≤ ε * b / n := by gcongr
    _ = _ := by ring

theorem le_riskAt (hf : UnitH1 f f') (hm : 0 < m) (hn : 0 < n) :
    (m - ∫ x, f x ^ 2) / n ≤ riskAt f n m := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ bias f (1 / m) 0 := by
    obtain ⟨c, hc, h⟩ := unit_bias_lower hf
    exact le_trans (by positivity) (h m hm)
  have h1 : 0 ≤ bias f (1 / m) 0 / n := by positivity
  rw [riskAt_eq' hf hm hn, sub_div, sub_div]; linarith

/-- The level sets are finite. -/
theorem level_set (hf : UnitH1 f f') (hn : 0 < n) (t : ℝ) : ∃ S : Finset ℕ,
    (∀ m, m ∈ S ↔ 0 < m ∧ riskAt f n m ≤ unitRisk f n + t * unitScale f f' n) ∧
    S.card = levelCount f f' n t := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hfin : {m : ℕ | 0 < m ∧ riskAt f n m ≤ unitRisk f n + t * unitScale f f' n}.Finite := by
    refine (finite_Iic ⌊(unitRisk f n + t * unitScale f f' n) * n + ∫ x, f x ^ 2⌋₊).subset ?_
    rintro m ⟨hm, h⟩
    have h1 := (le_riskAt hf hm hn).trans h
    rw [div_le_iff₀ hn'] at h1
    exact Nat.le_floor (by linarith)
  refine ⟨hfin.toFinset, fun m => by simp, ?_⟩
  rw [← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq]; rfl

theorem exists_risk (f : ℝ → ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ∃ m : ℕ, 0 < m ∧ riskAt f n m ≤ unitRisk f n + x := by
  have : Nonempty {m : ℕ // 0 < m} := ⟨⟨1, one_pos⟩⟩
  obtain ⟨m, hm⟩ := exists_lt_of_ciInf_lt (show unitRisk f n < unitRisk f n + x by linarith)
  exact ⟨m, m.2, hm.le⟩

theorem unitRisk_two (hf : UnitH1 f f') :
    ∀ᶠ n : ℕ in atTop, unitRisk f n ≤ 2 * (bestCount f' n / n) := by
  filter_upwards [unitRisk_upper hf (show (0:ℝ) < 1 / 2 by norm_num)] with n h
  refine h.trans (le_of_eq ?_)
  rw [floorRisk]; ring

theorem level_count_le (hf : UnitH1 f f') : ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t →
    (levelCount f f' n t : ℝ) ≤ bestCount f' n * (3 + t) := by
  filter_upwards [unitRisk_two hf, scale_small hf one_pos, eventually_gt_atTop 0,
    (Noise.best_tendsto hf).eventually_ge_atTop (∫ x, f x ^ 2)] with n h1 h2 hn h3 t ht
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨S, hS, hc⟩ := level_set hf hn t
  set b := bestCount f' n
  have hb : 0 ≤ b := hq.trans h3
  have h4 : S ⊆ Finset.Icc 1 ⌊b * (3 + t)⌋₊ := by
    intro m hm
    obtain ⟨hm0, h⟩ := (hS m).mp hm
    have h5 := (le_riskAt hf hm0 hn).trans h
    have h6 : unitRisk f n + t * unitScale f f' n ≤ (2 * b + t * b) / n := by
      calc _ ≤ 2 * (b / n) + t * (1 * (b / n)) := by gcongr
        _ = _ := by ring
    have h7 := h5.trans h6
    rw [div_le_div_iff_of_pos_right hn'] at h7
    exact Finset.mem_Icc.mpr ⟨hm0, Nat.le_floor (by linarith)⟩
  have h8 := Finset.card_le_card h4
  rw [Nat.card_Icc, hc] at h8
  exact (by exact_mod_cast h8.trans_eq (by simp) : (levelCount f f' n t : ℝ) ≤ ⌊b * (3 + t)⌋₊).trans
    (Nat.floor_le (by positivity))

/-- The level never exceeds t by more than 2/√3+ε, and not at all for t ≥ 2. -/
theorem level_le (hf : UnitH1 f f') {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t →
    lev (bestCount f' n) (levelCount f f' n t) ≤ 2 / √3 + ε + t ∧
    (2 ≤ t → lev (bestCount f' n) (levelCount f f' n t) ≤ t) := by
  filter_upwards [level_count_le hf, scale_facts hf (max 6 (2 / ε))]
    with n h1 ⟨hn, hb1, _, hlb, _, _⟩ t ht
  have h2 := (le_max_left _ _).trans hlb
  have h3 := (le_max_right _ _).trans hlb
  rw [div_le_iff₀ hε] at h3
  set b := bestCount f' n
  have hb0 : 0 < b := by linarith
  have hN : log (levelCount f f' n t : ℝ) ≤ log b + (2 + t) := by
    rcases (Nat.cast_nonneg (α := ℝ) (levelCount f f' n t)).eq_or_lt with h | h
    · rw [← h, log_zero]; linarith
    · refine (log_le_log h (h1 t ht)).trans ?_
      rw [log_mul hb0.ne' (by linarith)]
      have := log_le_sub_one_of_pos (show 0 < 3 + t by linarith)
      linarith
  have h3' : (2 / √3) ^ 2 = 4 / 3 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
  have h4 : 1 ≤ 2 / √3 := by
    have : 0 < 2 / √3 := by positivity
    nlinarith
  refine ⟨lev_le (by linarith) (by positivity) ?_, fun ht2 => lev_le (by linarith) ht ?_⟩
  · have h5 : 4 / 3 + 2 * (ε + t) ≤ (2 / √3 + ε + t) ^ 2 := by
      have : (2 / √3 + ε + t) ^ 2 = (2 / √3) ^ 2 + 2 * (2 / √3) * (ε + t) + (ε + t) ^ 2 := by ring
      rw [this, h3']
      nlinarith [mul_nonneg (sub_nonneg.mpr h4) (show 0 ≤ ε + t by linarith), sq_nonneg (ε + t)]
    have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ log b by linarith)
    nlinarith [mul_nonneg ht (show 0 ≤ log b - 6 by linarith)]
  · have h5 : (2 + t) * log b ≤ t ^ 2 * log b := by gcongr; nlinarith
    nlinarith [mul_nonneg (show 0 ≤ t - 2 by linarith) (show 0 ≤ log b - 6 by linarith)]

/-- $\Phi_n$ is a finite supremum in $[0,2/\sqrt3+\epsilon]$. -/
theorem value_facts (hf : UnitH1 f f') {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    BddAbove (range fun t : {t : ℝ // 0 ≤ t} =>
      √(4 / 3 * (log (levelCount f f' n t) / log (bestCount f' n))) - t) ∧
    (∀ t : ℝ, 0 ≤ t → lev (bestCount f' n) (levelCount f f' n t) - t ≤ formulaValue f f' n) ∧
    0 ≤ formulaValue f f' n ∧ formulaValue f f' n ≤ 2 / √3 + ε := by
  filter_upwards [level_le hf hε] with n h
  have hbdd : BddAbove (range fun t : {t : ℝ // 0 ≤ t} =>
      √(4 / 3 * (log (levelCount f f' n t) / log (bestCount f' n))) - t) := by
    refine ⟨2 / √3 + ε, ?_⟩
    rintro _ ⟨t, rfl⟩
    have := (h t t.2).1
    rw [lev] at this
    dsimp only; linarith
  have h1 (t : ℝ) (ht : 0 ≤ t) :
      lev (bestCount f' n) (levelCount f f' n t) - t ≤ formulaValue f f' n :=
    le_ciSup hbdd ⟨t, ht⟩
  have : Nonempty {t : ℝ // 0 ≤ t} := ⟨⟨0, le_rfl⟩⟩
  refine ⟨hbdd, h1, ?_, ciSup_le fun t => ?_⟩
  · have := h1 0 le_rfl
    have h2 := lev_nonneg (bestCount f' n) (levelCount f f' n 0)
    linarith
  · have := (h t t.2).1
    rw [lev] at this
    linarith

/-- The level sets lie in the window. -/
theorem level_window (hf : UnitH1 f f') {T : ℕ} (hT : 0 < T) : ∀ᶠ n : ℕ in atTop, ∀ m, 0 < m →
    riskAt f n m ≤ unitRisk f n + 2 * unitScale f f' n → m ∈ win f' T n := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  obtain ⟨c, hc, h⟩ := risk_gap hf (1 / T) (by positivity)
  filter_upwards [h, scale_small hf (show 0 < c / 4 by positivity), scale_facts hf 1]
    with n h1 h2 ⟨hn, hb1, _⟩ m hm h3
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb : 0 < bestCount f' n := by linarith
  rw [mem_win hT hb, Near]
  by_contra hc'
  rw [not_le] at hc'
  have h4 := h1 m hm (by rw [one_div, inv_mul_lt_iff₀ hT']; exact hc')
  have h5 : bestCount f' n / n ≤ (m + bestCount f' n) / n := by
    gcongr; linarith [Nat.cast_nonneg (α := ℝ) m]
  have h6 : 0 < bestCount f' n / n := by positivity
  nlinarith

end OracleCount.RegularSecond.Formula
