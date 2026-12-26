module

public import RegularSecond.LineFormula.Risk
public import RegularSecond.Formula.Level

/-! # The level sets of the risk and the size of $\Phi_n$, for every family of grids -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
open LineFormula
open Formula (lev lev_nonneg lev_le lev_add lev_mono)

variable {f f' : ℝ → ℝ} {Ω : Set ℝ} {h a : ℝ} {n : ℕ} {𝒢 : Set (ℝ × ℝ)}

namespace LineH1

theorem exists_risk {𝒢 : Set (ℝ × ℝ)} (h𝒢 : 𝒢 ∈ lineFamilies Ω) (f : ℝ → ℝ) (n : ℕ) {x : ℝ}
    (hx : 0 < x) : ∃ G ∈ 𝒢, risk f n G.1 G.2 ≤ bestRisk 𝒢 f n + x := by
  have : Nonempty 𝒢 := ⟨⟨_, nat_mem h𝒢 one_pos⟩⟩
  obtain ⟨G, hG⟩ := exists_lt_of_ciInf_lt (show bestRisk 𝒢 f n < bestRisk 𝒢 f n + x by linarith)
  exact ⟨G, G.2, hG.le⟩

variable (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
include hΩ hf

/-- γ_n is small against the least risk. -/
theorem scale_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, lineScale f f' n ≤ ε * (lineCount f' n / n) := by
  have hb := count_tendsto hΩ hf
  have hQ := (sq_pos hf).le
  set Q := ∫ x, f x ^ 2 with hQd
  have h3 := hb.eventually (isLittleO_log_id_atTop.bound (show 0 < ε ^ 2 / (Q + 1) by positivity))
  filter_upwards [h3, hb.eventually_ge_atTop 1] with n h2 h3
  set b := lineCount f' n
  have hl : 0 ≤ log b := log_nonneg h3
  rw [id, Real.norm_of_nonneg hl, Real.norm_of_nonneg (by positivity)] at h2
  have h4 : (Q + 1) * log b ≤ ε ^ 2 * b := by
    calc _ ≤ (Q + 1) * (ε ^ 2 / (Q + 1) * b) := by gcongr
      _ = _ := by field_simp
  have h5 : √Q * √(b * log b) ≤ ε * b := by
    rw [← sqrt_mul hQ]
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith
  calc lineScale f f' n = √Q * √(b * log b) / n := rfl
    _ ≤ ε * b / n := by gcongr
    _ = _ := by ring

/-- Constants for all large n. -/
theorem scale_facts (R : ℝ) : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 1 < lineCount f' n ∧
    R ≤ lineCount f' n ∧ R ≤ log (lineCount f' n) ∧ 0 < lineScale f f' n := by
  have hb := count_tendsto hΩ hf
  have hq := sq_pos hf
  filter_upwards [eventually_gt_atTop 0, hb.eventually_gt_atTop 1, hb.eventually_ge_atTop R,
    (tendsto_log_atTop.comp hb).eventually_ge_atTop R] with n h1 h2 h3 h4
  have hl := log_pos h2
  have hn' : (0:ℝ) < n := by exact_mod_cast h1
  have hb0 : 0 < lineCount f' n := by linarith
  exact ⟨h1, h2, h3, h4, by unfold lineScale; positivity⟩

/-- The level sets are finite. -/
theorem level_set (h𝒢 : 𝒢 ∈ lineFamilies Ω) (hn : 0 < n) (t : ℝ) : ∃ S : Finset ℕ,
    (∀ m : ℕ, m ∈ S ↔ ∃ G ∈ 𝒢, (m:ℝ) ≤ 1 / G.1 ∧ 1 / G.1 < m + 1 ∧
      risk f n G.1 G.2 ≤ bestRisk 𝒢 f n + t * lineScale f f' n) ∧
    S.card = lineLevel 𝒢 f f' n t := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hfin : {m : ℕ | ∃ G ∈ 𝒢, (m:ℝ) ≤ 1 / G.1 ∧ 1 / G.1 < m + 1 ∧
      risk f n G.1 G.2 ≤ bestRisk 𝒢 f n + t * lineScale f f' n}.Finite := by
    refine (finite_Iic ⌊(bestRisk 𝒢 f n + t * lineScale f f' n) * n + ∫ x, f x ^ 2⌋₊).subset ?_
    rintro m ⟨G, hG, h1, _, h2⟩
    have h3 := (le_risk hΩ hf (fits_of_mem h𝒢 hG).1 hn).trans h2
    rw [div_le_iff₀ hn'] at h3
    exact Nat.le_floor (by linarith)
  refine ⟨hfin.toFinset, fun m => by simp, ?_⟩
  rw [← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq]; rfl

/-- The number of integers near a level set is at most of order (3+t) m₀. -/
theorem level_count_le (h𝒢 : 𝒢 ∈ lineFamilies Ω) : ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t →
    (lineLevel 𝒢 f f' n t : ℝ) ≤ lineCount f' n * (4 + t) := by
  filter_upwards [best_two hΩ hf h𝒢, scale_small hΩ hf one_pos, eventually_gt_atTop 0,
    (count_tendsto hΩ hf).eventually_ge_atTop (max 1 (∫ x, f x ^ 2))] with n h1 h2 hn h3 t ht
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨S, hS, hc⟩ := level_set hΩ hf h𝒢 hn t
  have hb1 := (le_max_left _ _).trans h3
  have hb2 := (le_max_right _ _).trans h3
  set b := lineCount f' n
  have hb : 0 ≤ b := hq.trans hb2
  have h4 : S ⊆ Finset.range (⌊b * (3 + t)⌋₊ + 1) := by
    intro m hm
    obtain ⟨G, hG, h, _, h'⟩ := (hS m).mp hm
    have h5 := (le_risk hΩ hf (fits_of_mem h𝒢 hG).1 hn).trans h'
    have h6 : bestRisk 𝒢 f n + t * lineScale f f' n ≤ (2 * b + t * b) / n := by
      calc _ ≤ 2 * (b / n) + t * (1 * (b / n)) := by gcongr
        _ = _ := by ring
    have h7 := h5.trans h6
    rw [div_le_div_iff_of_pos_right hn'] at h7
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by linarith)))
  have h8 := Finset.card_le_card h4
  rw [Finset.card_range, hc] at h8
  have h9 : (lineLevel 𝒢 f f' n t : ℝ) ≤ ⌊b * (3 + t)⌋₊ + 1 := by exact_mod_cast h8
  have := Nat.floor_le (show 0 ≤ b * (3 + t) by positivity)
  linarith

/-- The level never exceeds t by more than 2/√3+ε, and not at all for t ≥ 2. -/
theorem level_le (h𝒢 : 𝒢 ∈ lineFamilies Ω) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ t : ℝ, 0 ≤ t →
    lev (lineCount f' n) (lineLevel 𝒢 f f' n t) ≤ 2 / √3 + ε + t ∧
    (2 ≤ t → lev (lineCount f' n) (lineLevel 𝒢 f f' n t) ≤ t) := by
  filter_upwards [level_count_le hΩ hf h𝒢, scale_facts hΩ hf (max 6 (2 / ε))]
    with n h1 ⟨hn, hb1, _, hlb, _⟩ t ht
  have h2 := (le_max_left _ _).trans hlb
  have h3 := (le_max_right _ _).trans hlb
  rw [div_le_iff₀ hε] at h3
  set b := lineCount f' n
  have hb0 : 0 < b := by linarith
  have hN : log (lineLevel 𝒢 f f' n t : ℝ) ≤ log b + (2 + t / 2) := by
    rcases (Nat.cast_nonneg (α := ℝ) (lineLevel 𝒢 f f' n t)).eq_or_lt with h | h
    · rw [← h, log_zero]; linarith
    · refine (log_le_log h (h1 t ht)).trans ?_
      rw [log_mul hb0.ne' (by linarith)]
      have h4 : 4 + t = 4 * (1 + t / 4) := by ring
      rw [h4, log_mul (by norm_num) (by linarith)]
      have h5 := log_le_sub_one_of_pos (show 0 < 1 + t / 4 by linarith)
      have h6 : log 4 ≤ 2 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, log_pow]
        have := log_two_lt_d9
        push_cast; linarith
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
theorem value_facts (h𝒢 : 𝒢 ∈ lineFamilies Ω) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    BddAbove (range fun t : {t : ℝ // 0 ≤ t} =>
      √(4 / 3 * (log (lineLevel 𝒢 f f' n t) / log (lineCount f' n))) - t) ∧
    (∀ t : ℝ, 0 ≤ t → lev (lineCount f' n) (lineLevel 𝒢 f f' n t) - t ≤ lineValue 𝒢 f f' n) ∧
    0 ≤ lineValue 𝒢 f f' n ∧ lineValue 𝒢 f f' n ≤ 2 / √3 + ε := by
  filter_upwards [level_le hΩ hf h𝒢 hε] with n h
  have hbdd : BddAbove (range fun t : {t : ℝ // 0 ≤ t} =>
      √(4 / 3 * (log (lineLevel 𝒢 f f' n t) / log (lineCount f' n))) - t) := by
    refine ⟨2 / √3 + ε, ?_⟩
    rintro _ ⟨t, rfl⟩
    have := (h t t.2).1
    rw [lev] at this
    dsimp only; linarith
  have h1 (t : ℝ) (ht : 0 ≤ t) :
      lev (lineCount f' n) (lineLevel 𝒢 f f' n t) - t ≤ lineValue 𝒢 f f' n :=
    le_ciSup hbdd ⟨t, ht⟩
  have : Nonempty {t : ℝ // 0 ≤ t} := ⟨⟨0, le_rfl⟩⟩
  refine ⟨hbdd, h1, ?_, ciSup_le fun t => ?_⟩
  · have := h1 0 le_rfl
    have h2 := lev_nonneg (lineCount f' n) (lineLevel 𝒢 f f' n 0)
    linarith
  · have := (h t t.2).1
    rw [lev] at this
    linarith

/-- The level sets lie near m₀. -/
theorem level_window (h𝒢 : 𝒢 ∈ lineFamilies Ω) {ε : ℝ} (hε : 0 < ε) (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∀ h a, Fits Ω h a → risk f n h a ≤ bestRisk 𝒢 f n + K * lineScale f f' n →
      |1 / h - lineCount f' n| ≤ ε * lineCount f' n := by
  obtain ⟨c, hc, h⟩ := risk_gap hΩ hf h𝒢 hε
  filter_upwards [h, scale_small hΩ hf (show 0 < c / (2 * (K + 1)) by positivity),
    scale_facts hΩ hf 1] with n h1 h2 ⟨hn, hb1, _⟩ h a H h3
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb : 0 < lineCount f' n := by linarith
  by_contra hc'
  have h4 := h1 h a H (not_le.mp hc')
  have hx : 0 < 1 / h := by have := H.1; positivity
  have h5 : lineCount f' n / n ≤ (1 / h + lineCount f' n) / n := by gcongr; linarith
  have h6 : 0 < lineCount f' n / n := by positivity
  have h7 : K * lineScale f f' n ≤ c / 2 * (lineCount f' n / n) := by
    calc _ ≤ K * (c / (2 * (K + 1)) * (lineCount f' n / n)) := by gcongr
      _ = K / (K + 1) * (c / 2 * (lineCount f' n / n)) := by field_simp
      _ ≤ 1 * (c / 2 * (lineCount f' n / n)) := by
          gcongr; rw [div_le_one (by positivity)]; linarith
      _ = _ := one_mul _
  nlinarith

end LineH1
end OracleCount.RegularSecond
