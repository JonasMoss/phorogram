module

public import RegularSecond.LineFormula.Interface

/-! # The value of hindsight changes slowly with n, for every family of grids

$\Phi_{n+1}-\Phi_n\to0$, section 7(d). So its limit points form an interval. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineValues
open LineFormula
open Formula (lev lev_nonneg lev_mono)

variable {f f' : ℝ → ℝ} {Ω : Set ℝ} {𝒢 : Set (ℝ × ℝ)} {n n' : ℕ} {h a : ℝ}

theorem count_step (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (hn : 0 < n) :
    lineCount f' n ≤ lineCount f' (n + 1) ∧
    lineCount f' (n + 1) ≤ (1 + 1 / n) * lineCount f' n := by
  have hA := hf.slope_pos hΩ
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have b0 := hf.count_pos hΩ hn
  have b1 := hf.count_pos hΩ n.succ_pos
  have c1 := hf.count_cube hΩ n
  have c2 := hf.count_cube hΩ (n + 1)
  push_cast at c2
  constructor
  · refine le_of_pow_le_pow_left₀ three_ne_zero b1.le ?_
    rw [c1, c2]; gcongr; linarith
  · refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
    have h1 : 1 + 1 / (n:ℝ) ≤ (1 + 1 / n) ^ 3 := le_self_pow₀ (by simp) three_ne_zero
    calc _ = (1 + 1 / (n:ℝ)) * lineCount f' n ^ 3 := by rw [c1, c2]; field_simp
      _ ≤ _ := by rw [mul_pow]; gcongr

theorem log_step (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (hn : 0 < n) (hb : 1 ≤ lineCount f' n) :
    log (lineCount f' (n + 1)) ≤ log (lineCount f' n) + 1 / n := by
  obtain ⟨h1, h2⟩ := count_step hΩ hf hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h3 : (0:ℝ) < 1 + 1 / n := by positivity
  refine (log_le_log (by linarith) h2).trans ?_
  rw [log_mul h3.ne' (by linarith)]
  have := log_le_sub_one_of_pos h3
  linarith

theorem scale_step (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (hn : 0 < n) (hb : 1 ≤ lineCount f' n)
    (hl : 1 ≤ log (lineCount f' n)) :
    lineScale f f' (n + 1) ≤ (1 + 1 / n) * lineScale f f' n ∧
    lineScale f f' n ≤ (1 + 1 / n) * lineScale f f' (n + 1) := by
  obtain ⟨h1, h2⟩ := count_step hΩ hf hn
  have h3 := log_step hΩ hf hn hb
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h4 : 0 ≤ 1 / (n:ℝ) := by positivity
  have h5 := log_le_log (by linarith) h1
  rw [lineScale, lineScale]
  set b := lineCount f' n
  set b' := lineCount f' (n + 1)
  set Q := √(∫ x, f x ^ 2)
  have hQ : 0 ≤ Q := sqrt_nonneg _
  push_cast
  constructor
  · have k : √(b' * log b') ≤ (1 + 1 / n) * √(b * log b) := by
      refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, sq_sqrt (by positivity)]
      calc _ ≤ ((1 + 1 / n) * b) * ((1 + 1 / n) * log b) := by
            gcongr
            · linarith
            · nlinarith
        _ = _ := by ring
    calc _ ≤ Q * ((1 + 1 / n) * √(b * log b)) / n := by gcongr; linarith
      _ = _ := by ring
  · have k : √(b * log b) ≤ √(b' * log b') :=
      sqrt_le_sqrt (mul_le_mul h1 h5 (by linarith) (by linarith))
    calc _ ≤ Q * √(b' * log b') / n := by gcongr
      _ = _ := by field_simp

theorem risk_step (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (hh : 0 < h) (hn : 0 < n) :
    |risk f (n + 1) h a - risk f n h a| ≤ (1 / h + ∫ x, f x ^ 2) / n ^ 2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := bias_le_sq' (a := a) hh hf.sq
  have h2 := bias_nonneg f h a
  rw [hf.risk_bias hΩ hh hn, hf.risk_bias hΩ hh n.succ_pos]
  set q := ∫ x, f x ^ 2
  set E := bias f h a
  have hm : 0 < 1 / h := by positivity
  set m := 1 / h
  have e : E + m / ((n + 1 : ℕ) : ℝ) - (q - E) / ((n + 1 : ℕ) : ℝ) - (E + m / n - (q - E) / n) =
      ((q - E) - m) / (n * (n + 1)) := by push_cast; field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < n * (n + 1))]
  gcongr
  · rw [abs_le]; constructor <;> linarith
  · nlinarith

/-- Facts that hold for all large n. -/
def Tame (Ω : Set ℝ) (𝒢 : Set (ℝ × ℝ)) (f f' : ℝ → ℝ) (ε : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ 1 ≤ lineCount f' n ∧ 1 ≤ log (lineCount f' n) ∧ 0 < lineScale f f' n ∧
  (∀ h a, Fits Ω h a → risk f n h a ≤ bestRisk 𝒢 f n + 2 * lineScale f f' n →
    1 / h ≤ 2 * lineCount f' n) ∧
  (∀ t : ℝ, 0 ≤ t → lev (lineCount f' n) (lineLevel 𝒢 f f' n t) ≤ 2 / √3 + 1 + t ∧
    (2 ≤ t → lev (lineCount f' n) (lineLevel 𝒢 f f' n t) ≤ t)) ∧
  (∀ t : ℝ, 0 ≤ t → lev (lineCount f' n) (lineLevel 𝒢 f f' n t) - t ≤ lineValue 𝒢 f f' n) ∧
  0 ≤ lineValue 𝒢 f f' n ∧
  100 * (lineCount f' n / n ^ 2) ≤ ε * lineScale f f' n ∧ 100 / ε ≤ n ∧
  ∫ x, f x ^ 2 ≤ lineCount f' n

theorem tame_eventually (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (h𝒢 : 𝒢 ∈ lineFamilies Ω) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, Tame Ω 𝒢 f f' ε n := by
  have hA := hf.slope_pos hΩ
  have hQ : 0 < √(∫ x, f x ^ 2) := sqrt_pos.mpr hf.sq_pos
  filter_upwards [hf.scale_facts hΩ (max 1 (max (∫ x, f x ^ 2)
      (100 * (∫ x, f' x ^ 2) / (ε * √(∫ x, f x ^ 2))))),
    hf.level_window hΩ h𝒢 one_pos 2 two_pos.le, hf.level_le hΩ h𝒢 one_pos, hf.value_facts hΩ h𝒢 one_pos,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (100 / ε)] with n h1 h2 h3 h4 h6
  obtain ⟨hn, hb1, hR, hl, hγ⟩ := h1
  have r1 := (le_max_left _ _).trans hl
  have r2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have r3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨hn, hb1.le, r1, hγ, fun h a H k => ?_, h3, h4.2.1, h4.2.2.1, ?_, h6, r2⟩
  · linarith [(abs_le.mp (h2 h a H k)).2]
  · have hc := hf.count_cube hΩ n
    rw [lineScale]
    set b := lineCount f' n
    set A := ∫ x, f' x ^ 2
    set Q := √(∫ x, f x ^ 2)
    have hb0 : 0 < b := by linarith
    rw [div_le_iff₀ (by positivity)] at r3
    -- 100 b ≤ ε Q n
    have k1 : 100 * b ≤ ε * Q * n := by
      have k2 : 100 * A * b ≤ ε * Q * n * A := by
        have k3 : 100 * A * b ≤ (b * (ε * Q)) * b := by gcongr
        have k4 : b * b ≤ A * n / 6 := by rw [← hc]; nlinarith [mul_pos hb0 hb0]
        have k5 : 0 < ε * Q := by positivity
        have k6 : 0 < A * n := by positivity
        nlinarith [mul_le_mul_of_nonneg_left k4 k5.le, mul_pos k5 k6]
      have : 100 * b * A ≤ ε * Q * n * A := by linarith
      exact le_of_mul_le_mul_right this hA
    have k7 : 1 ≤ √(b * log b) := one_le_sqrt.mpr (by nlinarith)
    calc 100 * (b / (n:ℝ) ^ 2) = 100 * b * 1 / n ^ 2 := by ring
      _ ≤ ε * Q * n * √(b * log b) / n ^ 2 := by gcongr
      _ = _ := by field_simp

/-- One step, in either direction. -/
theorem value_compare (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (h𝒢 : 𝒢 ∈ lineFamilies Ω) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (H : Tame Ω 𝒢 f f' (ε / 8) n) (H' : Tame Ω 𝒢 f f' (ε / 8) n')
    (hγ : lineScale f f' n ≤ (1 + ε / 8) * lineScale f f' n')
    (hl : log (lineCount f' n') ≤ log (lineCount f' n) * (1 + ε / 8))
    (hr : ∀ h a, 0 < h → 1 / h ≤ 4 * lineCount f' n' →
      |risk f n' h a - risk f n h a| ≤ ε / 8 * lineScale f f' n')
    (hb : lineCount f' n ≤ 2 * lineCount f' n') :
    lineValue 𝒢 f f' n ≤ lineValue 𝒢 f f' n' + 2 * ε := by
  obtain ⟨hn, a1, a2, a3, a4, a5, a6, a7, -, a9, a10⟩ := H
  obtain ⟨hn', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := H'
  have fit {G : ℝ × ℝ} (hG : G ∈ 𝒢) := fits_of_mem h𝒢 hG
  set γ := lineScale f f' n
  set γ' := lineScale f f' n'
  set b := lineCount f' n
  set b' := lineCount f' n'
  -- the least risks agree
  have hU' : bestRisk 𝒢 f n ≥ bestRisk 𝒢 f n' - ε / 4 * γ' := by
    obtain ⟨G, hG, h1⟩ := LineH1.exists_risk h𝒢 f n (show 0 < min (2 * γ) (ε / 8 * γ') by positivity)
    have h2 := a4 _ _ (fit hG) (h1.trans (by linarith [min_le_left (2 * γ) (ε / 8 * γ')]))
    have h3 := (abs_le.mp (hr _ G.2 (fit hG).1 (by linarith))).2
    have := bestRisk_le f n' hG
    linarith [min_le_right (2 * γ) (ε / 8 * γ')]
  have hU : bestRisk 𝒢 f n' ≥ bestRisk 𝒢 f n - ε / 4 * γ' := by
    obtain ⟨G, hG, h1⟩ := LineH1.exists_risk h𝒢 f n' (show 0 < ε / 8 * γ' by positivity)
    have h2 := b4 _ _ (fit hG) (h1.trans (by nlinarith))
    have h3 := (abs_le.mp (hr _ G.2 (fit hG).1 (by linarith))).1
    have := bestRisk_le f n hG
    linarith
  have : Nonempty {t : ℝ // 0 ≤ t} := ⟨⟨0, le_rfl⟩⟩
  refine ciSup_le fun ⟨t, ht⟩ => ?_
  change lev b (lineLevel 𝒢 f f' n t) - t ≤ _
  rcases le_or_gt 2 t with h2 | h2
  · have := (a5 t ht).2 h2; linarith
  -- the level sets are nested
  have hN : lineLevel 𝒢 f f' n t ≤ lineLevel 𝒢 f f' n' (t + ε) := by
    obtain ⟨S, h3, h4⟩ := hf.level_set hΩ h𝒢 hn t
    obtain ⟨S', h5, h6⟩ := hf.level_set hΩ h𝒢 hn' (t + ε)
    rw [← h4, ← h6]
    refine Finset.card_le_card fun m hm => ?_
    obtain ⟨G, hG, m0, m1, h7⟩ := (h3 m).mp hm
    refine (h5 m).mpr ⟨G, hG, m0, m1, ?_⟩
    have h8 := a4 _ _ (fit hG) (h7.trans (by nlinarith))
    have h9 := (abs_le.mp (hr _ G.2 (fit hG).1 (by linarith))).2
    have h10 : t * γ ≤ t * ((1 + ε / 8) * γ') := by gcongr
    have h11 : t * (ε / 8 * γ') ≤ 2 * (ε / 8 * γ') := by gcongr
    have h12 : 0 < ε * γ' := by positivity
    change _ ≤ bestRisk 𝒢 f n' + (t + ε) * γ'
    change _ ≤ bestRisk 𝒢 f n + t * γ at h7
    linarith
  set N := lineLevel 𝒢 f f' n t
  set N' := lineLevel 𝒢 f f' n' (t + ε)
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · rw [h0, lev]; simp; linarith
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast h0
  have hNN : (N:ℝ) ≤ N' := by exact_mod_cast hN
  have k1 := (b5 (t + ε) (by linarith)).1
  have k2 := b6 (t + ε) (by linarith)
  change lev b' N' ≤ _ at k1
  change lev b' N' - _ ≤ _ at k2
  have k3 : lev b N ≤ (1 + ε / 8) * lev b' N' := by
    have hlN : 0 ≤ log (N':ℝ) := log_nonneg (hN1.trans hNN)
    refine (lev_mono (by linarith) hN1 hNN).trans ?_
    refine sqrt_le_iff.mpr ⟨by have := lev_nonneg b' N'; positivity, ?_⟩
    rw [mul_pow, lev, sq_sqrt (by have : 0 < log b' := by linarith
                                  positivity)]
    have : log (N':ℝ) / log b ≤ (1 + ε / 8) * (log N' / log b') := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
      calc _ ≤ log (N':ℝ) * (log b * (1 + ε / 8)) := by gcongr
        _ = _ := by ring
    have h13 : 0 ≤ log (N':ℝ) / log b' := div_nonneg hlN (by linarith)
    nlinarith [mul_nonneg h13 hε.le, mul_nonneg h13 (sq_nonneg ε)]
  have k4 : 2 / √3 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ √(3:ℝ) := one_le_sqrt.mpr (by norm_num)
    linarith
  have k5 : lev b' N' ≤ 6 := by linarith
  nlinarith

/-- **The value changes slowly.** -/
theorem value_slow (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (h𝒢 : 𝒢 ∈ lineFamilies Ω) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, |lineValue 𝒢 f f' (n + 1) - lineValue 𝒢 f f' n| ≤ ε := by
  set e := min (ε / 2) 1
  have he : 0 < e := by positivity
  have he1 : e ≤ 1 := min_le_right _ _
  have he2 : 2 * e ≤ ε := by have := min_le_left (ε / 2) 1; linarith
  have ht := tame_eventually hΩ hf h𝒢 (show 0 < e / 8 by positivity)
  filter_upwards [ht, (tendsto_add_atTop_nat 1).eventually ht] with n H H'
  have K := H
  have K' := H'
  obtain ⟨hn, a1, a2, a3, -, -, -, -, a8, a9, a10⟩ := H
  obtain ⟨-, b1, b2, b3, -, -, -, -, -, -, -⟩ := H'
  obtain ⟨c1, c2⟩ := count_step hΩ hf hn
  obtain ⟨d1, d2⟩ := scale_step hΩ hf hn a1 a2
  have c3 := log_step hΩ hf hn a1
  have c4 := log_le_log (by linarith) c1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1n : 1 / (n:ℝ) ≤ e / 8 / 100 := by
    rw [div_le_iff₀ (by positivity)] at a9
    rw [div_le_iff₀ hn']; linarith
  have h0n : 0 < 1 / (n:ℝ) := by positivity
  set b := lineCount f' n
  set b' := lineCount f' (n + 1)
  set γ := lineScale f f' n
  set γ' := lineScale f f' (n + 1)
  have risk (h a : ℝ) (hh : 0 < h) (hmb : 1 / h ≤ 9 * b) :
      |risk f (n + 1) h a - risk f n h a| ≤ e / 8 / 10 * γ := by
    refine (risk_step hΩ hf hh hn).trans ?_
    calc _ ≤ (10 * b) / (n:ℝ) ^ 2 := by gcongr; linarith
      _ = 100 * (b / n ^ 2) / 10 := by ring
      _ ≤ e / 8 * γ / 10 := by gcongr
      _ = _ := by ring
  have g1 : γ' ≤ (1 + e / 8) * γ := d1.trans (mul_le_mul_of_nonneg_right (by linarith) a3.le)
  have g2 : γ ≤ (1 + e / 8) * γ' := d2.trans (mul_le_mul_of_nonneg_right (by linarith) b3.le)
  have b2' : b' ≤ 2 * b := c2.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have u1 := value_compare hΩ hf h𝒢 he he1 K K' g2 (by nlinarith) (fun h a hh k =>
    (risk h a hh (by linarith)).trans (by nlinarith)) (by linarith)
  have u2 := value_compare hΩ hf h𝒢 he he1 K' K g1 (by nlinarith) (fun h a hh k => by
    rw [abs_sub_comm]
    exact (risk h a hh (by linarith)).trans (by nlinarith)) (by linarith)
  rw [abs_le]
  constructor <;> linarith

end OracleCount.RegularSecond.LineValues
