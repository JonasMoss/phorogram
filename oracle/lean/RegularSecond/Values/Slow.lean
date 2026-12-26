module

public import RegularSecond.Formula.Main

/-! # The value of hindsight changes slowly with n

$\Phi_{n+1}-\Phi_n\to0$. So its limit points form an interval. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Values
open Formula

variable {f f' : ℝ → ℝ} {n n' m : ℕ}

theorem best_step (hf : UnitH1 f f') (hn : 0 < n) : bestCount f' n ≤ bestCount f' (n + 1) ∧
    bestCount f' (n + 1) ≤ (1 + 1 / n) * bestCount f' n := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have b0 := bestCount_pos hA hn
  have c1 := bestCount_cube hA n
  have c2 := bestCount_cube hA (n + 1)
  push_cast at c2
  constructor
  · refine le_of_pow_le_pow_left₀ three_ne_zero (bestCount_nonneg _ _) ?_
    rw [c1, c2]; gcongr; linarith
  · refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
    have h1 : 1 + 1 / (n:ℝ) ≤ (1 + 1 / n) ^ 3 := le_self_pow₀ (by simp) three_ne_zero
    calc _ = (1 + 1 / (n:ℝ)) * bestCount f' n ^ 3 := by rw [c1, c2]; field_simp
      _ ≤ _ := by rw [mul_pow]; gcongr

theorem log_step (hf : UnitH1 f f') (hn : 0 < n) (hb : 1 ≤ bestCount f' n) :
    log (bestCount f' (n + 1)) ≤ log (bestCount f' n) + 1 / n := by
  obtain ⟨h1, h2⟩ := best_step hf hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h3 : (0:ℝ) < 1 + 1 / n := by positivity
  refine (log_le_log (by linarith) h2).trans ?_
  rw [log_mul h3.ne' (by linarith)]
  have := log_le_sub_one_of_pos h3
  linarith

theorem scale_step (hf : UnitH1 f f') (hn : 0 < n) (hb : 1 ≤ bestCount f' n)
    (hl : 1 ≤ log (bestCount f' n)) :
    unitScale f f' (n + 1) ≤ (1 + 1 / n) * unitScale f f' n ∧
    unitScale f f' n ≤ (1 + 1 / n) * unitScale f f' (n + 1) := by
  obtain ⟨h1, h2⟩ := best_step hf hn
  have h3 := log_step hf hn hb
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h4 : 0 ≤ 1 / (n:ℝ) := by positivity
  have h5 := log_le_log (by linarith) h1
  rw [unitScale, unitScale]
  set b := bestCount f' n
  set b' := bestCount f' (n + 1)
  set Q := √(∫ x in (0:ℝ)..1, f x ^ 2)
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

theorem risk_step (hf : UnitH1 f f') (hm : 0 < m) (hn : 0 < n) :
    |riskAt f (n + 1) m - riskAt f n m| ≤ (m + ∫ x, f x ^ 2) / n ^ 2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := bias_le_sq hf hm
  have h2 := bias_nonneg f (1 / m) 0
  rw [riskAt_eq' hf hm hn, riskAt_eq' hf hm n.succ_pos]
  set q := ∫ x, f x ^ 2
  set E := bias f (1 / m) 0
  have e : E + (m:ℝ) / ((n + 1 : ℕ) : ℝ) - (q - E) / ((n + 1 : ℕ) : ℝ) - (E + m / n - (q - E) / n) =
      ((q - E) - m) / (n * (n + 1)) := by push_cast; field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < n * (n + 1))]
  have hm' : (0:ℝ) ≤ m := Nat.cast_nonneg _
  gcongr
  · rw [abs_le]; constructor <;> linarith
  · nlinarith

/-- Facts that hold for all large n. -/
def Tame (f f' : ℝ → ℝ) (ε : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ 1 ≤ bestCount f' n ∧ 1 ≤ log (bestCount f' n) ∧ 0 < unitScale f f' n ∧
  (∀ m, 0 < m → riskAt f n m ≤ unitRisk f n + 2 * unitScale f f' n → (m:ℝ) ≤ 2 * bestCount f' n) ∧
  (∀ t : ℝ, 0 ≤ t → lev (bestCount f' n) (levelCount f f' n t) ≤ 2 / √3 + 1 + t ∧
    (2 ≤ t → lev (bestCount f' n) (levelCount f f' n t) ≤ t)) ∧
  (∀ t : ℝ, 0 ≤ t → lev (bestCount f' n) (levelCount f f' n t) - t ≤ formulaValue f f' n) ∧
  0 ≤ formulaValue f f' n ∧
  100 * (bestCount f' n / n ^ 2) ≤ ε * unitScale f f' n ∧ 100 / ε ≤ n ∧
  ∫ x, f x ^ 2 ≤ bestCount f' n

theorem tame_eventually (hf : UnitH1 f f') {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, Tame f f' ε n := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  filter_upwards [scale_facts hf (max 1 (max (∫ x, f x ^ 2) (slopeEnergy f'))),
    level_window hf one_pos, level_le hf one_pos, value_facts hf one_pos, small_scale hf 100 hε,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (100 / ε)] with n h1 h2 h3 h4 h5 h6
  obtain ⟨hn, hb1, hR, hl, hγ, -⟩ := h1
  have r1 := (le_max_left _ _).trans hl
  have r2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have r3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨hn, hb1.le, r1, hγ, fun m hm h => ?_, h3, h4.2.1, h4.2.2.1, ?_, h6, r2⟩
  · have := (mem_win one_pos (by linarith)).mp (h2 m hm h)
    rw [Near, Nat.cast_one, one_mul] at this
    linarith [(abs_le.mp this).2]
  · refine le_trans ?_ h5
    have hc := bestCount_cube hA n
    set b := bestCount f' n
    have hb0 : 0 < b := by linarith
    have hbn : b ≤ n := by
      have k : slopeEnergy f' * b ≤ slopeEnergy f' * n := by
        have k1 : b ^ 2 ≤ b ^ 3 := pow_le_pow_right₀ hb1.le (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_right r3 hb0.le, pow_pos hb0 2]
      exact le_of_mul_le_mul_left k hA
    have hs : √b ≤ n := by
      refine le_trans ?_ hbn
      exact sqrt_le_iff.mpr ⟨hb0.le, by nlinarith⟩
    have : b / (n:ℝ) ^ 2 ≤ √b / n := by
      rw [div_le_div_iff₀ (by positivity) hn']
      have hss : √b * √b = b := mul_self_sqrt hb0.le
      nlinarith [sqrt_nonneg b, mul_le_mul_of_nonneg_left hs (mul_nonneg (sqrt_nonneg b) hn'.le)]
    linarith

/-- One step, in either direction. -/
theorem value_compare (hf : UnitH1 f f') {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (H : Tame f f' (ε / 8) n)
    (H' : Tame f f' (ε / 8) n')
    (hγ : unitScale f f' n ≤ (1 + ε / 8) * unitScale f f' n')
    (hl : log (bestCount f' n') ≤ log (bestCount f' n) * (1 + ε / 8))
    (hr : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ 4 * bestCount f' n' →
      |riskAt f n' m - riskAt f n m| ≤ ε / 8 * unitScale f f' n')
    (hb : bestCount f' n ≤ 2 * bestCount f' n') :
    formulaValue f f' n ≤ formulaValue f f' n' + 2 * ε := by
  obtain ⟨hn, a1, a2, a3, a4, a5, a6, a7, -, a9, a10⟩ := H
  obtain ⟨hn', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := H'
  set γ := unitScale f f' n
  set γ' := unitScale f f' n'
  set b := bestCount f' n
  set b' := bestCount f' n'
  -- the least risks agree
  have hU : unitRisk f n' ≥ unitRisk f n - ε / 4 * γ' := by
    obtain ⟨m, hm, h1⟩ := exists_risk f n' (show 0 < ε / 8 * γ' by positivity)
    have h2 := b4 m hm (h1.trans (by nlinarith))
    have h3 := (abs_le.mp (hr m hm (by linarith))).1
    have := unitRisk_le f n hm
    linarith
  have hU' : unitRisk f n ≥ unitRisk f n' - ε / 4 * γ' := by
    obtain ⟨m, hm, h1⟩ := exists_risk f n (show 0 < min (2 * γ) (ε / 8 * γ') by positivity)
    have h2 := a4 m hm (h1.trans (by linarith [min_le_left (2 * γ) (ε / 8 * γ')]))
    have h3 := (abs_le.mp (hr m hm (by linarith))).2
    have := unitRisk_le f n' hm
    linarith [min_le_right (2 * γ) (ε / 8 * γ')]
  have : Nonempty {t : ℝ // 0 ≤ t} := ⟨⟨0, le_rfl⟩⟩
  refine ciSup_le fun ⟨t, ht⟩ => ?_
  change lev b (levelCount f f' n t) - t ≤ _
  rcases le_or_gt 2 t with h2 | h2
  · have := (a5 t ht).2 h2; linarith
  -- the level sets are nested
  have hN : levelCount f f' n t ≤ levelCount f f' n' (t + ε) := by
    obtain ⟨S, h3, h4⟩ := level_set hf hn t
    obtain ⟨S', h5, h6⟩ := level_set hf hn' (t + ε)
    rw [← h4, ← h6]
    refine Finset.card_le_card fun m hm => ?_
    obtain ⟨hm0, h7⟩ := (h3 m).mp hm
    refine (h5 m).mpr ⟨hm0, ?_⟩
    have h8 := a4 m hm0 (h7.trans (by nlinarith))
    have h9 := (abs_le.mp (hr m hm0 (by linarith))).2
    have h10 : t * γ ≤ t * ((1 + ε / 8) * γ') := by gcongr
    have h11 : t * (ε / 8 * γ') ≤ 2 * (ε / 8 * γ') := by gcongr
    have h12 : 0 < ε * γ' := by positivity
    change _ ≤ unitRisk f n' + (t + ε) * γ'
    change _ ≤ unitRisk f n + t * γ at h7
    linarith
  set N := levelCount f f' n t
  set N' := levelCount f f' n' (t + ε)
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
theorem value_slow (hf : UnitH1 f f') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |formulaValue f f' (n + 1) - formulaValue f f' n| ≤ ε := by
  set e := min (ε / 2) 1
  have he : 0 < e := by positivity
  have he1 : e ≤ 1 := min_le_right _ _
  have he2 : 2 * e ≤ ε := by have := min_le_left (ε / 2) 1; linarith
  have ht := tame_eventually hf (show 0 < e / 8 by positivity)
  filter_upwards [ht, (tendsto_add_atTop_nat 1).eventually ht] with n H H'
  have K := H
  have K' := H'
  obtain ⟨hn, a1, a2, a3, -, -, -, -, a8, a9, a10⟩ := H
  obtain ⟨-, b1, b2, b3, -, -, -, -, -, -, -⟩ := H'
  obtain ⟨c1, c2⟩ := best_step hf hn
  obtain ⟨d1, d2⟩ := scale_step hf hn a1 a2
  have c3 := log_step hf hn a1
  have c4 := log_le_log (by linarith) c1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1n : 1 / (n:ℝ) ≤ e / 8 / 100 := by
    rw [div_le_iff₀ (by positivity)] at a9
    rw [div_le_iff₀ hn']; linarith
  have h0n : 0 < 1 / (n:ℝ) := by positivity
  set b := bestCount f' n
  set b' := bestCount f' (n + 1)
  set γ := unitScale f f' n
  set γ' := unitScale f f' (n + 1)
  have risk (m : ℕ) (hm : 0 < m) (hmb : (m:ℝ) ≤ 9 * b) :
      |riskAt f (n + 1) m - riskAt f n m| ≤ e / 8 / 10 * γ := by
    refine (risk_step hf hm hn).trans ?_
    calc _ ≤ (10 * b) / (n:ℝ) ^ 2 := by gcongr; linarith
      _ = 100 * (b / n ^ 2) / 10 := by ring
      _ ≤ e / 8 * γ / 10 := by gcongr
      _ = _ := by ring
  have g1 : γ' ≤ (1 + e / 8) * γ := d1.trans (mul_le_mul_of_nonneg_right (by linarith) a3.le)
  have g2 : γ ≤ (1 + e / 8) * γ' := d2.trans (mul_le_mul_of_nonneg_right (by linarith) b3.le)
  have b2' : b' ≤ 2 * b := c2.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have u1 := value_compare hf he he1 K K' g2 (by nlinarith) (fun m hm h =>
    (risk m hm (by linarith)).trans (by nlinarith)) (by linarith)
  have u2 := value_compare hf he he1 K' K g1 (by nlinarith) (fun m hm h => by
    rw [abs_sub_comm]
    exact (risk m hm (by linarith)).trans (by nlinarith)) (by linarith)
  rw [abs_le]
  constructor <;> linarith

end OracleCount.RegularSecond.Values
