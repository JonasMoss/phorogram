module

public import RegularSecond.Formula.Risk

/-! # Lemma 1(ii): no grid far from m₀ is good, for all numbers of bins at once

Up to m = Bn the lower tail bound `LossTail` is enough, $D_m\ge-C\sqrt{m\log n}/n=o(m/n)$. With more
bins the loss is at least a constant. Few bins have a large bias. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Formula

variable {f f' : ℝ → ℝ} {n m : ℕ}

/-- The noise from below, for all m from a multiple of m₀ on, off an event of probability O(1/n). -/
theorem noise_below (hf : UnitH1 f f') {d B : ℝ} (hd : 0 < d) (hB : 0 < B) : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n : ℕ in atTop, sampleLaw f n {X | ¬ (Inside X ∧ ∀ m : ℕ, d * bestCount f' n ≤ m →
      (m:ℝ) ≤ B * n → -noise f m X ≤ C * √(m * log n) / n)} ≤ ENNReal.ofReal (C / n) := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  obtain ⟨C, hC, h⟩ := Noise.lossTail hf (d * (slopeEnergy f' / 6) ^ (1 / 3 : ℝ)) (by positivity) B hB
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with n h1
  refine le_trans (measure_mono_ae ?_) h1
  filter_upwards [hf.ae_mem n] with X hX hn
  simp only [not_and, not_forall, not_le] at hn
  obtain ⟨m, a1, a2, a3⟩ := hn hX
  exact ⟨m, by rw [mul_assoc, ← bestCount_eq hA]; exact a1, a2, a3⟩

/-- $C\sqrt{m\log n}/n$ is small against m/n from a multiple of m₀ on. -/
theorem root_small (hf : UnitH1 f f') {d C ε : ℝ} (hd : 0 < d) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, d * bestCount f' n ≤ m → C * √(m * log n) / n ≤ ε * (m / n) := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  filter_upwards [Noise.log_le_best hf 1 ((C / ε) ^ 2 / d) one_pos, eventually_ge_atTop 1]
    with n h1 h2 m hm
  have hn : (0:ℝ) < n := by exact_mod_cast h2
  rw [pow_one, rpow_one] at h1
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have h3 : √(m * log n) ≤ ε / C * m := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h4 : (C / ε) ^ 2 * log n ≤ m := by
      calc _ = d * ((C / ε) ^ 2 / d * log n) := by field_simp
        _ ≤ d * bestCount f' n := by gcongr
        _ ≤ _ := hm
    calc _ = (ε / C) ^ 2 * m * ((C / ε) ^ 2 * log n) := by field_simp
      _ ≤ (ε / C) ^ 2 * m * m := by gcongr
      _ = _ := by ring
  calc _ ≤ C * (ε / C * m) / n := by gcongr
    _ = _ := by field_simp

/-- **Lemma 1(ii)**, with a margin and a rate. -/
theorem loss_gap (hf : UnitH1 f f') : LossGap f f' := by
  intro ε hε
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  obtain ⟨F, hF1, hF⟩ := hf.bounded
  obtain ⟨c₀, hc₀, hb⟩ := unit_bias_lower hf
  obtain ⟨c, hc, hgap⟩ := risk_gap hf ε hε
  set A := slopeEnergy f' with hAd
  set c' := min (c / 2) (1 / 4)
  have hc' : 0 < c' := by positivity
  set d := min 1 √(6 * c₀ / (3 * A))
  have hd : 0 < d := by positivity
  have hd2 : d ^ 2 ≤ 6 * c₀ / (3 * A) := by
    calc _ ≤ √(6 * c₀ / (3 * A)) ^ 2 := by gcongr; exact min_le_right _ _
      _ = _ := Real.sq_sqrt (by positivity)
  obtain ⟨C, hC, hP⟩ := noise_below hf hd (show 0 < 8 * F by positivity)
  refine ⟨c', hc', C, hC, ?_⟩
  filter_upwards [hP, hgap, root_small hf hd hC (half_pos hc), unitRisk_upper hf
    (show (0:ℝ) < 1 / 2 by norm_num), eventually_ge_atTop 1,
    (tendsto_bestCount hA).eventually_ge_atTop (max 1 A)] with n h1 h2 h3 h4 h5 h6
  refine le_trans (measure_mono fun X hX => ?_) h1
  rw [mem_ofPred_eq] at hX ⊢
  refine fun hn => hX ?_
  obtain ⟨hin, hno⟩ := hn
  refine ⟨hin, fun m hm hfar => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast h5
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hcube := bestCount_cube hA n
  rw [← hAd] at hcube
  have hM1 := (le_max_left _ _).trans h6
  have hM2 := (le_max_right _ _).trans h6
  have hfl : floorRisk f' n = 3 / 2 * (bestCount f' n / n) := by rw [floorRisk]; ring
  set b := bestCount f' n
  have hb0 : 0 < b := by linarith
  have hbn : 0 < b / n := by positivity
  have hc1 : c' ≤ c / 2 := min_le_left _ _
  have hc2 : c' ≤ 1 / 4 := min_le_right _ _
  have hadd : ((m:ℝ) + b) / n = m / n + b / n := add_div _ _ _
  have hmn : 0 < (m:ℝ) / n := by positivity
  rcases lt_or_ge (m:ℝ) (d * b) with k | k
  · refine le_trans ?_ ((hb m hm).trans (bias_le_loss hf hm h5 hin))
    have a1 : 3 * (b / n) ≤ c₀ / m ^ 2 := by
      calc _ = c₀ / (6 * c₀ / (3 * A) * b ^ 2) := by
            have hn2 : (n:ℝ) = 6 * b ^ 3 / A := by rw [hcube]; field_simp
            rw [hn2]; field_simp
        _ ≤ c₀ / (d ^ 2 * b ^ 2) := by gcongr
        _ = c₀ / (d * b) ^ 2 := by rw [mul_pow]
        _ ≤ _ := by gcongr
    have a2 : (m:ℝ) / n ≤ b / n := by
      gcongr
      have : d * b ≤ 1 * b := by gcongr; exact min_le_left _ _
      linarith
    rw [hadd]; nlinarith
  rcases le_or_gt (m:ℝ) (8 * F * n) with k2 | k2
  · rw [lossAt_eq_noise hf hm h5 hin]
    have a1 := h2 m hm hfar
    have a2 := h3 m k
    have a3 := hno m k k2
    rw [hadd] at a1 ⊢
    nlinarith
  · refine le_trans ?_ (many_bins hf hF hm h5 hin)
    have a1 : 8 * F ≤ m / n := by rw [le_div_iff₀ hn']; exact k2.le
    have a2 : b / n ≤ 1 := by
      have hn2 : (n:ℝ) = 6 * b ^ 3 / A := by rw [hcube]; field_simp
      rw [div_le_one hn', hn2, le_div_iff₀ hA]
      nlinarith [mul_pos hb0 hb0, mul_pos (mul_pos hb0 hb0) hb0]
    rw [hadd]; nlinarith

end OracleCount.RegularSecond.Formula
