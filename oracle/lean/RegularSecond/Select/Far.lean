module

public import RegularSecond.Select.Likely

/-! # The loss for all numbers of bins

Off the event of `LossTail` the loss exceeds the least risk for every m away from m₀, and falls
short of it by O(γ_n) at most for m near m₀. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ} {n m : ℕ}

theorem bias_le_loss (hf : UnitH1 f f') (hm : 0 < m) (hn : 0 < n) {X : Fin n → ℝ}
    (hX : Inside X) : bias f (1 / m) 0 ≤ lossAt f m X := by
  rw [lossAt_eq hf hm hn hX]
  exact le_add_of_nonneg_right (by positivity)

/-- With many bins the loss is large. -/
theorem many_bins (hf : UnitH1 f f') {F : ℝ} (hF : ∀ x, f x ≤ F) (hm : 0 < m) (hn : 0 < n)
    {X : Fin n → ℝ} (hX : Inside X) : m / n - 2 * F ≤ lossAt f m X := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hF0 : 0 ≤ F := (hf.nonneg 0).trans (hF 0)
  have h1 : (n:ℝ) = ∑ j ∈ Finset.range m, (count (1 / m) 0 X (j:ℤ) : ℝ) :=
    hasSum_bins (hasSum_count_one (1 / m) 0 X) fun j hj => by rw [count_outside hm hX hj]; simp
  rw [lossAt_eq hf hm hn hX]
  have h2 : (n:ℝ) - 2 * n * (F / m) * n ≤ ∑ j ∈ Finset.range m, xi f m X j ^ 2 := by
    calc _ = ∑ j ∈ Finset.range m, ((count (1 / m) 0 X (j:ℤ) : ℝ) -
          2 * n * (F / m) * count (1 / m) 0 X (j:ℤ)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← h1]
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
        have a1 : (count (1 / m) 0 X (j:ℤ) : ℝ) ≤ (count (1 / m) 0 X (j:ℤ) : ℝ) ^ 2 := by
          exact_mod_cast Nat.le_self_pow two_ne_zero _
        have a2 : 2 * n * pr f m j * count (1 / m) 0 X (j:ℤ) ≤
            2 * n * (F / m) * count (1 / m) 0 X (j:ℤ) := by
          gcongr; exact hf.pr_le hm hF j
        rw [xi]
        nlinarith [sq_nonneg (n * pr f m j)]
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (m:ℝ) / n ^ 2)
  have h4 : (m:ℝ) / n ^ 2 * (n - 2 * n * (F / m) * n) = m / n - 2 * F := by field_simp
  linarith [bias_nonneg f (1 / m) 0]

theorem norm_pos_of (hf : UnitH1 f f') : 0 < √(∫ x in (0:ℝ)..1, f x ^ 2) := by
  obtain ⟨n, hn⟩ := (unitScale_pos hf).exists
  refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h => ?_
  rw [unitScale, ← h] at hn
  simp at hn

/-- The complement of the event in `LossTail`. -/
def Tame (f : ℝ → ℝ) (c B C : ℝ) (X : Fin n → ℝ) : Prop := ¬ ∃ m : ℕ,
  c * (n:ℝ) ^ (1 / 3 : ℝ) ≤ m ∧ (m:ℝ) ≤ B * n ∧ C * √(m * log n) / n < -quadPart 0 lossWeights f m X

theorem log_le_bestCount (hA : 0 < slopeEnergy f') : ∀ᶠ n : ℕ in atTop,
    log n ≤ 4 * log (bestCount f' n) := by
  filter_upwards [(tendsto_bestCount hA).eventually_ge_atTop (max 1 (6 / slopeEnergy f')),
    eventually_ge_atTop 1] with n h1 h2
  have hn : (0:ℝ) < n := by exact_mod_cast h2
  have h3 := bestCount_cube hA n
  set M := bestCount f' n
  have hM : 0 < M := zero_lt_one.trans_le ((le_max_left _ _).trans h1)
  have h4 := (le_max_right _ _).trans h1
  rw [div_le_iff₀ hA] at h4
  rw [show 4 * log M = log (M ^ 4) by rw [log_pow]; norm_num]
  refine log_le_log hn ?_
  have : M ^ 4 = slopeEnergy f' * n / 6 * M := by rw [← h3]; ring
  rw [this]
  nlinarith

/-- **All numbers of bins**, off the exceptional event. -/
theorem loss_curvature (hT : LossTail f) (hf : UnitDensity f f') : ∃ c B C D δ : ℝ, 0 < δ ∧
    0 < c ∧ 0 < C ∧ 0 < D ∧
    (∀ᶠ n : ℕ in atTop, sampleLaw f n {X | ¬ Tame f c B C X} ≤ ENNReal.ofReal (C / n)) ∧
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, Inside X → Tame f c B C X → ∀ m : ℕ, 0 < m →
      (¬ CloseTo f' n m → floorRisk f' n ≤ lossAt f m X) ∧
      floorRisk f' n - D * unitScale f f' n + δ * gap f' n m ≤ lossAt f m X := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  obtain ⟨F, hF1, hF⟩ := hf.bounded
  obtain ⟨C, hC, hR⟩ := hf.risk_expansion
  obtain ⟨c₀, hc₀, hb⟩ := unit_bias_lower hf.toUnitH1
  set A := slopeEnergy f' with hAdef
  set d := √(3 * c₀ / A)
  have hd : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hd2 : d ^ 2 = 3 * c₀ / A := Real.sq_sqrt (by positivity)
  obtain ⟨B₀, hB₀, hE⟩ := error_le hA hd
  set q := √(∫ x in (0:ℝ)..1, f x ^ 2)
  have hq : 0 < q := norm_pos_of hf.toUnitH1
  obtain ⟨C₁, hC₁, hP⟩ := hT (d * (A / 6) ^ (1 / 3 : ℝ)) (by positivity) (4 * F + 4 + A) (by positivity)
  let K := d/2 + A/(12*c₀)
  have hK : 0 < K := by unfold K; positivity
  let δ := min (1/2) (1/(4*K))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ1 : δ ≤ 1/2 := min_le_left _ _
  have hδ2 : δ*K ≤ 1/4 := by
    rw [← le_div_iff₀ hK]
    exact (show δ ≤ 1/(4*K) from min_le_right _ _).trans_eq (by ring)
  refine ⟨d * (A / 6) ^ (1 / 3 : ℝ), 4 * F + 4 + A, C₁, 1 + 3 * C₁ / q, δ, hδ, by positivity, hC₁, by positivity,
    by simpa only [Tame, not_not] using hP, ?_⟩
  filter_upwards [hE, small_scale hf.toUnitH1 (C * B₀) one_pos, log_le_bestCount hA, unitScale_pos hf.toUnitH1,
    (tendsto_bestCount hA).eventually_ge_atTop (max (1 + A) ((40 * C * B₀) ^ 2)),
    (eventually_log_le 1 (by norm_num : (0:ℝ) < 1 / 3)
      (show 0 < d * (A / 6) ^ (1 / 3 : ℝ) / (1600 * C₁ ^ 2) by positivity)),
    eventually_ge_atTop 1] with n e1 e2 e3 hγ e4 e5 e6 X hX ht m hm
  have hn : (0:ℝ) < n := by exact_mod_cast e6
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast e6
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hMe := bestCount_eq hA n
  have hcube := bestCount_cube hA n
  rw [← hAdef] at hMe hcube
  have hM1 : 1 + A ≤ bestCount f' n := (le_max_left _ _).trans e4
  have hM2 := (le_max_right _ _).trans e4
  have hfl : floorRisk f' n = 3 / 2 * bestCount f' n / n := rfl
  have hγe : unitScale f f' n = q * √(bestCount f' n * log (bestCount f' n)) / n := rfl
  set M := bestCount f' n
  set γ := unitScale f f' n
  have hM : 0 < M := by linarith
  have hDγ : 0 ≤ (1 + 3 * C₁ / q) * γ := by positivity
  have hfl0 : 0 ≤ floorRisk f' n := by rw [hfl]; positivity
  have hg := gap_nonneg hA e6 hm'
  have hhalf := mul_le_mul_of_nonneg_right hδ1 hg
  suffices H : floorRisk f' n + δ * gap f' n m ≤ lossAt f m X ∨
      CloseTo f' n m ∧ floorRisk f' n - (1 + 3 * C₁ / q) * γ +
        δ * gap f' n m ≤ lossAt f m X by
    rcases H with H | H
    · exact ⟨fun _ => by linarith [mul_nonneg hδ.le hg], by linarith⟩
    · exact ⟨fun h => absurd H.1 h, H.2⟩
  rcases lt_or_ge (m:ℝ) (d * M) with h1 | h1
  · left
    refine le_trans ?_ ((hb m hm).trans (bias_le_loss hf.toUnitH1 hm e6 hX))
    have hu : 2 * M / n ≤ c₀ / (m:ℝ)^2 := by
      calc
        2 * M / n = c₀ / (d * M) ^ 2 := by
          have hn2 : (n:ℝ) = 6 * M ^ 3 / A := by rw [hcube]; field_simp
          rw [mul_pow, hd2, hn2]; field_simp; norm_num
        _ ≤ _ := by gcongr
    have hv : gap f' n m ≤ K * (c₀ / (m:ℝ)^2) := by
      rw [gap, smoothRisk, ← hAdef]
      apply (sub_le_self _ hfl0).trans
      unfold K
      rw [add_mul]
      apply add_le_add
      · refine (div_le_div_of_nonneg_right h1.le hn.le).trans ?_
        convert mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ d/2) using 1
        ring
      · exact le_of_eq (by field_simp)
    have hw := mul_le_mul_of_nonneg_left hv hδ.le
    rw [← mul_assoc] at hw
    rw [hfl]
    linarith only [hw, hu, mul_le_mul_of_nonneg_right hδ2
      (by positivity : 0 ≤ c₀ / (m:ℝ)^2), show 3/2*M/(n:ℝ) = 3/4*(2*M/n) by ring]
  rcases lt_or_ge ((4 * F + 4 + A) * n) (m:ℝ) with h2 | h2
  · left
    refine le_trans ?_ (many_bins hf.toUnitH1 hF hm e6 hX)
    have a1 : 4 * F + 4 + A ≤ m / n := by rw [le_div_iff₀ hn]; exact h2.le
    have a2 : floorRisk f' n ≤ 1 := by
      have hn2 : (n:ℝ) = 6 * M ^ 3 / A := by rw [hcube]; field_simp
      rw [hfl, div_le_one hn, hn2, le_div_iff₀ hA]
      nlinarith [mul_pos hM hM, mul_pos (mul_pos hM hM) hM]
    have a3 : A / (12 * (m:ℝ)^2) ≤ A := by
      have : (1:ℝ) ≤ m := by exact_mod_cast hm
      exact div_le_self hA.le (by nlinarith)
    rw [gap, smoothRisk, ← hAdef] at hhalf
    rw [gap, smoothRisk, ← hAdef]
    linarith
  have h3 : -quadPart 0 lossWeights f m X ≤ C₁ * √(m * log n) / n := by
    by_contra h
    exact ht ⟨m, by rw [mul_assoc, ← hMe]; exact h1, h2, not_le.mp h⟩
  have h4 := (abs_le.mp (hR n m e6 hm)).1
  have h5 : C * (1 / ((m:ℝ) ^ 2 * √m) + 1 / n) ≤ C * B₀ * (√M / n) := by
    rw [mul_assoc]; gcongr; exact e1 m h1
  have h6 := lossAt_split hf.toUnitH1 hm e6 hX
  have h7 : smoothRisk f' n m = floorRisk f' n + gap f' n m := by rw [gap]; ring
  by_cases hnear : CloseTo f' n m
  · right
    refine ⟨hnear, ?_⟩
    have a1 : √(m * log n) ≤ 3 * √(M * log M) := by
      have k1 : (m:ℝ) ≤ 3 / 2 * M := by have := (abs_le.mp hnear).2; linarith
      have k2 := log_nonneg hn1
      rw [show (3:ℝ) = √9 by rw [show (9:ℝ) = 3 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm,
        ← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      calc _ ≤ 3 / 2 * M * (4 * log M) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg hM.le (log_nonneg (by linarith : 1 ≤ M))]
    have a2 : C₁ * √(m * log n) / n ≤ 3 * C₁ / q * γ := by
      calc _ ≤ C₁ * (3 * √(M * log M)) / n := by gcongr
        _ = _ := by rw [hγe]; field_simp
    have a3 := gap_nonneg hA e6 hm'
    have a4 : (1 + 3 * C₁ / q) * γ = γ + 3 * C₁ / q * γ := by ring
    linarith
  · left
    have a1 := gap_far hA e6 hm' (not_le.mp hnear)
    have a2 : C * B₀ * (√M / n) ≤ smoothRisk f' n m / 40 := by
      have k0 : 40 * C * B₀ ≤ √M := Real.le_sqrt_of_sq_le hM2
      have k1 := Real.mul_self_sqrt hM.le
      have k2 := gap_nonneg hA e6 hm'
      calc _ = 40 * C * B₀ * √M / n / 40 := by ring
        _ ≤ √M * √M / n / 40 := by gcongr
        _ = M / n / 40 := by rw [k1]
        _ ≤ floorRisk f' n / 40 := by rw [hfl]; gcongr; linarith
        _ ≤ _ := by rw [h7]; gcongr; linarith
    have a3 : C₁ * √(m * log n) / n ≤ smoothRisk f' n m / 40 := by
      have k1 : log n ≤ m / (1600 * C₁ ^ 2) := by
        rw [rpow_one] at e5
        refine e5.trans ?_
        rw [div_mul_eq_mul_div, mul_assoc, ← hMe]; gcongr
      have k2 : √(m * log n) ≤ m / (40 * C₁) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        calc _ ≤ m * (m / (1600 * C₁ ^ 2)) := by gcongr
          _ = _ := by field_simp; norm_num
      calc _ ≤ C₁ * (m / (40 * C₁)) / n := by gcongr
        _ = m / n / 40 := by field_simp
        _ ≤ _ := by
          rw [smoothRisk]; gcongr
          exact le_add_of_nonneg_right (by have := hA.le; positivity)
    linarith

/-- **All numbers of bins**, off the exceptional event. -/
theorem loss_everywhere (hT : LossTail f) (hf : UnitDensity f f') : ∃ c B C D : ℝ,
    0 < c ∧ 0 < C ∧ 0 < D ∧
    (∀ᶠ n : ℕ in atTop, sampleLaw f n {X | ¬ Tame f c B C X} ≤ ENNReal.ofReal (C / n)) ∧
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, Inside X → Tame f c B C X → ∀ m : ℕ, 0 < m →
      (¬ CloseTo f' n m → floorRisk f' n ≤ lossAt f m X) ∧
      floorRisk f' n - D * unitScale f f' n ≤ lossAt f m X := by
  obtain ⟨c, B, C, D, δ, hδ, hc, hC, hD, hP, hL⟩ := loss_curvature hT hf
  refine ⟨c, B, C, D, hc, hC, hD, hP, ?_⟩
  filter_upwards [hL, eventually_ge_atTop 1] with n h hn X hx ht m hm
  have hg := gap_nonneg hf.nonuniform hn (Nat.cast_pos.mpr hm : (0:ℝ) < m)
  exact ⟨(h X hx ht m hm).1, (le_add_of_nonneg_right (mul_nonneg hδ.le hg)).trans
    (h X hx ht m hm).2⟩

end OracleCount.RegularSecond
