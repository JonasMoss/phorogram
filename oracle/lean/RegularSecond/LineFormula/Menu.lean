module

public import RegularSecond.LineFormula.UpMean
public import RegularSecond.LineSpline.NoiseMain

/-! # The upper half for the integer menu

It needs no condition on the tails: the family is a list of O(m₀) grids near m₀. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
namespace LineH1
open LineFormula Formula Upper
variable {f f' : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
include hΩ hf

/-- **All deviations are of order γ_n**, outside an event of probability O(1/n). -/
theorem menu_crude_at (a : ℕ → ℝ) : ∃ C > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    sampleLaw f n {X | ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ 2 * lineCount f' n ∧ lineCount f' n ≤ 2 * m ∧
      C * lineScale f f' n < risk f n (1 / m) (a m) - loss f (1 / m) (a m) X} ≤ ENNReal.ofReal (K / n) := by
  have hw := weak hΩ hf
  have hF := le_bound hΩ hf
  set F := 1 + √(∫ t, f' t ^ 2)
  have hF0 : 0 < F := by positivity
  have hQ := sq_pos hf
  set Q := ∫ x, f x ^ 2 with hQd
  obtain ⟨K, hK, hL⟩ := LineSpline.light_tail_at hw
  obtain ⟨C₀, hC₀, hcube⟩ := cube_le hΩ hf
  -- t = n √(D log b / b)
  set D := 128 * (12 * F + 8) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨(2 * √D + 2 + Q) / √Q, by positivity, 2 * K, by positivity, ?_⟩
  filter_upwards [scale_facts hΩ hf (max 1 C₀), log_le hΩ hf] with n ⟨hn, hb1, hbC, hl, hγ⟩ hlog
  have hprob := hw.isProbability_sample n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hcu := hcube n
  have hb1' := (le_max_left _ _).trans hbC
  have hbC := (le_max_right _ _).trans hbC
  have hl := (le_max_left _ _).trans hl
  set b := lineCount f' n
  have hb0 : 0 < b := by linarith
  have hbn : b * b ≤ n := by
    have : C₀ * (b * b) ≤ C₀ * n := by
      rw [← hcu]
      calc C₀ * (b * b) ≤ b * (b * b) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hC₀
  have hlb0 : 0 < log b := by linarith
  set t := n * √(D * log b / b) with ht
  have ht0 : 0 ≤ t := by positivity
  let B (m : ℕ) : Set (Fin n → ℝ) := {X | LineFormula.rest f (1 / m) (a m)
    (heavyF f n (n * F * (1 / m) + 1) (1 / m) (a m)) X < -((t + 1 + n * (1 / m) * Q) / (n ^ 2 * (1 / m)))}
  let M := (Finset.range (⌊2 * b⌋₊ + 1)).filter fun m : ℕ => 0 < m ∧ b ≤ 2 * m
  have hM {m : ℕ} : m ∈ M ↔ 0 < m ∧ (m:ℝ) ≤ 2 * b ∧ b ≤ 2 * m := by
    simp only [M, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff
      (show 0 ≤ 2 * b by positivity)]
    tauto
  have hMc : (M.card : ℝ) ≤ 2 * b := by
    have h1 : M ⊆ Finset.Icc 1 ⌊2 * b⌋₊ := fun m hm => by
      obtain ⟨a1, a2, _⟩ := hM.mp hm
      exact Finset.mem_Icc.mpr ⟨a1, Nat.le_floor a2⟩
    have h2 := Finset.card_le_card h1
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h2
    exact (Nat.cast_le.mpr h2).trans (Nat.floor_le (by positivity))
  have one (m : ℕ) (hm : m ∈ M) : (sampleLaw f n).real (B m) ≤ K / n ^ 3 := by
    obtain ⟨a1, a2, a3⟩ := hM.mp hm
    have a1' : (0:ℝ) < m := by exact_mod_cast a1
    refine (hL n (1 / (m:ℝ)) (a m) (n * F * (1 / m) + 1) t hn (by positivity) (by positivity) ht0).trans ?_
    have e1 : 4 * log n ≤ t ^ 2 / (2 * (6 * (n * F * (1 / m) + 1) * n + 2 * n)) := by
      have k1 : 2 * (6 * (n * F * (1 / m) + 1) * n + 2 * n) ≤ (n:ℝ) ^ 2 * ((24 * F + 16) / b) := by
        have k2 : 1 / (m:ℝ) ≤ 2 / b := by
          rw [div_le_div_iff₀ a1' hb0]; linarith
        have k3 : (n:ℝ) ≤ n ^ 2 * (1 / b) := by
          rw [mul_one_div, le_div_iff₀ hb0, pow_two]
          have : b ≤ n := by nlinarith
          gcongr
        calc _ ≤ 2 * (6 * (n * F * (2 / b)) * n + 8 * (n ^ 2 * (1 / b))) := by
              have : 6 * (n * F * (1 / (m:ℝ))) * n ≤ 6 * (n * F * (2 / b)) * n := by gcongr
              linarith
          _ = _ := by ring
      have k4 : t ^ 2 = n ^ 2 * (D * log b / b) := by
        rw [ht, mul_pow, sq_sqrt (by positivity)]
      calc 4 * log n ≤ 16 * log b := by linarith
        _ ≤ n ^ 2 * (D * log b / b) / (n ^ 2 * ((24 * F + 16) / b)) := by
            rw [le_div_iff₀ (by positivity)]
            have : 16 * log b * (n ^ 2 * ((24 * F + 16) / b)) =
              n ^ 2 * (16 * (24 * F + 16) * log b / b) := by ring
            rw [this]
            gcongr
            rw [hD]; linarith
        _ ≤ _ := by rw [k4]; gcongr
    have e2 : √(n:ℝ) ≤ n := by
      refine sqrt_le_iff.mpr ⟨hn'.le, ?_⟩
      have : (1:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    calc K * √n * exp (-(t ^ 2 / (2 * (6 * (n * F * (1 / m) + 1) * n + 2 * n))))
        ≤ K * n * exp (-(4 * log n)) := by gcongr
      _ = K / n ^ 3 := by
          rw [exp_neg, show (4:ℝ) * log n = ((4:ℕ):ℝ) * log n by norm_num, exp_natCast_mul, exp_log hn']
          field_simp
  refine (measure_mono (t := ⋃ m ∈ M, B m) ?_).trans ?_
  · rintro X ⟨m, a1, a2, a3, hX⟩
    have hm := hM.mpr ⟨a1, a2, a3⟩
    have a1' : (0:ℝ) < m := by exact_mod_cast a1
    refine mem_biUnion hm ?_
    -- no bin is heavy
    have hh : (0:ℝ) < 1 / m := by positivity
    have he : heavyF f n (n * F * (1 / m) + 1) (1 / m) (a m) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
      rw [mem_heavyF hw (by positivity) hh, dlaw_real_weak hw (measurableSet_cell _ _ j)] at hj
      have h1 : ∫ x in cell (1 / (m:ℝ)) (a m) j, f x ≤ F * (1 / m) := by
        have := setIntegral_mono_on (μ := volume) (s := cell (1 / (m:ℝ)) (a m) j)
          hw.integrable.integrableOn (integrableOn_const (C := F) (by
            unfold cell; exact measure_Ioc_lt_top.ne)) (measurableSet_cell _ _ j) fun x _ => hF x
        refine this.trans (le_of_eq ?_)
        rw [setIntegral_const, smul_eq_mul, cell, Real.volume_real_Ioc_of_le (by nlinarith)]; ring
      have := mul_le_mul_of_nonneg_left h1 hn'.le
      linarith
    simp only [B, mem_ofPred_eq, he, LineFormula.rest, sq2, Finset.sum_empty, mul_zero, sub_zero]
    rw [lt_neg]
    refine lt_of_le_of_lt ?_ (hX.trans_eq (by ring))
    have e1 : (t + 1 + n * (1 / m) * Q) / ((n:ℝ) ^ 2 * (1 / m)) = m * t / n ^ 2 + m / n ^ 2 + Q / n := by
      field_simp
    have hsb : 1 ≤ √b * √(log b) := by
      have h1 : 1 ≤ √b := one_le_sqrt.mpr hb1.le
      have h2 : 1 ≤ √(log b) := one_le_sqrt.mpr hl
      nlinarith
    have e2 : m * t / n ^ 2 ≤ 2 * √D * (√b * √(log b)) / n := by
      calc _ ≤ 2 * b * t / n ^ 2 := by gcongr
        _ = 2 * √D * (√b * √(log b)) / n := by
            rw [ht, sqrt_div (by positivity), sqrt_mul hD0.le]
            have : √b * √b = b := mul_self_sqrt hb0.le
            have h0 : 0 < √b := by positivity
            field_simp
            nlinarith
    have e3 : (m:ℝ) / n ^ 2 ≤ 2 * (√b * √(log b)) / n := by
      calc (m:ℝ) / (n:ℝ) ^ 2 ≤ 2 * (n:ℝ) / (n:ℝ) ^ 2 := by gcongr; nlinarith
        _ = 2 * 1 / (n:ℝ) := by field_simp
        _ ≤ _ := by gcongr
    have e4 : Q / n ≤ Q * (√b * √(log b)) / n := by
      gcongr; exact le_mul_of_one_le_right hQ.le hsb
    rw [e1, lineScale, ← hQd]
    have e5 : (2 * √D + 2 + Q) / √Q * (√Q * √(b * log b) / n) =
        2 * √D * (√b * √(log b)) / n + 2 * (√b * √(log b)) / n + Q * (√b * √(log b)) / n := by
      have : 0 < √Q := by positivity
      rw [sqrt_mul hb0.le]; field_simp
    change _ ≤ (2 * √D + 2 + Q) / √Q * (√Q * √(b * log b) / n)
    rw [e5]
    linarith
  · rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ((measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ one).trans ?_))
    rw [nsmul_eq_mul]
    have : b ≤ n := by nlinarith
    calc M.card * (K / n ^ 3) ≤ 2 * n * (K / n ^ 3) := by gcongr; linarith
      _ = 2 * K / n / n := by field_simp
      _ ≤ 2 * K / n := div_le_self (by positivity) (by exact_mod_cast hn)

theorem menu_crude : ∃ C > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    sampleLaw f n {X | ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ 2 * lineCount f' n ∧ lineCount f' n ≤ 2 * m ∧
      C * lineScale f f' n < risk f n (1 / m) 0 - loss f (1 / m) 0 X} ≤ ENNReal.ofReal (K / n) :=
  menu_crude_at hΩ hf (fun _ => 0)

/-- A deterministic origin for every count. -/
def originGrids (a : ℕ → ℝ) : Set (ℝ × ℝ) := {G | ∃ m : ℕ, 0 < m ∧ G = (1 / (m:ℝ), a m)}

/-- **Upper bounds near m₀ for the integer menu.** -/
theorem near_menu_at (a : ℕ → ℝ) : NearUpper (originGrids a) f f' := by
  classical
  obtain ⟨C, hC, K, hK, h1⟩ := menu_crude_at hΩ hf a
  refine ⟨C, hC, fun ε hε => ?_⟩
  obtain ⟨T, hT, h2⟩ := LineSpline.noise_upper_at a Ω hΩ f f' hf ε hε
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  refine ⟨K, hK, min (1 / 2) (1 / T), by positivity, ?_⟩
  filter_upwards [h1, h2, scale_facts hΩ hf 1] with n h1 h2 ⟨hn, hb1, _, _, hγ⟩
  set b := lineCount f' n
  have hb0 : 0 < b := by linarith
  have w1 : min (1 / 2) (1 / (T:ℝ)) * b ≤ 1 / 2 * b := by gcongr; exact min_le_left _ _
  have w2 : min (1 / 2) (1 / (T:ℝ)) * b ≤ 1 / T * b := by gcongr; exact min_le_right _ _
  refine ⟨0, integrable_zero _ _ _, fun _ => le_rfl, by simp; positivity, ?_, ?_⟩
  · refine (measure_mono ?_).trans h1
    rintro X ⟨G, ⟨m, hm, rfl⟩, h3, h4⟩
    simp only [one_div_one_div] at h3
    have h5 := abs_le.mp (h3.trans w1)
    refine ⟨m, hm, by linarith [h5.2], by linarith [h5.1], ?_⟩
    simpa using h4
  · intro S _ 𝒜 h𝒜 hA
    let S' := S.filter fun m : ℕ => T * |(m:ℝ) - b| ≤ b
    refine (measure_mono ?_).trans (h2 S' fun m hm => (Finset.mem_filter.mp hm).2)
    rintro X ⟨G, hG, hX⟩
    obtain ⟨h3, k, hk, h4, h5⟩ := hA G hG
    obtain ⟨m, hm, rfl⟩ := h𝒜 hG
    simp only [one_div_one_div] at h3 h4 h5
    have hkm : k = m := by
      have a1 : k ≤ m := by exact_mod_cast h4
      have a2 : m < k + 1 := by exact_mod_cast h5
      omega
    subst hkm
    have hmem : k ∈ S' := by
      refine Finset.mem_filter.mpr ⟨hk, ?_⟩
      have := h3.trans w2
      rwa [one_div, inv_mul_eq_div, le_div_iff₀ hT', mul_comm] at this
    refine ⟨k, hmem, ?_⟩
    have h6 : lev b S'.card ≤ lev b S.card := lev_mono (log_pos hb1)
      (by exact_mod_cast Finset.card_pos.mpr ⟨k, hmem⟩)
      (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
    have h7 : (lev b S'.card + ε) * lineScale f f' n ≤ (lev b S.card + ε) * lineScale f f' n := by
      gcongr
    simp only [Pi.zero_apply, add_zero] at hX
    exact h7.trans_lt hX

theorem near_menu : NearUpper integerGrids f f' := near_menu_at hΩ hf (fun _ => 0)

end LineH1
end OracleCount.RegularSecond
