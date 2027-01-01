module

public import RegularSecond.Select.Ranking

/-! # Where the winner of a general score lies

The score, without a term free of m, is α M°(m) + Z(m) + R(m), where M° is the leading mean loss
`smoothRisk`, Z is the noise and R the remainder. The slope α may grow slower than every power of n,
and R may be a small multiple of α times the excess of M° over its minimum. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Share

variable {f f' : ℝ → ℝ} {n m : ℕ}

/-- $\gamma_n\le m_0^{1/2+\eta}/n$ for large n. -/
theorem scale_le_rpow (hf : UnitH1 f f') {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, unitScale f f' n ≤ bestCount f' n ^ (1 / 2 + η) / n := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  set q := √(∫ x in (0:ℝ)..1, f x ^ 2)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have h := ((isLittleO_log_rpow_atTop (show 0 < 2 * η by positivity)).comp_tendsto
    (tendsto_bestCount hA)).def (show 0 < 1 / (q + 1) ^ 2 by positivity)
  filter_upwards [h, (tendsto_bestCount hA).eventually_ge_atTop 1] with n h1 h2
  set M := bestCount f' n
  have hM : 0 < M := by linarith
  change ‖log M‖ ≤ 1 / (q + 1) ^ 2 * ‖M ^ (2 * η)‖ at h1
  rw [Real.norm_of_nonneg (log_nonneg h2), Real.norm_of_nonneg (by positivity)] at h1
  have e : √(M * log M) ≤ 1 / (q + 1) * M ^ (1 / 2 + η) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    refine (mul_le_mul_of_nonneg_left h1 hM.le).trans_eq ?_
    have : (M ^ (1 / 2 + η)) ^ 2 = M * M ^ (2 * η) := by
      rw [← rpow_natCast, ← rpow_mul hM.le, ← rpow_one_add' hM.le (by positivity)]
      congr 1; push_cast; ring
    rw [mul_pow, this, div_pow, one_pow]; ring
  change q * √(M * log M) / n ≤ _
  gcongr
  calc _ ≤ q * (1 / (q + 1) * M ^ (1 / 2 + η)) := by gcongr
    _ = q / (q + 1) * M ^ (1 / 2 + η) := by ring
    _ ≤ 1 * M ^ (1 / 2 + η) := by gcongr; rw [div_le_one (by positivity)]; linarith
    _ = _ := one_mul _

/-- In the inner window the excess stays negligible after multiplication by a slope
$\alpha_n=n^{o(1)}$. -/
theorem inner_price (hf : UnitH1 f f') {α : ℕ → ℝ}
    (hα : ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, α n ≤ (n:ℝ) ^ ε) {η δ : ℝ} (hη : 0 < η)
    (hη' : η < 1 / 4) (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∀ m ∈ window f' (-η) n,
      m ∈ window f' η n ∧ α n * gap f' n m ≤ δ * unitScale f f' n := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  set c := (6 / slopeEnergy f') ^ (η / 3)
  have hc : 0 < c := by positivity
  filter_upwards [window_near hA (by linarith : -η < 1 / 4), inner_window hA hη hη',
    small_scale hf (4 * c) hδ, hα (η / 3) (by positivity), eventually_ge_atTop 1,
    (tendsto_bestCount hA).eventually_ge_atTop 1] with n h1 h2 h3 h4 h5 h6 m hm
  refine ⟨(h2 m hm).1, le_trans ?_ h3⟩
  have hn : (0:ℝ) < n := by exact_mod_cast h5
  have hcube := bestCount_cube hA n
  have hnear := h1 m hm
  have g1 := (gap_near hA h5 hnear).2
  have g0 := gap_nonneg hA h5 (Nat.cast_pos.mpr (hnear.pos hA h5) : (0:ℝ) < m)
  have hw := mem_window.mp hm
  set M := bestCount f' n
  have hM : 0 < M := by linarith
  have en : (n:ℝ) ^ (η / 3) = c * M ^ η := by
    have : (n:ℝ) = 6 / slopeEnergy f' * M ^ 3 := by rw [hcube]; field_simp
    rw [this, mul_rpow (by positivity) (by positivity), ← rpow_natCast, ← rpow_mul hM.le]
    congr 2; push_cast; ring
  have hsq : ((m:ℝ) - M) ^ 2 ≤ M * √M * M ^ (-η) := by
    calc _ = |(m:ℝ) - M| ^ 2 := (sq_abs _).symm
      _ ≤ (M ^ (3 / 4 + -η)) ^ 2 := by gcongr
      _ = M ^ (3 / 2 + -η + -η) := by
        rw [← rpow_natCast, ← rpow_mul hM.le]; congr 1; push_cast; ring
      _ ≤ M ^ (3 / 2 + -η) := rpow_le_rpow_of_exponent_le h6 (by linarith)
      _ = _ := by
        rw [rpow_add hM, Real.sqrt_eq_rpow, ← rpow_one_add' hM.le (by norm_num)]; norm_num
  have hinv : M ^ η * M ^ (-η) = 1 := by rw [← rpow_add hM]; simp
  rw [en] at h4
  calc α n * gap f' n m ≤ c * M ^ η * gap f' n m := by gcongr
    _ ≤ c * M ^ η * (4 * (M * √M * M ^ (-η)) / (M * n)) := by
        gcongr; exact g1.trans (by gcongr)
    _ = 4 * c * (√M / n) * (M ^ η * M ^ (-η)) := by field_simp
    _ = _ := by rw [hinv, mul_one]

/-- **Localization.** Every minimizer over the menu is in the window of width $m_0^{3/4+\eta}$. -/
theorem place (hf : UnitH1 f f') {α₀ η : ℝ} (hα₀ : 0 < α₀) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (α : ℝ) (Z R : ℕ → ℝ), α₀ ≤ α →
      (∀ m ∈ menu n, |Z m| ≤ α₀ / 120 * smoothRisk f' n m) →
      (∀ m ∈ menu n, |R m| ≤ 1 / 120 * (α * smoothRisk f' n m)) →
      (∀ m, CloseTo f' n m → |Z m| ≤ bestCount f' n ^ (1 / 2 + η) / n) →
      (∀ m, CloseTo f' n m → |R m| ≤ 1 / 2 * (α * gap f' n m + unitScale f f' n)) →
      ∀ m ∈ menu n, (∀ k ∈ menu n, α * smoothRisk f' n m + Z m + R m ≤
        α * smoothRisk f' n k + Z k + R k) → m ∈ window f' η n := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  filter_upwards [near_menu hA, ceil_facts hA, menu_pos,
    (tendsto_bestCount hA).eventually_ge_atTop 10, eventually_ge_atTop 1,
    (tendsto_bestCount_rpow hA hη).eventually_ge_atTop (24 + 12 / α₀),
    scale_le_rpow hf hη] with n h1 h2 h3 h4 h5 h6 h7 α Z R hα hZ hR hZ' hR' m hm hmin
  obtain ⟨c1, c2⟩ := h2
  have hα0 : 0 < α := hα₀.trans_le hα
  have hn : (0:ℝ) < n := by exact_mod_cast h5
  have hm0 : (0:ℝ) < m := by exact_mod_cast h3 m hm
  set M := bestCount f' n
  set k := ⌈M⌉₊
  have hk := h1 k c1
  have hle := hmin k hk
  have hM : 0 < M := by linarith
  have eg (x : ℝ) : smoothRisk f' n x = floorRisk f' n + gap f' n x := by rw [gap]; ring
  have hfl : floorRisk f' n = 3 / 2 * M / n := rfl
  rw [mem_window]
  by_cases hnear : CloseTo f' n m
  · set B := M ^ (1 / 2 + η) / n with hB
    have hB0 : 0 ≤ B := by positivity
    have a1 := (abs_le.mp (hZ' m hnear)).1
    have a2 := (abs_le.mp (hZ' k c1)).2
    have b1 := (abs_le.mp (hR' m hnear)).1
    have b2 := (abs_le.mp (hR' k c1)).2
    have a3 := (gap_near hA h5 hnear).1
    rw [eg, eg] at hle
    have a4 : α * gap f' n m ≤ α * (3 * gap f' n k + 6 / α₀ * B) := by
      have : 6 * B ≤ α * (6 / α₀ * B) := by
        have := mul_le_mul_of_nonneg_right hα (show 0 ≤ 6 / α₀ * B by positivity)
        refine le_trans (le_of_eq ?_) this; field_simp
      linarith
    have a5 := le_of_mul_le_mul_left a4 hα0
    have a6 : ((m:ℝ) - M) ^ 2 / (2 * M * n) ≤ 3 * (4 / (M * n)) + 6 / α₀ * B := by linarith
    have a7 : ((m:ℝ) - M) ^ 2 ≤ 24 + 12 / α₀ * (M * M ^ (1 / 2 + η)) := by
      have k0 := mul_le_mul_of_nonneg_left a6 (by positivity : 0 ≤ 2 * M * n)
      have k1 : 2 * M * n * ((m - M) ^ 2 / (2 * M * n)) = (m - M) ^ 2 := by field_simp
      have k2 : 2 * M * n * (3 * (4 / (M * n)) + 6 / α₀ * B) =
        24 + 12 / α₀ * (M * M ^ (1 / 2 + η)) := by rw [hB]; field_simp; ring
      rwa [k1, k2] at k0
    have a8 : M * M ^ (1 / 2 + η) = M ^ (3 / 2 + η) := by
      rw [← rpow_one_add' hM.le (by linarith)]; congr 1; ring
    have a9 : 1 ≤ M ^ (3 / 2 + η) := one_le_rpow (by linarith) (by linarith)
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ (24 + 12 / α₀) * M ^ (3 / 2 + η) := by rw [a8] at a7; linarith
      _ ≤ M ^ η * M ^ (3 / 2 + η) := by gcongr
      _ = _ := by rw [← rpow_natCast, ← rpow_mul hM.le, ← rpow_add hM]; congr 1; push_cast; ring
  · exfalso
    have hS (j : ℕ) (hj : j ∈ menu n) : |Z j| ≤ 1 / 120 * (α * smoothRisk f' n j) := by
      have hj0 : (0:ℝ) < j := by exact_mod_cast h3 j hj
      have : 0 ≤ smoothRisk f' n j := by unfold smoothRisk; positivity
      have := mul_le_mul_of_nonneg_right hα this
      linarith [hZ j hj]
    have a1 := (abs_le.mp (hS m hm)).1
    have a2 := (abs_le.mp (hS k hk)).2
    have b1 := (abs_le.mp (hR m hm)).1
    have b2 := (abs_le.mp (hR k hk)).2
    have a3 := gap_far hA h5 hm0 (not_le.mp hnear)
    have a5 : 4 / (M * n) ≤ floorRisk f' n / 30 := by
      rw [hfl, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 80 ≤ M * M := by nlinarith
      nlinarith
    have a6 : 0 < floorRisk f' n := by rw [hfl]; positivity
    rw [eg k] at a2 b2 hle
    rw [eg m] at a1 b1 a3 hle
    have c3 : gap f' n k ≤ floorRisk f' n / 30 := c2.trans a5
    have c4 : α * gap f' n m ≤ α * (gap f' n k + (floorRisk f' n + gap f' n k) / 60 +
        (floorRisk f' n + gap f' n m) / 60) := by linarith
    have c5 := le_of_mul_le_mul_left c4 hα0
    linarith

end OracleCount.RegularSecond.Share
