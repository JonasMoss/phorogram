module

public import RegularSecond.Upper.Main

/-! # The bounds of `Upper/Rates.lean` with small constants

A piece is cheap if its peak and its mass obey the bounds that a slope in L² and the log-moment give.
With an extra parameter τ the bound for a shell of small pieces has a small constant. -/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineFormula
open Upper

variable {f : ℝ → ℝ} {n : ℕ} {I : Finset ℤ} {i : ℤ} {u κ s L τ : ℝ} {z : ℤ → ℝ}

/-- The bounds for piece i, in terms of a summable sequence z. -/
structure Cheap (f : ℝ → ℝ) (z : ℤ → ℝ) (i : ℤ) : Prop where
  lead : root i * pm f i ≤ z i
  alt : (√(peak f i * pm f i) ≤ 2 * z i ∧ 1 ≤ 2 * lg i * z i ∧ peak f i ≤ 3 * root i * z i) ∨
    lg i * (peak f i * pm f i) ≤ 2 * z i

theorem bill_large_weak (hf : WeakDensity f) (hz : 0 ≤ z i) (hu : 1 ≤ u) (hn : (n:ℝ) = u ^ 6)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hL : 1 ≤ L) (hi : lg i ≤ u ^ 4)
    (h : √(peak f i * pm f i) ≤ 2 * z i ∧ 1 ≤ 2 * lg i * z i ∧ peak f i ≤ 3 * root i * z i) :
    bill f n {i} L (κ / u ^ 2) (peak f i) ≤ √L / (κ * u ^ 5) * (9 * z i + 2 * pm f i) := by
  have hu0 : 0 < u := by linarith
  have hP := pm_nonneg_weak hf i
  have hr := rate_le (f := f) hu hn hκ hκ1 {i} L
  simp only [Finset.sum_singleton] at hr
  obtain ⟨h1, h2, h4⟩ := h
  have h2 : 1 ≤ 2 * u ^ 4 * z i := h2.trans (by gcongr)
  have h3 : root i ≤ u := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hu0.le ?_
    rw [root_pow]; exact hi
  have h4 : peak f i ≤ 3 * u * z i := h4.trans (by gcongr)
  have h5 : √(pm f i) ≤ u ^ 2 * (2 * z i + pm f i) := by
    have a1 := sqrt_le_amgm hP (show 0 < u ^ 2 by positivity)
    have a2 : 1 / u ^ 2 ≤ u ^ 2 * (2 * z i) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hsL : 1 ≤ √L := by rw [show (1:ℝ) = √1 by simp]; exact sqrt_le_sqrt hL
  set z := z i
  set P := pm f i
  have h6 : √(peak f i * P) / u ^ 5 + √P / u ^ 7 + 1 / u ^ 10 ≤ (6 * z + P) / u ^ 5 := by
    have b1 : √P / u ^ 7 ≤ (2 * z + P) / u ^ 5 := by
      calc _ ≤ u ^ 2 * (2 * z + P) / u ^ 7 := by gcongr
        _ = _ := by field_simp
    have b2 : 1 / u ^ 10 ≤ 2 * z / u ^ 5 := by
      calc _ ≤ 2 * u ^ 4 * z / u ^ 10 := by gcongr
        _ = 2 * z / u ^ 6 := by field_simp
        _ ≤ _ := by gcongr; norm_num
    calc _ ≤ 2 * z / u ^ 5 + (2 * z + P) / u ^ 5 + 2 * z / u ^ 5 := by gcongr
      _ = _ := by ring
  have h7 : peak f i / n ≤ √L / (κ * u ^ 5) * (3 * z) := by
    calc _ ≤ 3 * u * z / u ^ 6 := by rw [hn]; gcongr
      _ = 1 / (1 * u ^ 5) * (3 * z) := by field_simp
      _ ≤ _ := by gcongr
  have h8 : P / (n ^ 2 * (κ / u ^ 2)) ≤ √L / (κ * u ^ 5) * P := by
    calc _ = 1 / (κ * u ^ 10) * P := by rw [hn]; field_simp
      _ ≤ _ := by gcongr; norm_num
  unfold bill
  simp only [Finset.sum_singleton]
  calc _ ≤ 1 / κ * (√L * ((6 * z + P) / u ^ 5)) + √L / (κ * u ^ 5) * (3 * z) +
        √L / (κ * u ^ 5) * P := by
        gcongr
        exact hr.trans (by gcongr)
    _ = _ := by field_simp; ring

/-- A shell of small pieces. Here e is the extra term of the first shell. -/
theorem bill_small_weak (hf : WeakDensity f) (hu : 1 ≤ u) (hn : (n:ℝ) = u ^ 6) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) (hL : 1 ≤ L) (hs : s ≤ 3 * u ^ 4) (hs0 : 0 ≤ s) {F z e : ℝ}
    (hF : 0 ≤ F) (hz : 0 ≤ z) (he : 0 ≤ e) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hτL : (6 + F) * L ≤ τ * u)
    (h : s * ∑ i ∈ I, peak f i * pm f i ≤ 4 * z + L * e) :
    bill f n I s (κ / u ^ 2) F ≤ √L / (κ * u ^ 5) *
      (5 * τ / L + (4 * z + 3 * ∑ i ∈ I, pm f i) / τ + √e) := by
  have hu0 : 0 < u := by linarith
  have hL0 : 0 < L := by linarith
  have hr := rate_le (f := f) hu hn hκ hκ1 I s
  have hP : 0 ≤ ∑ i ∈ I, pm f i := Finset.sum_nonneg fun i _ => pm_nonneg_weak hf i
  set A := ∑ i ∈ I, peak f i * pm f i
  set P := ∑ i ∈ I, pm f i
  set l := √L
  have hl2 : l ^ 2 = L := sq_sqrt hL0.le
  have hl1 : 1 ≤ l := by rw [show (1:ℝ) = √1 by simp]; exact sqrt_le_sqrt hL
  have hl0 : 0 < l := by linarith
  have hsu : √s ≤ 2 * u ^ 2 := sqrt_le_iff.mpr ⟨by positivity, by nlinarith [pow_pos hu0 4]⟩
  have am {y : ℝ} (hy : 0 ≤ y) : √y ≤ l * (τ / L + y / τ) := by
    refine (sqrt_le_amgm hy (show 0 < l / τ by positivity)).trans (le_of_eq ?_)
    rw [← hl2]; field_simp
  have h1 : √s * √A ≤ l * (τ / L + 4 * z / τ + √e) := by
    rw [← sqrt_mul hs0]
    calc _ ≤ √(4 * z + L * e) := sqrt_le_sqrt h
      _ ≤ √(4 * z) + √(L * e) := sqrt_add_le (by positivity) (by positivity)
      _ ≤ l * (τ / L + 4 * z / τ) + l * √e := by
          gcongr
          · exact am (by positivity)
          · rw [sqrt_mul hL0.le]
      _ = _ := by ring
  have h2 : √s * √P ≤ 2 * u ^ 2 * (l * (τ / L + P / τ)) := by gcongr; exact am hP
  have h6L : 6 * L ≤ τ * u := by nlinarith
  have hFL : F * L ≤ τ * u := by nlinarith
  have hτL0 : 1 / u ≤ τ / L := by
    rw [div_le_div_iff₀ hu0 hL0]; linarith
  have h3 : √s ≤ l * (τ / L) * u ^ 5 := by
    calc √s ≤ 2 * u ^ 2 := hsu
      _ ≤ u ^ 4 := by
          have : 6 ≤ u := by nlinarith
          have h2u : 2 ≤ u ^ 2 := by nlinarith
          calc 2 * u ^ 2 ≤ u ^ 2 * u ^ 2 := by gcongr
            _ = _ := by ring
      _ = 1 * (1 / u) * u ^ 5 := by field_simp
      _ ≤ _ := by gcongr
  have h4 : F / n ≤ l / (κ * u ^ 5) * (τ / L) := by
    calc F / n = 1 / (1 * u ^ 5) * (F / u) := by rw [hn]; field_simp
      _ ≤ l / (κ * u ^ 5) * (τ / L) := by
          gcongr ?_ * ?_
          · gcongr
          · rw [div_le_div_iff₀ hu0 hL0]; exact hFL
  have h5 : P / (n ^ 2 * (κ / u ^ 2)) ≤ l / (κ * u ^ 5) * (P / τ) := by
    calc _ = 1 / (κ * u ^ 10) * P := by rw [hn]; field_simp
      _ ≤ l / (κ * u ^ 5) * (P / τ) := by
          gcongr
          · norm_num
          · exact le_div_self hP hτ hτ1
  have h6 : √s * (√A / u ^ 5 + √P / u ^ 7 + 1 / u ^ 10) ≤
      l * (4 * τ / L + (4 * z + 2 * P) / τ + √e) / u ^ 5 := by
    calc _ = √s * √A / u ^ 5 + √s * √P / u ^ 7 + √s / u ^ 10 := by ring
      _ ≤ l * (τ / L + 4 * z / τ + √e) / u ^ 5 + 2 * u ^ 2 * (l * (τ / L + P / τ)) / u ^ 7 +
          l * (τ / L) * u ^ 5 / u ^ 10 := by gcongr
      _ = _ := by field_simp; ring
  unfold bill
  calc _ ≤ 1 / κ * (l * (4 * τ / L + (4 * z + 2 * P) / τ + √e) / u ^ 5) +
        l / (κ * u ^ 5) * (τ / L) + l / (κ * u ^ 5) * (P / τ) := by
        gcongr
        exact hr.trans (by gcongr)
    _ = _ := by field_simp; ring

end OracleCount.RegularSecond.LineFormula
