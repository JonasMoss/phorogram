module

public import RegularSecond.LineFormula.Node

/-! # From a grid to a node -/

open MeasureTheory Set Real Filter
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
namespace LineFormula
open Upper LineGap

/-- The margins. -/
theorem zeta_facts {n : ℕ} (hn64 : (64:ℝ) ≤ n) {ζ : ℝ} (hζ : ζ = 1 / (n:ℝ) ^ 4) :
    ζ * n ≤ 1 / (n:ℝ) ^ 2 ∧ ζ ≤ 1 / (4 * n) ∧ ζ ≤ 1 / n := by
  have hn' : (0:ℝ) < n := by linarith
  have hζn : ζ * n ≤ 1 / n ^ 2 := by
    rw [hζ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * (n:ℝ) * (n:ℝ) ^ 2 = (n:ℝ) ^ 3 := by ring
      _ ≤ (n:ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = _ := by ring
  have hζ2 : ζ ≤ 1 / (4 * n) := by
    rw [hζ]; refine one_div_le_one_div_of_le (by positivity) ?_
    calc 4 * (n:ℝ) ≤ n * n := by gcongr; linarith
      _ = n ^ 2 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hζ3 : ζ ≤ 1 / n := hζ2.trans (one_div_le_one_div_of_le hn' (by linarith))
  exact ⟨hζn, hζ2, hζ3⟩

theorem norm_size {n : ℕ} {b h : ℝ} (hn' : (0:ℝ) < n) (hb0 : 0 < b) (hb4 : 4 * b ≤ n) (g1 : 0 < h)
    (g4 : 1 / h ≤ 2 * b) (g5 : b ≤ 2 * (1 / h)) : 1 / n ≤ h / 2 ∧ h ≤ 2 / b := by
  constructor
  · rw [div_le_iff₀ g1] at g4
    rw [div_le_iff₀ hn']
    nlinarith
  · rw [le_div_iff₀ hb0]
    have := mul_le_mul_of_nonneg_left g5 g1.le
    rwa [show h * (2 * (1 / h)) = 2 by field_simp] at this

theorem width_near {n : ℕ} {b h a h' a' ζ : ℝ} (hn' : (0:ℝ) < n) (hb0 : 0 < b) (hsbb : √b ≤ b)
    (hbn : b * b ≤ n) (g1 : 0 < h) (g4 : 1 / h ≤ 2 * b) (hζ2 : ζ ≤ 1 / (4 * n))
    (m0 : |a - a'| ≤ ζ) (m1 : |a + h - (a' + h')| ≤ ζ) : h' ≤ (1 + (√b)⁻¹) * h := by
  rw [abs_le] at m0 m1
  have e1 : h' - h ≤ 2 * ζ := by linarith [m0.1, m0.2, m1.1, m1.2]
  have e2 : 1 / (2 * n) ≤ (√b)⁻¹ * h := by
    rw [div_le_iff₀ g1] at g4
    rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * √b ≤ (2 * b * h) * b := by gcongr
      _ = 2 * (b * b) * h := by ring
      _ ≤ 2 * n * h := by gcongr
      _ = _ := by ring
  have e3 : 2 * ζ ≤ 1 / (2 * n) := by
    calc 2 * ζ ≤ 2 * (1 / (4 * n)) := by gcongr
      _ = _ := by field_simp; norm_num
  linarith

end LineFormula

namespace LineH1
open LineFormula Upper LineGap
variable {f f' : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
include hΩ hf

theorem err_small (W : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    W * (√(lineCount f' n) / n) ≤ ε * lineScale f f' n := by
  have hQ := sq_pos hf
  filter_upwards [scale_facts hΩ hf (max 1 ((W / ε) ^ 2 / ∫ x, f x ^ 2))] with n ⟨hn, hb1, _, hl, _⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hl1 := (le_max_left _ _).trans hl
  have hl2 := (le_max_right _ _).trans hl
  rw [div_le_iff₀ hQ] at hl2
  have k : W ≤ ε * (√(∫ x, f x ^ 2) * √(log (lineCount f' n))) := by
    rw [← sqrt_mul (by positivity), ← div_le_iff₀' hε]
    exact le_sqrt_of_sq_le (by linarith)
  rw [lineScale, ← mul_div_assoc, ← mul_div_assoc, sqrt_mul (by linarith)]
  refine div_le_div_of_nonneg_right ?_ hn'.le
  calc _ ≤ ε * (√(∫ x, f x ^ 2) * √(log (lineCount f' n))) * √(lineCount f' n) := by gcongr
    _ = _ := by ring

/-- **From a grid to a node.** -/
theorem det_node (R : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ l : ℝ, lineCount f' n ≤ l →
    l ≤ lineCount f' n * √(lineCount f' n) → ∀ G G' : ℝ × ℝ, Norm (lineCount f' n) G →
    Norm (lineCount f' n) G' → Match n (2 * lineCount f' n * (R + 2)) G G' →
    ∀ P : Finset ℝ, Cut f n l P G' → ∀ X : Fin n → ℝ, Apart (1 / (n:ℝ) ^ 4) X →
      ∑ i ∈ mid R, ∫ x in piece i, dens f G.1 G.2 X x ≤
        max (-(nearFam f n l R G').stat (dlaw f) n ((nearFam f n l R G').inc (ecd (dlaw f) P X))) 0 +
          ε * lineScale f f' n := by
  have hw := weak hΩ hf
  have hp : IsProbabilityMeasure (dlaw f) := hw.isProbability
  have hF := le_bound hΩ hf
  set F := 1 + √(∫ t, f' t ^ 2)
  have hF0 : 0 < F := by positivity
  obtain ⟨C₀, hC₀, hcube⟩ := cube_le hΩ hf
  filter_upwards [scale_facts hΩ hf (max 8 C₀), err_small hΩ hf (22 + 8 * F + 16 * R * C₀) hε,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * F)]
    with n ⟨hn, hb1, hbC, _, _⟩ herr hFn l hl1 hl2 ⟨h, a⟩ ⟨h', a'⟩ ⟨g1, g2, g3, g4, g5⟩
      ⟨k1, k2, k3, k4, k5⟩ hM P hP X hX
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hcu := hcube n
  have hb8 := (le_max_left _ _).trans hbC
  have hbC := (le_max_right _ _).trans hbC
  simp only at g1 g2 g3 g4 g5 k1 k2 k3 k4 k5
  set b := lineCount f' n
  have hb0 : 0 < b := by linarith
  have hl0 : 0 < l := by linarith
  have hbn : b * b ≤ n := by
    have : C₀ * (b * b) ≤ C₀ * n := by
      rw [← hcu]
      calc C₀ * (b * b) ≤ b * (b * b) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hC₀
  have hn64 : (64:ℝ) ≤ n := by nlinarith
  have hsb : 1 ≤ √b := one_le_sqrt.mpr hb1.le
  have hsbb : √b ≤ b := sqrt_le_iff.mpr ⟨hb0.le, by nlinarith⟩
  set ζ := 1 / (n:ℝ) ^ 4 with hζ
  have hζ0 : 0 < ζ := by positivity
  obtain ⟨hζn, hζ2, hζ3⟩ := zeta_facts hn64 hζ
  have hb4 : 4 * b ≤ n := by nlinarith
  obtain ⟨s1, s2⟩ := norm_size hn' hb0 hb4 g1 g4 g5
  obtain ⟨s3, s4⟩ := norm_size hn' hb0 hb4 k1 k4 k5
  have m0 := hM 0 (by simp; positivity)
  have m1 := hM 1 (by simp; nlinarith [R.cast_nonneg (α := ℝ)])
  simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_one, one_mul] at m0 m1
  have hθ : 0 < (√b)⁻¹ := by positivity
  have hhh := width_near hn' hb0 hsbb hbn g1 g4 hζ2 m0 m1
  have mem {j : ℤ} (hj : j ∈ nearJ f n l R (h', a')) : j ∈ heavyF f n l h' a' ∧
      -(R:ℝ) + 1 / n ≤ a' + j * h' ∧ a' + (j + 1) * h' ≤ R - 1 / n := Finset.mem_filter.mp hj
  have n0 : 0 < 1 / (n:ℝ) := by positivity
  have close {j : ℤ} (hj : |(j:ℝ)| ≤ 2 * b * (R + 2) ∧ |((j + 1 : ℤ):ℝ)| ≤ 2 * b * (R + 2)) :
      |a + j * h - (a' + j * h')| ≤ ζ ∧ |a + (j + 1) * h - (a' + (j + 1) * h')| ≤ ζ := by
    refine ⟨hM j hj.1, ?_⟩
    have := hM (j + 1) hj.2
    push_cast at this; exact this
  have closeJ {j : ℤ} (hj : j ∈ nearJ f n l R (h', a')) :
      |a + j * h - (a' + j * h')| ≤ ζ ∧ |a + (j + 1) * h - (a' + (j + 1) * h')| ≤ ζ := by
    obtain ⟨_, u1, u2⟩ := mem hj
    exact close (idx_le hb8 k1 k2 k3 k4 (by nlinarith) (by nlinarith))
  have hpz : n * (2 * (F * ζ)) ≤ 1 := by
    calc n * (2 * (F * ζ)) = 2 * F * (ζ * n) := by ring
      _ ≤ n * (1 / n ^ 2) := by gcongr
      _ = 1 / n := by field_simp
      _ ≤ 1 := by rw [div_le_one hn']; linarith
  have key := split_near hw hF hF0 hn' hl0 hb8 g1 g2 g3 g4 k1 s1 hζ3 hζ0 close mem closeJ hpz X
  have hst := stab_near hw hF hF0 hn' hl0 hb0 hsb g1 k1 s4 hhh hP mem closeJ hpz X hX
  have alg := node_alg (R := R) (m := 2 * F / b) (F := F) hn hb1.le hl1 hl2 hcu g1 g4 hF0.le rfl hC₀
  linarith

end LineH1
end OracleCount.RegularSecond
