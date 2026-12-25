module

public import TameBins.CriticalCutScales
import Mathlib.Tactic

/-!
# Two cuts in one bin, and the gain at a pole

`near_cut` and `near_cut_two`: near fits do not get much better by one or two more knots in a bin.
`cross_gain`: a bin that contains the pole and reaches far beyond the place `p` on the arm gets better,
by a fixed amount, if the count errors are small.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails.Cross
open OracleCount Cut

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {D : Set ℝ} {B : Bins} {l v w r τ : ℝ}

theorem fit_split (h : FitD D X B) (hD : D.OrdConnected) (hb : (l, r) ∈ B) (hl : l < v)
    (hr : v < r) : FitD D X (splitBin B l v r) := by
  obtain ⟨h1, h2⟩ := h.2 _ hb
  have h3 : v ∈ D := hD.out h1 h2 ⟨hl.le, hr.le⟩
  refine ⟨h.1.split hb hl hr, fun e he => ?_⟩
  unfold splitBin at he
  simp only [Finset.mem_insert] at he
  rcases he with rfl | rfl | he
  · exact ⟨h1, h3⟩
  · exact ⟨h3, h2⟩
  · exact h.2 e (Finset.mem_erase.1 he).2

theorem near_cut (h : NearD D f X τ B) (hD : D.OrdConnected) (hb : (l, r) ∈ B) (hl : l < v)
    (hr : v < r) : -τ ≤ binValue f X l v + binValue f X v r - binValue f X l r := by
  have h1 := h.2 _ (fit_split h.1 hD hb hl hr)
  rw [TameBins.split_sum h.1.1 hb hl hr] at h1
  linarith

theorem near_cut_two (h : NearD D f X τ B) (hD : D.OrdConnected) (hb : (l, r) ∈ B) (hl : l < v)
    (hvw : v < w) (hr : w < r) :
    -τ ≤ binValue f X l v + binValue f X v w + binValue f X w r - binValue f X l r := by
  have h0 := fit_split h.1 hD hb hl (hvw.trans hr)
  have hb' : (v, r) ∈ splitBin B l v r := by simp [splitBin]
  have h1 := h.2 _ (fit_split h0 hD hb' hvw hr)
  rw [TameBins.split_sum h0.1 hb' hvw hr, TameBins.split_sum h.1.1 hb hl (hvw.trans hr)] at h1
  linarith

/-- The two places in the order in which they lie between `a` and `b`. -/
theorem near_val (hf : Density f) (h : NearD D f X τ B) (hD : D.OrdConnected) {a b p : ℝ}
    (hb : (l, r) ∈ B) (hab : a = l ∧ b = r ∨ a = r ∧ b = l) (hp : Mid a p b) :
    val f X a b - val f X p a - val f X p b ≤ n ^ 2 * τ ∧ ∀ p', Mid a p' p →
      val f X a b - val f X p' a - val f X p p' - val f X p b ≤ n ^ 2 * τ := by
  have hlr : l < r := h.1.1.proper _ hb
  have hn : (0:ℝ) ≤ n ^ 2 := by positivity
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨h1, h2⟩ : a < p ∧ p < b := hp.resolve_right fun h => by linarith [h.1, h.2]
    refine ⟨?_, fun p' hp' => ?_⟩
    · have := mul_le_mul_of_nonneg_left (near_cut h hD hb h1 h2) hn
      rw [mul_sub, mul_add, val_eq hf X h1, val_eq hf X h2, val_eq hf X hlr] at this
      rw [val_comm f X p a]; linarith
    · obtain ⟨h3, h4⟩ : a < p' ∧ p' < p := hp'.resolve_right fun h => by linarith [h.1, h.2]
      have := mul_le_mul_of_nonneg_left (near_cut_two h hD hb h3 h4 h2) hn
      rw [mul_sub, mul_add, mul_add, val_eq hf X h3, val_eq hf X h4, val_eq hf X h2,
        val_eq hf X hlr] at this
      rw [val_comm f X p' a, val_comm f X p p']; linarith
  · obtain ⟨h1, h2⟩ : b < p ∧ p < a := hp.resolve_left fun h => by linarith [h.1, h.2]
    rw [val_comm f X a b]
    refine ⟨?_, fun p' hp' => ?_⟩
    · have := mul_le_mul_of_nonneg_left (near_cut h hD hb h1 h2) hn
      rw [mul_sub, mul_add, val_eq hf X h1, val_eq hf X h2, val_eq hf X hlr] at this
      rw [val_comm f X p b]; linarith
    · obtain ⟨h3, h4⟩ : p < p' ∧ p' < a := hp'.resolve_left fun h => by linarith [h.1, h.2]
      have := mul_le_mul_of_nonneg_left (near_cut_two h hD hb h1 h3 h4) hn
      rw [mul_sub, mul_add, mul_add, val_eq hf X h1, val_eq hf X h3, val_eq hf X h4,
        val_eq hf X hlr] at this
      rw [val_comm f X p b]; linarith

/-- The variance of three means is at least the part from the second and the third. -/
theorem three_means {p₁ p₂ p₃ h₁ h₂ h₃ : ℝ} (g1 : 0 < h₁) (g2 : 0 < h₂) (g3 : 0 < h₃) :
    h₂ * h₃ / (h₂ + h₃) * (p₂ / h₂ - p₃ / h₃) ^ 2 ≤
      p₁ ^ 2 / h₁ + p₂ ^ 2 / h₂ + p₃ ^ 2 / h₃ - (p₁ + p₂ + p₃) ^ 2 / (h₁ + h₂ + h₃) := by
  rw [← sub_nonneg]
  have : p₁ ^ 2 / h₁ + p₂ ^ 2 / h₂ + p₃ ^ 2 / h₃ - (p₁ + p₂ + p₃) ^ 2 / (h₁ + h₂ + h₃) -
      h₂ * h₃ / (h₂ + h₃) * (p₂ / h₂ - p₃ / h₃) ^ 2 =
      h₁ * (h₂ + h₃) / (h₁ + h₂ + h₃) * (p₁ / h₁ - (p₂ + p₃) / (h₂ + h₃)) ^ 2 := by
    field_simp; ring
  rw [this]; positivity

/-- One cut: `a` is not further from the pole than `2 y` on the other side. -/
theorem gain_one {a b p y Q : ℝ} (hm : Mid a p b) (hy : 0 < y) (hQ : 0 < Q)
    (ha : y ≤ |a - p| ∧ |a - p| ≤ 3 * y) (hb : y ≤ |b - p|) (hQa : Q ≤ pop f n p a)
    (hlow : pop f n p b ≤ Q / (6 * y) * |b - p|)
    (g1 : dev f X p a ^ 2 ≤ 1 / 100 * pop f n p a ^ 2)
    (g2 : dev f X p b ^ 2 ≤ Q ^ 2 / (400 * y) * |b - p|) :
    Q ^ 2 / (100 * y) ≤ val f X a b - val f X p a - val f X p b := by
  have key := split_le hm f X
  obtain ⟨h1, h2⟩ := hm.pos
  generalize |a - p| = s at *
  generalize |b - p| = t at *
  generalize dev f X p a = d at *
  generalize dev f X p b = e at *
  generalize pop f n p a = P at *
  generalize pop f n p b = R at *
  set m := s * t / (s + t)
  have hm0 : y / 2 ≤ m := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul ha.1 hb hy.le h1.le, mul_le_mul_of_nonneg_left ha.1 h2.le,
      mul_le_mul_of_nonneg_left hb h1.le]
  set z := Q / y
  have hz : 0 < z := by positivity
  have hP : z / 3 ≤ P / s := by
    rw [div_div, div_le_div_iff₀ (by positivity) h1]
    nlinarith
  have hR : R / t ≤ z / 6 := by
    rw [div_le_iff₀ h2]; refine hlow.trans (le_of_eq ?_); simp only [z]; field_simp
  have e1 : (d / s) ^ 2 ≤ 1 / 100 * (P / s) ^ 2 := by
    rw [div_pow, div_pow, mul_div_assoc']; gcongr
  have e2 : (e / t) ^ 2 ≤ z ^ 2 / 400 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    calc e ^ 2 ≤ Q ^ 2 / (400 * y ^ 2) * t * y := g2.trans (le_of_eq (by field_simp))
      _ ≤ Q ^ 2 / (400 * y ^ 2) * t * t := by gcongr
      _ = _ := by simp only [z]; field_simp
  have e3 : z ^ 2 / 50 ≤
      (P / s - R / t) ^ 2 - (2 * (d / s) ^ 2 + 2 * (e / t) ^ 2) := by
    have h3 : P / s / 2 ≤ P / s - R / t := by linarith
    have h4 := pow_le_pow_left₀ (by linarith) h3 2
    have h5 := pow_le_pow_left₀ (by linarith) hP 2
    nlinarith
  have e4 : y / 2 * (z ^ 2 / 50) ≤
      m * ((P / s - R / t) ^ 2 - (2 * (d / s) ^ 2 + 2 * (e / t) ^ 2)) :=
    mul_le_mul hm0 e3 (by positivity) (by linarith)
  have e5 : y / 2 * (z ^ 2 / 50) = Q ^ 2 / (100 * y) := by simp only [z]; field_simp; ring
  nlinarith

/-- Two cuts: `a` is far from the pole, on the other side. -/
theorem gain_two {a b p p' y Q m : ℝ} (hm : Mid a p b) (hm' : Mid a p' p) (hy : 0 < y) (hQ : 0 < Q)
    (h0 : 0 ≤ m) (hpp : |p - p'| = 2 * y) (hb : y ≤ |b - p|) (hQm : pop f n p' p = Q + m)
    (hlow : pop f n p b ≤ Q / (6 * y) * |b - p|)
    (g1 : dev f X p p' ^ 2 ≤ 1 / 100 * pop f n p p' ^ 2)
    (g2 : dev f X p b ^ 2 ≤ Q ^ 2 / (400 * y) * |b - p|)
    (g3 : dev f X p' a ^ 2 ≤ (Q + m) ^ 2 / (200 * y) * |a - p'|) :
    Q ^ 2 / (100 * y) ≤ val f X a b - val f X p' a - val f X p p' - val f X p b := by
  obtain ⟨-, h2⟩ := hm.pos
  obtain ⟨h1, -⟩ := hm'.pos
  have hP : pop f n a b = pop f n p' a + pop f n p p' + pop f n p b := by
    rw [hm.pop, pop_comm f n p a, hm'.pop, pop_comm f n p p']
  have hL : |a - b| = |a - p'| + 2 * y + |b - p| := by rw [hm.len, hm'.len, hpp]
  rw [val, val, val, val, hP, hL, abs_sub_comm p' a, abs_sub_comm p b, hpp]
  rw [pop_comm] at hQm
  rw [hQm] at g1 ⊢
  have key := three_means (p₁ := pop f n p' a) (p₂ := Q + m) (p₃ := pop f n p b) h1
    (by positivity : 0 < 2 * y) h2
  generalize |a - p'| = s at *
  generalize |b - p| = t at *
  generalize dev f X p b = d at *
  generalize dev f X p' a = e at *
  generalize dev f X p p' = c at *
  generalize pop f n p' a = P at *
  generalize pop f n p b = R at *
  set z := (Q + m) / y
  have hz : 0 < z := by positivity
  have hw : 2 * y / 3 ≤ 2 * y * t / (2 * y + t) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have hR : R / t ≤ z / 6 := by
    rw [div_le_iff₀ h2]
    calc R ≤ Q / (6 * y) * t := hlow
      _ ≤ (Q + m) / (6 * y) * t := by gcongr; linarith
      _ = _ := by simp only [z]; field_simp
  have hM : (Q + m) / (2 * y) = z / 2 := by simp only [z]; field_simp
  rw [hM] at key
  have e0 : (z / 3) ^ 2 ≤ (z / 2 - R / t) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have e1 : 2 * y / 3 * (z / 3) ^ 2 ≤ 2 * y * t / (2 * y + t) * (z / 2 - R / t) ^ 2 :=
    mul_le_mul hw e0 (by positivity) (by positivity)
  have e2 : e ^ 2 / s ≤ y * z ^ 2 / 200 := by
    rw [div_le_iff₀ h1]; refine g3.trans (le_of_eq ?_); simp only [z]; field_simp
  have e3 : c ^ 2 / (2 * y) ≤ y * z ^ 2 / 200 := by
    rw [div_le_iff₀ (by positivity)]; refine g1.trans (le_of_eq ?_); simp only [z]; field_simp
    norm_num
  have e4 : d ^ 2 / t ≤ y * z ^ 2 / 400 := by
    rw [div_le_iff₀ h2]
    calc d ^ 2 ≤ Q ^ 2 / (400 * y) * t := g2
      _ ≤ (Q + m) ^ 2 / (400 * y) * t := by gcongr; linarith
      _ = _ := by simp only [z]; field_simp
  have e5 : Q ^ 2 / (100 * y) ≤ y * z ^ 2 / 100 := by
    calc Q ^ 2 / (100 * y) ≤ (Q + m) ^ 2 / (100 * y) := by gcongr; linarith
      _ = _ := by simp only [z]; field_simp
  have e6 : 0 ≤ dev f X a b ^ 2 / (s + 2 * y + t) := by positivity
  have e7 : 0 ≤ y * z ^ 2 := by positivity
  simp only [sub_div]
  nlinarith

end TameBins.Profile.Tails.Cross
