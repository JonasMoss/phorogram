module

public import TieBins.TieList
import Mathlib.Tactic

/-!
# Two different knots with the same loss

`F` rises fast up to the place 1/16 and slowly after it. A cut at `b` that leaves the share `r` on
its left has the loss `two F r b`. For the shares `1 - q` and `1` the two losses are equal where
`F b = 1 - q/2`. So in a family of functions `F` their least values cross, and there the two best
knots are different. Everything is explicit, with the error `e = q/1600`.
-/

open MeasureTheory Set
open scoped Topology
noncomputable section
@[expose] public section
namespace TieBins

variable {f F : ℝ → ℝ} {q v y b : ℝ}

/-- The loss of the two bins `[0,b)` and `[b,1)` with the shares `r` and `1 - r`. -/
def two (F : ℝ → ℝ) (r b : ℝ) : ℝ := cost F r 0 b + cost F (1 - r) b 1

/-- `F` rises fast on [0,1/16] and then slowly, up to errors `q/1600`. -/
structure Drop (f F : ℝ → ℝ) (q v : ℝ) : Prop extends Dist f F where
  small : 0 < q ∧ q ≤ 1 / 2
  pos : 0 ≤ v
  low : 1 - q / 2 - q / 40 ≤ F (1 / 16)
  high : F (1 / 16) ≤ 1 - q / 2 + q / 40
  first : ∀ y ∈ Icc (0 : ℝ) 1, F y ≤ 16 * (F (1 / 16) + q / 1600) * y
  second : ∀ y ∈ Icc (0 : ℝ) 1, F y ≤ 1 - v * (1 - y)
  slope : 1 - F (1 / 16) - q / 1600 ≤ v * (15 / 16)

/-- The places close to 1/16. -/
abbrev near (q : ℝ) : Set ℝ := Icc ((1 - q / 80) / 16) ((1 + q / 80) / 16)

theorem near_sub (hq : 0 < q ∧ q ≤ 1 / 2) (hy : y ∈ near q) : 1 / 32 < y ∧ y < 1 / 8 := by
  constructor <;> linarith [hy.1, hy.2]

theorem two_eq (h0 : F 0 = 0) (h1 : F 1 = 1) (hb : 0 < b) (hb1 : b < 1) (r : ℝ) :
    two F r b = (r ^ 2 - b - 2 * F b * (r - b)) / (b * (1 - b)) := by
  have := (sub_pos.2 hb1).ne'
  simp only [two, cost, h0, h1]
  field_simp
  ring

/-- **The comparison of two shares.** -/
theorem two_sub (h0 : F 0 = 0) (h1 : F 1 = 1) (hb : 0 < b) (hb1 : b < 1) (r s : ℝ) :
    (two F r b - two F s b) * (b * (1 - b)) = (r - s) * (r + s - 2 * F b) := by
  have := (sub_pos.2 hb1).ne'
  rw [two_eq h0 h1 hb hb1, two_eq h0 h1 hb hb1]
  field_simp
  ring

theorem two_one : two F 1 b = cost F 1 0 b := by simp [two, cost]

namespace Drop
variable (h : Drop f F q v)
include h

theorem slope_le : v * (15 / 16) ≤ 1 - F (1 / 16) := by
  have := h.second (1 / 16) (by norm_num)
  linarith

theorem lower (hy : y ∈ near q) : F (1 / 16) - q / 80 ≤ F y := by
  have h0 := near_sub h.small hy
  have h1 := h.high
  have h2 := h.small
  rcases le_total y (1 / 16) with h3 | h3
  · have := h.chord 0 y (1 / 16) le_rfl (by linarith) h3 (by norm_num)
    rw [h.zero] at this
    nlinarith [hy.1, h.low]
  · have := h.chord (1 / 16) y 1 (by norm_num) h3 (by linarith) le_rfl
    rw [h.one] at this
    nlinarith [hy.1, h.low]

theorem upper (hy : y ∈ near q) : F y ≤ F (1 / 16) + q / 800 := by
  have h0 := near_sub h.small hy
  have h1 := h.second y ⟨by linarith, by linarith⟩
  have h2 := h.slope_le
  have h3 := h.low
  have h4 := h.small
  have h5 : v ≤ 1 / 3 := by linarith
  have h6 : v * (y - 1 / 16) ≤ 1 / 3 * (q / 1280) :=
    (mul_le_mul_of_nonneg_left (by linarith [hy.2]) h.pos).trans
      (mul_le_mul_of_nonneg_right h5 (by linarith))
  linarith [h.slope]

/-- The first best knot is not far to the left. -/
theorem left (hy : 0 < y) (hy1 : y ≤ (1 - q / 80) / 16) :
    two F (1 - q) (1 / 16) < two F (1 - q) y := by
  obtain ⟨q0, q1⟩ := h.small
  have h1 := h.first y ⟨hy.le, by linarith⟩
  have h2 := h.low
  have h3 := h.high
  set φ := F (1 / 16)
  rw [two_eq h.zero h.one hy (by linarith), two_eq h.zero h.one (by norm_num) (by norm_num),
    div_lt_div_iff₀ (by norm_num) (mul_pos hy (by linarith))]
  obtain ⟨t, rfl⟩ : ∃ t, y = t / 16 := ⟨16 * y, by ring⟩
  have t0 : 0 < t := by linarith
  have t1 : q / 80 ≤ 1 - t := by linarith
  have a1 : F (t / 16) ≤ (φ + q / 1600) * t := by linarith
  have a2 : F (t / 16) * (1 - q - t / 16) ≤ (φ + q / 1600) * t * (1 - q - t / 16) :=
    mul_le_mul_of_nonneg_right a1 (by linarith)
  have a3 : (1 : ℝ) / 8 ≤ (1 - q) ^ 2 * (1 - (1 + t) / 16) + t / 256 - φ * t * q / 8 := by
    have b1 : φ * t ≤ 1 := by nlinarith
    have b2 : φ * t * q ≤ q := by nlinarith
    have b3 : (1 - q) ^ 2 * (7 / 8) ≤ (1 - q) ^ 2 * (1 - (1 + t) / 16) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    nlinarith
  have a4 : q / 80 * (1 / 8) ≤
      (1 - t) * ((1 - q) ^ 2 * (1 - (1 + t) / 16) + t / 256 - φ * t * q / 8) :=
    mul_le_mul t1 a3 (by norm_num) (by linarith)
  have a5 : q / 800 * t * (1 - q - t / 16) * (15 / 16) ≤ q / 800 * (15 / 16) := by
    have : t * (1 - q - t / 16) ≤ 1 := by nlinarith
    nlinarith
  nlinarith

/-- The second best knot is not far to the right. -/
theorem right (hy : (1 + q / 80) / 16 ≤ y) (hy1 : y ≤ 1) : two F 1 (1 / 16) < two F 1 y := by
  obtain ⟨q0, q1⟩ := h.small
  have h1 := h.second y ⟨by linarith, hy1⟩
  have h2 := h.low
  have h3 := h.slope
  have h4 := h.slope_le
  have h5 := h.pos
  have y0 : 0 < y := by linarith
  rw [two_one, two_one, cost, cost, h.zero, div_lt_div_iff₀ (by norm_num) (by linarith)]
  set φ := F (1 / 16)
  have a1 : v ≤ 1 / 3 := by linarith
  have a2 : (1 : ℝ) / 5 ≤ 2 * φ - 1 - v / 8 := by linarith
  have a3 : q / 1280 * (1 / 5) ≤ (y - 1 / 16) * (2 * φ - 1 - v / 8) :=
    mul_le_mul (by linarith) a2 (by norm_num) (by linarith)
  nlinarith

/-- With the end of the second bin at 1 the loss is least. -/
theorem to_one (hb : b ∈ near q) {r : ℝ} (hr : r ≤ 1 - q) (hy : b < y) (hy1 : y ≤ 1) :
    cost F (1 - r) b 1 ≤ cost F (1 - r) b y := by
  have h0 := near_sub h.small hb
  have h1 := h.second y ⟨by linarith, hy1⟩
  have h2 := h.lower hb
  have h3 := h.slope
  have h4 := h.slope_le
  have h5 := h.pos
  have h6 := h.low
  obtain ⟨q0, q1⟩ := h.small
  have a1 : v ≤ 1 / 3 := by linarith
  have a2 : v * (b - 1 / 16) ≤ 1 / 3 * (q / 1280) :=
    (mul_le_mul_of_nonneg_left (by linarith [hb.2]) h5).trans
      (mul_le_mul_of_nonneg_right a1 (by linarith))
  have a3 : 1 - v * (1 - b) - F b ≤ q / 2 := by linarith
  have a4 : 0 ≤ (1 - y) * ((1 - r) - 2 * (1 - v * (1 - b) - F b)) :=
    mul_nonneg (by linarith) (by linarith)
  have a5 : 0 ≤ (1 - b) * (1 - v * (1 - y) - F y) := mul_nonneg (by linarith) (by linarith)
  rw [cost, cost, h.one, div_le_div_iff₀ (by linarith) (by linarith), mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  nlinarith

/-- Smaller shares on the left cost more. -/
theorem share (hb : b ∈ near q) {r : ℝ} (hr : r ≤ 1 - 2 * q ∨ r = 1 - q) :
    two F (1 - q) b ≤ two F r b := by
  rcases hr with hr | rfl
  swap; · exact le_rfl
  have h0 := near_sub h.small hb
  have h1 := two_sub h.zero h.one (by linarith) (by linarith : b < 1) r (1 - q)
  have h2 := h.lower hb
  have h3 := h.low
  obtain ⟨q0, q1⟩ := h.small
  have h4 : 0 ≤ (r - (1 - q)) * (r + (1 - q) - 2 * F b) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  rw [← h1] at h4
  have := nonneg_of_mul_nonneg_left h4 (mul_pos (by linarith) (by linarith) : 0 < b * (1 - b))
  linarith

end Drop

/-! ## The crossing -/

/-- The least loss with a knot near 1/16 depends continuously on the parameter. -/
theorem continuous_least {F : ℝ → ℝ → ℝ} (hF : Continuous ↿F) (hq : 0 < q ∧ q ≤ 1 / 2) (r : ℝ) :
    Continuous fun w => sInf (range fun b : near q => two (F w) r b) := by
  have h1 : Continuous ↿fun (w : ℝ) (b : near q) => two (F w) r b := by
    have c0 : Continuous fun x : ℝ × near q => F x.1 0 :=
      hF.comp (continuous_fst.prodMk continuous_const)
    have c1 : Continuous fun x : ℝ × near q => F x.1 1 :=
      hF.comp (continuous_fst.prodMk continuous_const)
    have c2 : Continuous fun x : ℝ × near q => F x.1 x.2 :=
      hF.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
    have c3 : Continuous fun x : ℝ × near q => (x.2 : ℝ) :=
      continuous_subtypeVal.comp continuous_snd
    have d (x : ℝ × near q) := near_sub hq x.2.2
    simp only [Function.HasUncurry.uncurry, id, two, cost]
    refine .add (.div (by fun_prop) (by fun_prop) fun x => ?_)
      (.div (by fun_prop) (by fun_prop) fun x => ?_)
    · have := d x; linarith
    · have := d x; linarith
  simpa [image_univ] using isCompact_univ.continuous_sInf h1

/-- The least loss is attained. -/
theorem exists_min (hc : Continuous F) (hq : 0 < q ∧ q ≤ 1 / 2) (r : ℝ) :
    ∃ z ∈ near q, two F r z = sInf (range fun b : near q => two F r b) ∧
      ∀ b ∈ near q, two F r z ≤ two F r b := by
  have h1 : ContinuousOn (two F r) (near q) := by
    unfold two cost
    refine .add (.div (by fun_prop) (by fun_prop) fun x hx => ?_)
      (.div (by fun_prop) (by fun_prop) fun x hx => ?_)
    · have := near_sub hq hx; linarith
    · have := near_sub hq hx; linarith
  obtain ⟨z, hz, h2⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (by linarith [hq.1] : (1 - q / 80) / 16 ≤ (1 + q / 80) / 16)) h1
  have h3 : ∀ b ∈ near q, two F r z ≤ two F r b := fun b hb => h2 hb
  refine ⟨z, hz, ?_, h3⟩
  have h4 : IsLeast (range fun b : near q => two F r b) (two F r z) :=
    ⟨⟨⟨z, hz⟩, rfl⟩, by rintro _ ⟨b, rfl⟩; exact h3 b b.2⟩
  exact h4.csInf_eq.symm

/-- **The tie.** For some parameter the two least losses are equal, and the best knots `z₁ < z₂` are
different. -/
theorem exists_tie {d f F : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {w₀ w₁ : ℝ} (hw : w₀ ≤ w₁)
    (hF : Continuous ↿F) (h : ∀ w ∈ Icc w₀ w₁, Drop (d w) (F w) q (v w))
    (h0 : F w₀ (1 / 16) = 1 - q / 2 - q / 40) (h1 : F w₁ (1 / 16) = 1 - q / 2 + q / 40)
    (hf : ∀ w ∈ Icc w₀ w₁, ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (F w) (f w y) y ∧ 0 < f w y) :
    ∃ w ∈ Icc w₀ w₁, ∃ z₁ z₂ T : ℝ, (1 - q / 80) / 16 < z₁ ∧ z₁ < z₂ ∧ z₂ < (1 + q / 80) / 16 ∧
      two (F w) (1 - q) z₁ = T ∧ cost (F w) 1 0 z₂ = T ∧
      (∀ b ∈ near q, T ≤ two (F w) (1 - q) b) ∧
      ∀ y ∈ Icc ((1 - q / 80) / 16) 1, T ≤ cost (F w) 1 0 y := by
  have hq := (h w₀ ⟨le_rfl, hw⟩).small
  have hc (w) : Continuous (F w) := hF.comp (continuous_const.prodMk continuous_id)
  have mid : (1 : ℝ) / 16 ∈ near q := ⟨by linarith [hq.1], by linarith [hq.1]⟩
  set A := fun w => sInf (range fun b : near q => two (F w) (1 - q) b) with hA
  set B := fun w => sInf (range fun b : near q => two (F w) 1 b) with hB
  have cmp (w) (hw : w ∈ Icc w₀ w₁) {b} (hb : b ∈ near q) :
      (two (F w) 1 b - two (F w) (1 - q) b) * (b * (1 - b)) = q * (2 - q - 2 * F w b) ∧
        0 < b * (1 - b) := by
    have g1 := near_sub hq hb
    refine ⟨?_, mul_pos (by linarith) (by linarith)⟩
    rw [two_sub (h w hw).zero (h w hw).one (by linarith) (by linarith)]
    ring
  have s0 : A w₀ ≤ B w₀ := by
    obtain ⟨z, hz, g1, -⟩ := exists_min (hc w₀) hq 1
    obtain ⟨z', -, g2, g3⟩ := exists_min (hc w₀) hq (1 - q)
    simp only [hA, hB, ← g1, ← g2]
    refine (g3 z hz).trans ?_
    obtain ⟨g4, g5⟩ := cmp w₀ ⟨le_rfl, hw⟩ hz
    have g6 := (h w₀ ⟨le_rfl, hw⟩).upper hz
    have : 0 ≤ q * (2 - q - 2 * F w₀ z) := mul_nonneg hq.1.le (by linarith [hq.1])
    rw [← g4] at this
    linarith [nonneg_of_mul_nonneg_left this g5]
  have s1 : B w₁ ≤ A w₁ := by
    obtain ⟨z, hz, g1, -⟩ := exists_min (hc w₁) hq (1 - q)
    obtain ⟨z', -, g2, g3⟩ := exists_min (hc w₁) hq 1
    simp only [hA, hB, ← g1, ← g2]
    refine (g3 z hz).trans ?_
    obtain ⟨g4, g5⟩ := cmp w₁ ⟨hw, le_rfl⟩ hz
    have g6 := (h w₁ ⟨hw, le_rfl⟩).lower hz
    have : 0 ≤ q * (2 * F w₁ z - (2 - q)) := mul_nonneg hq.1.le (by linarith [hq.1])
    have g7 : 0 ≤ (two (F w₁) (1 - q) z - two (F w₁) 1 z) * (z * (1 - z)) := by linarith
    linarith [nonneg_of_mul_nonneg_left g7 g5]
  obtain ⟨w, hwI, hAB⟩ := isPreconnected_Icc.intermediate_value₂ (left_mem_Icc.2 hw)
    (right_mem_Icc.2 hw) (continuous_least hF hq (1 - q)).continuousOn
    (continuous_least hF hq 1).continuousOn s0 s1
  have hd := h w hwI
  obtain ⟨z₁, m1, e1, l1⟩ := exists_min (hc w) hq (1 - q)
  obtain ⟨z₂, m2, e2, l2⟩ := exists_min (hc w) hq 1
  have e : two (F w) (1 - q) z₁ = two (F w) 1 z₂ := by rw [e1, e2]; exact hAB
  have n1 := near_sub hq m1
  have n2 := near_sub hq m2
  have p1 : (1 - q / 80) / 16 < z₁ := by
    by_contra! hc
    exact absurd (l1 _ mid) (not_le.2 (hd.left (by linarith) hc))
  have p2 : z₂ < (1 + q / 80) / 16 := by
    by_contra! hc
    exact absurd (l2 _ mid) (not_le.2 (hd.right hc (by linarith)))
  -- `F z₁ ≤ 1 - q/2 ≤ F z₂`
  have r1 : F w z₁ ≤ 1 - q / 2 := by
    obtain ⟨g4, g5⟩ := cmp w hwI m1
    have : 0 ≤ q * (2 - q - 2 * F w z₁) := by
      rw [← g4]; exact mul_nonneg (by linarith [l2 z₁ m1]) g5.le
    linarith [nonneg_of_mul_nonneg_right this hq.1]
  have r2 : 1 - q / 2 ≤ F w z₂ := by
    obtain ⟨g4, g5⟩ := cmp w hwI m2
    have : 0 ≤ q * (2 * F w z₂ - (2 - q)) := by
      have : 0 ≤ (two (F w) (1 - q) z₂ - two (F w) 1 z₂) * (z₂ * (1 - z₂)) :=
        mul_nonneg (by linarith [l1 z₂ m2]) g5.le
      linarith
    linarith [nonneg_of_mul_nonneg_right this hq.1]
  have mono : StrictMonoOn (F w) (Ioo 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 1) (hc w).continuousOn fun x hx => by
      rw [interior_Ioo] at hx
      rw [(hf w hwI x hx).1.deriv]; exact (hf w hwI x hx).2
  have o1 : z₁ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have o2 : z₂ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have p3 : z₁ < z₂ := by
    refine lt_of_le_of_ne ((mono.le_iff_le o1 o2).1 (r1.trans r2)) ?_
    rintro rfl
    have hnear : near q ∈ 𝓝 z₁ := Icc_mem_nhds p1 p2
    obtain ⟨g1, g2⟩ := hf w hwI z₁ o1
    have dd (r : ℝ) : DifferentiableAt ℝ (two (F w) r) z₁ := by
      have := g1.differentiableAt
      have : z₁ - 0 ≠ 0 := by linarith
      have : 1 - z₁ ≠ 0 := by linarith
      unfold two cost
      fun_prop (disch := assumption)
    have q1 : HasDerivAt (two (F w) (1 - q)) 0 z₁ := by
      have : IsLocalMin (two (F w) (1 - q)) z₁ := by filter_upwards [hnear] with b hb using l1 b hb
      simpa [this.deriv_eq_zero] using (dd (1 - q)).hasDerivAt
    have q2 : HasDerivAt (two (F w) 1) 0 z₁ := by
      have : IsLocalMin (two (F w) 1) z₁ := by filter_upwards [hnear] with b hb using l2 b hb
      simpa [this.deriv_eq_zero] using (dd 1).hasDerivAt
    have q3 := (q2.sub q1).mul ((hasDerivAt_id z₁).mul ((hasDerivAt_id z₁).const_sub 1))
    have q4 : HasDerivAt (fun b => q * (2 - q - 2 * F w b)) (q * (-(2 * f w z₁))) z₁ :=
      ((g1.const_mul 2).const_sub (2 - q)).const_mul q
    have q5 := q4.congr_of_eventuallyEq (f₁ := (two (F w) 1 - two (F w) (1 - q)) *
      (id * fun x => 1 - id x)) (by
        filter_upwards [hnear] with b hb using (cmp w hwI hb).1)
    have q6 := q3.unique q5
    simp only [Pi.sub_apply, e, sub_self, zero_mul, add_zero] at q6
    nlinarith [mul_pos hq.1 g2]
  refine ⟨w, hwI, z₁, z₂, _, p1, p3, p2, rfl, by rw [e, two_one], l1, fun y hy => ?_⟩
  rw [e, ← two_one]
  rcases le_total y ((1 + q / 80) / 16) with g | g
  · exact l2 y ⟨hy.1, g⟩
  · exact (l2 _ mid).trans (hd.right g hy.2).le

end TieBins
