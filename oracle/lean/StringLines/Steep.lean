module

public import StringSlope.Shape
public import StringSlope.Noise
import Mathlib.Tactic

/-! # The taut string where a density is steep

`Slant`: σ f grows at least like c x on an interval [p,q]. If the noise is small, the string turns
one way only there (`turn_right`), and its bins are short (`bin_short`). Outside [p,q] nothing is
assumed. `block_near`: so there is a block of bins around each point inside [p,q] on which the
lines of `Lines.lean` are used. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.StringLines
open StringSlope GeneralPilot TautString

variable {n m a b i j k : ℕ} {X : Fin n → ℝ} {f S : ℝ → ℝ} {t w : ℕ → ℝ}
  {ε σ c A R r ρ x y z v p q s e lam : ℝ}

/-- On [p,q] ⊆ [0,1] the function σ f grows at least like c x, where σ is 1 or -1. -/
structure Slant (f : ℝ → ℝ) (σ c p q : ℝ) : Prop where
  sign : σ = 1 ∨ σ = -1
  c0 : 0 < c
  p0 : 0 ≤ p
  q1 : q ≤ 1
  grow : ∀ x y, p ≤ x → x ≤ y → y ≤ q → c*(y-x) ≤ σ * (f y - f x)

/-- The error of an interval is at most linear in its length. r stands for (log n/n)^{1/3}. -/
def SmallNoise (f : ℝ → ℝ) (X : Fin n → ℝ) (A r : ℝ) : Prop :=
  ∀ y z, 0 ≤ y → y ≤ z → z ≤ 1 → gapErr f X y z ≤ A * (2*r^2 + r*(z-y))

theorem Slant.sq (h : Slant f σ c p q) : σ * σ = 1 := by
  rcases h.sign with e | e <;> rw [e] <;> norm_num

/-- The distribution function is bent. -/
theorem Slant.bend (h : Slant f σ c p q) (hf : H1Density f) (hy : p ≤ y) (hyx : y ≤ x)
    (hxv : x ≤ v) (hv : v ≤ q) : c/2 * ((x-y)*(v-x)*(v-y)) ≤
      σ * (prim f y * (v-x) + prim f v * (x-y) - prim f x * (v-y)) := by
  have hy0 := h.p0.trans hy
  have hv1 := hv.trans h.q1
  have i1 := f_int hf hy0 hyx (hxv.trans hv1)
  have i2 := f_int hf (hy0.trans hyx) hxv hv1
  have h1 : ∫ z in y..x, σ * f z ≤ ∫ z in y..x, (σ * f x - c*(x-z)) :=
    intervalIntegral.integral_mono_on hyx (i1.const_mul σ)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun z hz => by
        linarith [h.grow z x (hy.trans hz.1) hz.2 (hxv.trans hv)]
  have h2 : ∫ z in x..v, (σ * f x + c*(z-x)) ≤ ∫ z in x..v, σ * f z :=
    intervalIntegral.integral_mono_on hxv (Continuous.intervalIntegrable (by fun_prop) _ _)
      (i2.const_mul σ) fun z hz => by linarith [h.grow x z (hy.trans hyx) hz.1 (hz.2.trans hv)]
  have e1 : ∫ z in y..x, (σ * f x - c*(x-z)) = σ * f x * (x-y) - c/2*(x-y)^2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z => σ * f x * z + c/2*(x-z)^2) (fun z _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · ring
    · have := ((hasDerivAt_id' z).const_mul (σ * f x)).add
        ((((hasDerivAt_id' z).const_sub x).pow 2).const_mul (c/2))
      refine this.congr_deriv ?_
      norm_num; ring
  have e2 : ∫ z in x..v, (σ * f x + c*(z-x)) = σ * f x * (v-x) + c/2*(v-x)^2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z => σ * f x * z + c/2*(z-x)^2) (fun z _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · ring
    · have := ((hasDerivAt_id' z).const_mul (σ * f x)).add
        ((((hasDerivAt_id' z).sub_const x).pow 2).const_mul (c/2))
      refine this.congr_deriv ?_
      norm_num; ring
  rw [intervalIntegral.integral_const_mul, ← prim_diff hf hy0 hyx (hxv.trans hv1), e1] at h1
  rw [intervalIntegral.integral_const_mul, ← prim_diff hf (hy0.trans hyx) hxv hv1, e2] at h2
  have h3 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hxv)
  have h4 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hyx)
  nlinarith

/-! ### Walls and noise -/

theorem wall_gam (f : ℝ → ℝ) (X : Fin n → ℝ) (s : ℝ) :
    ∃ e : Bool, ∀ x, wall X s x = prim f x + gam f X e x := by
  classical
  by_cases h : s = 1
  · exact ⟨false, fun x => by simp [wall, h, gam]⟩
  · exact ⟨true, fun x => by simp [wall, h, gam]⟩

/-- Three values of the walls against the density. -/
theorem three (hN : SmallNoise f X A r) (hs : s = 1 ∨ s = -1) (hy : 0 ≤ y) (hyx : y ≤ x)
    (hxv : x ≤ v) (hv : v ≤ 1) (s1 s2 s3 : ℝ) :
    s * (wall X s1 y * (v-x) + wall X s3 v * (x-y) - wall X s2 x * (v-y)) ≤
      s * (prim f y * (v-x) + prim f v * (x-y) - prim f x * (v-y)) +
        A * (2*r^2*(v-y) + 2*r*((x-y)*(v-x))) := by
  obtain ⟨e1, h1⟩ := wall_gam f X s1
  obtain ⟨e2, h2⟩ := wall_gam f X s2
  obtain ⟨e3, h0⟩ := wall_gam f X s3
  have h3 := (gam_le_gapErr (f := f) (X := X) (y := y) (z := x) e2 e1).trans
    (hN y x hy hyx (hxv.trans hv))
  have h4 := (gam_le_gapErr (f := f) (X := X) (y := x) (z := v) e3 e2).trans
    (hN x v (hy.trans hyx) hxv hv)
  rw [h1, h0, h2]
  have h5 : -(s * (gam f X e2 x - gam f X e1 y)) ≤ A * (2*r^2 + r*(x-y)) := by
    rcases hs with rfl | rfl <;> linarith [(abs_le.mp h3).1, (abs_le.mp h3).2]
  have h6 : s * (gam f X e3 v - gam f X e2 x) ≤ A * (2*r^2 + r*(v-x)) := by
    rcases hs with rfl | rfl <;> linarith [(abs_le.mp h4).1, (abs_le.mp h4).2]
  have h7 := mul_le_mul_of_nonneg_right h5 (sub_nonneg.mpr hxv)
  have h8 := mul_le_mul_of_nonneg_right h6 (sub_nonneg.mpr hyx)
  nlinarith

/-- The size of the noise, the radius and the interval. -/
structure Tiny (A c r ε ρ : ℝ) : Prop where
  A0 : 0 ≤ A
  c0 : 0 < c
  r0 : 0 < r
  eps : (2*A + 4*A^2/c)*r^2 < ε
  far : 8*A*r < c*ρ
  le : r ≤ ρ

theorem Tiny.e0 (h : Tiny A c r ε ρ) : 0 < ε := by
  have := h.A0; have := h.c0
  exact lt_of_le_of_lt (by positivity) h.eps

/-- The gain is larger than the noise. An end is an end of the stretch (e = 0) or far away. -/
theorem Tiny.no_room (h : Tiny A c r ε ρ) {P Q e1 e2 : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (h1 : e1 = 0 ∨ (e1 = ε ∧ ρ ≤ P)) (h2 : e2 = 0 ∨ (e2 = ε ∧ ρ ≤ Q)) :
    e1*Q + e2*P + A*(2*r^2*(P+Q) + 2*r*(P*Q)) < ε*(P+Q) + c/2*(P*Q*(P+Q)) := by
  obtain ⟨hA, hc, hr, hε, hfar, hle⟩ := h
  have hε2 : 2*A*r^2 < ε := by
    have : 0 ≤ 4*A^2/c*r^2 := by positivity
    linarith
  have hρ : 0 < ρ := hr.trans_le hle
  have hρ2 : 8*A*r^2 < c*ρ^2 := by
    calc 8*A*r^2 = 8*A*r*r := by ring
      _ ≤ 8*A*r*ρ := by gcongr
      _ < c*ρ*ρ := by gcongr
      _ = _ := by ring
  have near (h3 : ρ ≤ P+Q) : A*(2*r*(P*Q)) ≤ c/4*(P*Q*(P+Q)) := by
    have : 8*A*r ≤ c*(P+Q) := hfar.le.trans (by gcongr)
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ P*Q/4 by positivity)
    linarith
  rcases h1 with rfl | ⟨rfl, h1⟩ <;> rcases h2 with rfl | ⟨rfl, h2⟩
  · have hPQ : 0 < P+Q := by linarith
    have h11 : A*(2*r*(P*Q)) ≤ c/2*(P*Q*(P+Q)) + (4*A^2/c)*r^2*(P+Q) := by
      rcases le_total (4*A*r/c) (P+Q) with h12 | h12
      · have h13 : 4*A*r ≤ c*(P+Q) := by rw [div_le_iff₀ hc] at h12; linarith
        have : 0 ≤ (4*A^2/c)*r^2*(P+Q) := by positivity
        have h14 := mul_le_mul_of_nonneg_right h13 (show 0 ≤ P*Q/2 by positivity)
        linarith
      · have h13 : P*Q ≤ (P+Q)*(P+Q)/4 := by nlinarith [sq_nonneg (P-Q)]
        have : 0 ≤ c/2*(P*Q*(P+Q)) := by positivity
        calc A*(2*r*(P*Q)) ≤ A*(2*r*((P+Q)*(P+Q)/4)) := by gcongr
          _ = A*r/2*(P+Q)*(P+Q) := by ring
          _ ≤ A*r/2*(P+Q)*(4*A*r/c) := by gcongr
          _ = 2*A^2/c*r^2*(P+Q) := by ring
          _ ≤ 4*A^2/c*r^2*(P+Q) := by gcongr; norm_num
          _ ≤ _ := by linarith
    have h12 := mul_lt_mul_of_pos_right hε hPQ
    nlinarith
  · have g1 := near (by linarith)
    have g2 := mul_lt_mul_of_pos_right hε2 hQ
    have g3 : 2*A*r^2*P ≤ c/4*(P*Q*(P+Q)) := by
      have : 8*A*r^2 ≤ c*(Q*(P+Q)) := hρ2.le.trans (by
        have : ρ^2 ≤ Q*(P+Q) := by nlinarith
        gcongr)
      have := mul_le_mul_of_nonneg_right this hP.le
      linarith
    linarith
  · have g1 := near (by linarith)
    have g2 := mul_lt_mul_of_pos_right hε2 hP
    have g3 : 2*A*r^2*Q ≤ c/4*(P*Q*(P+Q)) := by
      have : 8*A*r^2 ≤ c*(P*(P+Q)) := hρ2.le.trans (by
        have : ρ^2 ≤ P*(P+Q) := by nlinarith
        gcongr)
      have := mul_le_mul_of_nonneg_right this hQ.le
      linarith
    linarith
  · have g1 := near (by linarith)
    have g3 : 2*A*r^2*(P+Q) < c/4*(P*Q*(P+Q)) := by
      have : 8*A*r^2 < c*(P*Q) := hρ2.trans_le (by
        have : ρ^2 ≤ P*Q := by nlinarith
        gcongr)
      have := mul_lt_mul_of_pos_right this (show 0 < P+Q by linarith)
      linarith
    linarith

section
set_option linter.unusedSectionVars false
variable (T : Taut (upCdf X) (loCdf X) S ε m t w)
include T

/-- At its ends a stretch is on the good side of the other wall. -/
theorem stretch_sides (hε : 0 ≤ ε) (H' : Stretch m w a b) :
    dir w a * S (t a) ≤ dir w a * wall X (-dir w a) (t a) ∧
      dir w a * S (t (b+1)) ≤ dir w a * wall X (-dir w a) (t (b+1)) := by
  have hm := H'.lt_m
  have hab := H'.lt
  have da := dir_step T H' (i := a) le_rfl hab
  have db := dir_step T H' (i := b-1) (by omega) (by omega)
  rw [show b-1+1 = b by omega] at db
  have la : (S (t a) = loCdf X (t a) ∧ S (t a) = upCdf X (t a)) ∨
      (S (t a) = upCdf X (t a) - ε ∧ w a < w (a+1)) ∨
      (S (t a) = loCdf X (t a) + ε ∧ w (a+1) < w a) := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0, T.zero]; exact .inl ⟨T.left.2, T.left.1⟩
    · right
      have h3 := T.turn (a-1) (by omega)
      have h4 := T.turn a (by omega)
      rw [show a-1+1 = a by omega] at h3
      rcases H'.left with h5 | h5 | h5
      · omega
      · omega
      · rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
        · exact absurd (iff_of_true h3.1 h4.1) h5
        · exact .inr ⟨h3.2, h4.1⟩
        · exact .inl ⟨h3.2, h4.1⟩
        · exact absurd (iff_of_false h3.1.not_gt h4.1.not_gt) h5
  have rb : (S (t (b+1)) = loCdf X (t (b+1)) ∧ S (t (b+1)) = upCdf X (t (b+1))) ∨
      (S (t (b+1)) = loCdf X (t (b+1)) + ε ∧ w b < w (b-1)) ∨
      (S (t (b+1)) = upCdf X (t (b+1)) - ε ∧ w (b-1) < w b) := by
    by_cases h0 : b+1 = m
    · rw [h0, T.one]; exact .inl ⟨T.right.2, T.right.1⟩
    · right
      have h3 := T.turn (b-1) (by omega)
      have h4 := T.turn b (by omega)
      rw [show b-1+1 = b by omega] at h3
      rcases H'.right with h5 | h5 | h5
      · omega
      · omega
      · rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
        · exact absurd (iff_of_true h3.1 h4.1) h5
        · exact .inr ⟨h4.2, h3.1⟩
        · exact .inl ⟨h4.2, h3.1⟩
        · exact absurd (iff_of_false h3.1.not_gt h4.1.not_gt) h5
  rcases dir_or w a with hd | hd <;> rw [hd] at da db ⊢
  · rw [wall_neg]
    constructor
    · rcases la with la | la | la <;> linarith [la.1, la.2]
    · rcases rb with rb | rb | rb <;> linarith [rb.1, rb.2]
  · rw [neg_neg, wall_one]
    constructor
    · rcases la with la | la | la <;> linarith [la.1, la.2]
    · rcases rb with rb | rb | rb <;> linarith [rb.1, rb.2]

/-- Each inner bin i ≥ 1 is in a stretch that has a turn at its left end or starts there. -/
theorem stretch_at (hi : i < m) (hi0 : 0 < i) :
    ∃ a b, Stretch m w a b ∧ a < i ∧ i ≤ b := by
  have h0 : t 0 < t i := T.strict hi0 (by omega)
  have h1 : t i < 1 := T.one ▸ T.strict hi hi
  rw [T.zero] at h0
  obtain ⟨a, b, j, H', ha, hb, hj⟩ := exists_part T (by omega) (x := t i) ⟨h0.le, h1⟩
  have hbm := H'.lt_m
  have hc := cut_piece T H' ha hb
  have h2 : j ≤ i := by
    by_contra h'
    exact absurd (hc.1.trans hj.1) (not_le.mpr (T.strict (by omega) (by omega)))
  have h3 : i ≤ j := by
    by_contra h'
    exact absurd (hj.2.trans_le hc.2) (not_lt.mpr (T.mono (by omega)))
  obtain rfl : j = i := by omega
  refine ⟨a, b, H', ?_, hb⟩
  by_contra h'
  have e : a = j := by omega
  have h5 := hj.1
  rw [← e, cut_left T H', lo, ite_eq_right (by omega)] at h5
  linarith [T.lt a (by omega)]

/-- At a knot with a turn of the sign σ the string touches the wall σ. -/
theorem turn_touch {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hi : i+1 < m) (h : σ * w i < σ * w (i+1)) :
    σ * S (t (i+1)) = σ * wall X σ (t (i+1)) + ε := by
  rcases T.turn i hi with h1 | h1 <;> rcases hσ with rfl | rfl
  · rw [wall_one]; linarith [h1.2]
  · linarith [h1.1]
  · linarith [h1.1]
  · rw [wall_neg]; linarith [h1.2]

variable (h : Slant f σ c p q) (hf : H1Density f) (hN : SmallNoise f X A r) (hT : Tiny A c r ε ρ)
include h hf hN hT

/-- **The string turns one way only** where the density is steep. -/
theorem turn_right (hi : i+1 < m) (h1 : p + ρ ≤ t (i+1)) (h2 : t (i+1) + ρ ≤ q) :
    σ * w i < σ * w (i+1) := by
  obtain ⟨a, b, H', ha, hb⟩ := stretch_at T hi (Nat.succ_pos i)
  have h3 := dir_step T H' (i := i) (by omega) (by omega)
  by_cases hs : dir w a = σ
  · rwa [hs] at h3
  exfalso
  have hsσ : σ = -dir w a := by
    rcases dir_or w a with e | e <;> rcases h.sign with e' | e'
    · exact absurd (e.trans e'.symm) hs
    · rw [e, e']
    · rw [e, e', neg_neg]
    · exact absurd (e.trans e'.symm) hs
  have hbm := H'.lt_m
  have hρ : 0 < ρ := hT.r0.trans_le hT.le
  have hε0 := hT.e0
  obtain ⟨side1, side2⟩ := stretch_sides T hε0.le H'
  have ht := touch T H' (i := i+1) (by omega) hb
  have ho := dir_or w a
  have hss : dir w a * dir w a = 1 := dir_sq w a
  set s := dir w a
  set x := t (i+1)
  have hx01 := knot_mem T (i := i+1) hi.le
  have wside {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) : s * S y ≤ s * wall X s y + ε := by
    have := wall_side T ho (x := y) ⟨hy, hy'⟩; linarith
  obtain ⟨y, s1, e1, y1, y2, y3, y4, y5⟩ : ∃ y s1 e1, t a ≤ y ∧ p ≤ y ∧ y < x ∧
      s * S y ≤ s * wall X s1 y + e1 ∧ (e1 = 0 ∨ (e1 = ε ∧ ρ ≤ x-y)) := by
    rcases le_total (x-ρ) (t a) with h4 | h4
    · exact ⟨t a, -s, 0, le_rfl, by linarith, T.strict ha (by omega), by linarith, .inl rfl⟩
    · exact ⟨x-ρ, s, ε, h4, by linarith, by linarith,
        wside (by linarith [h.p0]) (by linarith [hx01.2]), .inr ⟨rfl, by linarith⟩⟩
  obtain ⟨v, s3, e2, v1, v2, v3, v4, v5⟩ : ∃ v s3 e2, v ≤ t (b+1) ∧ v ≤ q ∧ x < v ∧
      s * S v ≤ s * wall X s3 v + e2 ∧ (e2 = 0 ∨ (e2 = ε ∧ ρ ≤ v-x)) := by
    rcases le_total (t (b+1)) (x+ρ) with h4 | h4
    · exact ⟨t (b+1), -s, 0, le_rfl, by linarith, T.strict (by omega) (by omega), by linarith,
        .inl rfl⟩
    · exact ⟨x+ρ, s, ε, h4, by linarith, by linarith,
        wside (by linarith [hx01.1]) (by linarith [h.q1]), .inr ⟨rfl, by linarith⟩⟩
  have c1 := chord T H' y1 v1 (x := x) ⟨y3.le, v3.le⟩
  have c2 := three hN ho (h.p0.trans y2) y3.le v3.le (v2.trans h.q1) s1 s s3
  have c3 := h.bend hf y2 y3.le v3.le v2
  have hP : 0 < x-y := sub_pos.mpr y3
  have hQ : 0 < v-x := sub_pos.mpr v3
  have c4 := hT.no_room hP hQ y5 v5
  set P := x-y
  set Q := v-x
  have ePQ : v-y = P+Q := by simp only [P, Q]; ring
  rw [ePQ] at c1 c2 c3
  rw [hsσ] at c3
  have h7 : s * S x = s * wall X s x + ε := by rw [ht, mul_add, ← mul_assoc, hss, one_mul]
  have h8 := mul_le_mul_of_nonneg_right y4 hQ.le
  have h9 := mul_le_mul_of_nonneg_right v4 hP.le
  have h10 : s * wall X s x * (P+Q) = s * S x * (P+Q) - ε*(P+Q) := by rw [h7]; ring
  change s * ((S x - S y) * (P+Q)) ≤ s * ((S v - S y) * P) at c1
  nlinarith

/-! ### The length of a bin -/

/-- The half length of a part [y,v] of a bin, with a loss e at its ends. -/
theorem half_part (hi : i < m) (hy : t i ≤ y) (hyv : y < v) (hv : v ≤ t (i+1)) (hpy : p ≤ y)
    (hvq : v ≤ q) {s1 s3 : ℝ} (h1 : σ * wall X s1 y + ε - e ≤ σ * S y)
    (h2 : σ * wall X s3 v + ε - e ≤ σ * S v) :
    c*((v-y)/2)^2 ≤ 2*A*(2*r^2 + r*((v-y)/2)) + 2*e := by
  set l := (v-y)/2
  have hl : 0 < l := half_pos (sub_pos.mpr hyv)
  set x := y + l
  have ev : v = x + l := by simp only [x, l]; ring
  have k0 := h.p0.trans hpy
  have k1 := hvq.trans h.q1
  have hyx : y ≤ x := by linarith
  have hxv : x ≤ v := by linarith
  have h3 := T.lin i hi x ⟨hy.trans hyx, hxv.trans hv⟩
  have h4 := T.lin i hi v ⟨hy.trans hyv.le, hv⟩
  have h0 := T.lin i hi y ⟨hy, hyv.le.trans hv⟩
  have h5 := wall_side T h.sign (x := x) ⟨k0.trans hyx, hxv.trans k1⟩
  have h7 := h.bend hf hpy hyx hxv hvq
  have h6 := three hN (s := -σ) (by rcases h.sign with e | e <;> rw [e] <;> norm_num) k0 hyx hxv
    k1 s1 σ s3
  have e1 : x - y = l := by simp only [x]; ring
  have e2 : v - x = l := by rw [ev]; ring
  have e3 : v - y = 2*l := by simp only [l]; ring
  rw [e1, e2, e3] at h7 h6
  have h8 : σ * S y + σ * S v = 2*(σ * S x) := by
    rw [h0, h3, h4, ev]; simp only [x]; ring
  have h9 : σ * wall X s1 y + σ * wall X s3 v - 2*(σ * wall X σ x) ≤ 2*e := by linarith
  have h10 := mul_le_mul_of_nonneg_right h9 hl.le
  have h11 : (c*l^2)*l ≤ (2*A*(2*r^2 + r*l) + 2*e)*l := by nlinarith
  exact le_of_mul_le_mul_right h11 hl

omit T h hf hN hT in
theorem solve_half {p e R : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hr : 0 < r) (hp : 0 ≤ p) (hrR : r ≤ R)
    (he : e ≤ R^2) (h1 : c*p^2 ≤ 2*A*(2*r^2 + r*p) + 2*e) : p ≤ (1 + 6*(A+1)/c)*R := by
  by_contra! h2
  have hR : 0 < R := hr.trans_le hrR
  set D := 1 + 6*(A+1)/c
  have hD : 1 ≤ D := by
    have : 0 ≤ 6*(A+1)/c := by positivity
    simp only [D]; linarith
  have hD2 : 6*(A+1) ≤ c*D := by
    simp only [D]; rw [mul_add c, mul_div_cancel₀ _ hc.ne']; linarith
  have h3 : R ≤ p := by nlinarith
  have h4 : 2*A*(2*r^2 + r*p) + 2*e ≤ 6*(A+1)*(R*p) := by
    have a1 : r^2 ≤ R*p := by nlinarith
    have a2 : r*p ≤ R*p := by gcongr
    have a3 : e ≤ R*p := by nlinarith
    have a4 : 0 ≤ R*p := by positivity
    calc 2*A*(2*r^2 + r*p) + 2*e ≤ 2*A*(2*(R*p) + R*p) + 2*(R*p) := by gcongr
      _ ≤ _ := by nlinarith
  have h5 : 6*(A+1)*(R*p) ≤ c*D*(R*p) := by gcongr
  have hp0 : 0 < p := hR.trans_le h3
  have h6 : c*D*(R*p) < c*p^2 := by
    calc c*D*(R*p) = c*p*(D*R) := by ring
      _ < c*p*p := by gcongr
      _ = _ := by ring
  linarith

/-- A first bound: a bin is shorter than ρ. R² stands for 2ε. -/
theorem bin_first (hrR : r ≤ R) (hεR : 2*ε ≤ R^2) (hDR : 2*(1 + 6*(A+1)/c)*R < ρ) (hi : i < m)
    (hz : z ∈ Icc (t i) (t (i+1))) (h1 : p + ρ ≤ z) (h2 : z + ρ ≤ q) :
    z - ρ < t i ∧ t (i+1) < z + ρ := by
  have hρ : 0 < ρ := hT.r0.trans_le hT.le
  have hlt := T.lt i hi
  set y := max (t i) (z-ρ)
  set v := min (t (i+1)) (z+ρ)
  have hyz : y ≤ z := max_le hz.1 (by linarith)
  have hzv : z ≤ v := le_min hz.2 (by linarith)
  have hyv : y < v := max_lt (lt_min hlt (by linarith [hz.1])) (lt_min (by linarith [hz.2])
    (by linarith))
  have hpy : p ≤ y := (by linarith : p ≤ z-ρ).trans (le_max_right _ _)
  have hvq : v ≤ q := (min_le_right _ _).trans h2
  have side {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : σ * wall X (-σ) x + ε - 2*ε ≤ σ * S x := by
    have := wall_side T (s := -σ) (by rcases h.sign with e | e <;> rw [e] <;> norm_num) (x := x)
      ⟨hx, hx1⟩
    linarith
  have h3 := half_part T h hf hN hT hi (le_max_left _ _) hyv (min_le_left _ _) hpy hvq (e := 2*ε)
    (side (h.p0.trans hpy) (hyv.le.trans (hvq.trans h.q1)))
    (side ((h.p0.trans hpy).trans hyv.le) (hvq.trans h.q1))
  have h4 := solve_half hT.A0 hT.c0 hT.r0 (by linarith) hrR hεR h3
  have h5 : v - y < ρ := by linarith
  constructor
  · by_contra! h6
    have : y = z-ρ := max_eq_right h6
    linarith
  · by_contra! h6
    have : v = z+ρ := min_eq_right h6
    linarith

/-- **A bin is short.** -/
theorem bin_short (hrR : r ≤ R) (hεR : 2*ε ≤ R^2) (hDR : 2*(1 + 6*(A+1)/c)*R < ρ) (hi : i < m)
    (hz : z ∈ Icc (t i) (t (i+1))) (h1 : p + 2*ρ ≤ z) (h2 : z + 2*ρ ≤ q) :
    0 < i ∧ i+1 < m ∧ t (i+1) - t i ≤ 2*(1 + 6*(A+1)/c)*r := by
  have hρ : 0 < ρ := hT.r0.trans_le hT.le
  obtain ⟨h3, h4⟩ := bin_first T h hf hN hT hrR hεR hDR hi hz (by linarith) (by linarith)
  have hi0 : 0 < i := by
    by_contra h5
    have e : i = 0 := by omega
    rw [e, T.zero] at h3; linarith [h.p0]
  have him : i+1 < m := by
    by_contra h5
    have e : i+1 = m := by omega
    rw [e, T.one] at h4; linarith [h.q1]
  refine ⟨hi0, him, ?_⟩
  have hlt := T.lt i hi
  obtain ⟨l, rfl⟩ : ∃ l, i = l+1 := ⟨i-1, by omega⟩
  have g1 := turn_touch T h.sign hi (turn_right T h hf hN hT hi (by linarith) (by linarith [hz.1]))
  have g2 := turn_touch T h.sign him
    (turn_right T h hf hN hT him (by linarith [hz.2]) (by linarith))
  have h5 := half_part T h hf hN hT hi le_rfl hlt le_rfl (by linarith) (by linarith)
    (e := 0) (s1 := σ) (s3 := σ) (by linarith) (by linarith)
  have h6 := solve_half hT.A0 hT.c0 hT.r0 (by linarith) le_rfl (sq_nonneg r) h5
  linarith

end

end OracleCount.StringLines
