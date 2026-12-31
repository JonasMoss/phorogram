module

public import StringSlope.Shape
public import StringSlope.Noise
import Mathlib.Tactic

/-! # The taut string of a steep density

`Steep`: σ f' ≥ c > 0 on [0,1], and f' is Lipschitz. If the noise is small, the string turns one way
only (`all_turns`), and its bins are short (`bin_le`, `end_le`). -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.StringLines
open StringSlope GeneralPilot TautString

variable {n m a b i j : ℕ} {X : Fin n → ℝ} {f d S : ℝ → ℝ} {t w : ℕ → ℝ}
  {ε σ c L H A r x y z v p q s : ℝ}

/-- d is the derivative of f on [0,1]. It has the sign σ, c ≤ |d| ≤ L, and the Lipschitz constant H. -/
structure Steep (f d : ℝ → ℝ) (σ c L H : ℝ) : Prop where
  sign : σ = 1 ∨ σ = -1
  c0 : 0 < c
  H0 : 0 ≤ H
  der : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (d x) (Icc 0 1) x
  low : ∀ x ∈ Icc (0:ℝ) 1, c ≤ σ * d x
  up : ∀ x ∈ Icc (0:ℝ) 1, |d x| ≤ L
  lip : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |d x - d y| ≤ H * |x-y|

/-- The error of an interval is at most linear in its length. r stands for (log n/n)^{1/3}. -/
def SmallNoise (f : ℝ → ℝ) (X : Fin n → ℝ) (A r : ℝ) : Prop :=
  ∀ y z, 0 ≤ y → y ≤ z → z ≤ 1 → gapErr f X y z ≤ A * (2*r^2 + r*(z-y))

theorem Steep.sq (h : Steep f d σ c L H) : σ * σ = 1 := by
  rcases h.sign with e | e <;> rw [e] <;> norm_num

theorem Steep.taylor (h : Steep f d σ c L H) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hr : |y-x| ≤ r) : |f y - f x - d x * (y-x)| ≤ H * r^2 := by
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hr
  have hsub : uIcc x y ⊆ Icc (0:ℝ) 1 := (convex_Icc 0 1).ordConnected.uIcc_subset hx hy
  have h1 := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => f z - d x * z) (f' := fun z => d z - d x) (C := H*r) (s := uIcc x y)
    (fun z hz => by
      have h2 := ((h.der z (hsub hz)).mono hsub).sub (((hasDerivWithinAt_id z _).const_mul (d x)))
      rw [mul_one] at h2; exact h2)
    (fun z hz => by
      rw [Real.norm_eq_abs]
      refine (h.lip z (hsub hz) x hx).trans (mul_le_mul_of_nonneg_left ?_ h.H0)
      exact (abs_sub_left_of_mem_uIcc hz).trans hr) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
  calc |f y - f x - d x * (y-x)| = |f y - d x * y - (f x - d x * x)| := by congr 1; ring
    _ ≤ H*r*|y-x| := h1
    _ ≤ H*r*r := by have := h.H0; gcongr
    _ = _ := by ring

theorem Steep.lipschitz (h : Steep f d σ c L H) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |f y - f x| ≤ L * |y-x| := by
  have := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := d) (C := L) h.der (fun z hz => h.up z hz) hx hy
  simpa [Real.norm_eq_abs] using this

/-- σ f grows at least like c x. -/
theorem Steep.grow (h : Steep f d σ c L H) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    c*(y-x) ≤ σ * (f y - f x) := by
  have hm : MonotoneOn (fun z => σ * f z - c * z) (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun z => σ * d z - c) (convex_Icc 0 1)
      (fun z hz => (((h.der z hz).const_mul σ).sub
        ((hasDerivWithinAt_id z _).const_mul c)).continuousWithinAt)
      (fun z hz => by
        have h1 := (((h.der z (interior_subset hz)).mono interior_subset).const_mul σ).sub
          ((hasDerivWithinAt_id z (interior (Icc (0:ℝ) 1))).const_mul c)
        rw [mul_one] at h1; exact h1)
      (fun z hz => by linarith [h.low z (interior_subset hz)])
  have := hm ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy
  simp only at this; linarith

/-- The distribution function is bent. -/
theorem Steep.bend (h : Steep f d σ c L H) (hf : H1Density f) (hy : 0 ≤ y) (hyx : y ≤ x)
    (hxv : x ≤ v) (hv : v ≤ 1) : c/2 * ((x-y)*(v-x)*(v-y)) ≤
      σ * (prim f y * (v-x) + prim f v * (x-y) - prim f x * (v-y)) := by
  have i1 := f_int hf hy hyx (hxv.trans hv)
  have i2 := f_int hf (hy.trans hyx) hxv hv
  have h1 : ∫ z in y..x, σ * f z ≤ ∫ z in y..x, (σ * f x - c*(x-z)) :=
    intervalIntegral.integral_mono_on hyx (i1.const_mul σ)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun z hz => by
        linarith [h.grow (hy.trans hz.1) hz.2 (hxv.trans hv)]
  have h2 : ∫ z in x..v, (σ * f x + c*(z-x)) ≤ ∫ z in x..v, σ * f z :=
    intervalIntegral.integral_mono_on hxv (Continuous.intervalIntegrable (by fun_prop) _ _)
      (i2.const_mul σ) fun z hz => by linarith [h.grow (hy.trans hyx) hz.1 (hz.2.trans hv)]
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
  rw [intervalIntegral.integral_const_mul, ← prim_diff hf hy hyx (hxv.trans hv), e1] at h1
  rw [intervalIntegral.integral_const_mul, ← prim_diff hf (hy.trans hyx) hxv hv, e2] at h2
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
    (hxv : x ≤ v) (hv : v ≤ 1) (s1 s2 : ℝ) :
    s * (wall X s1 y * (v-x) + wall X s1 v * (x-y) - wall X s2 x * (v-y)) ≤
      s * (prim f y * (v-x) + prim f v * (x-y) - prim f x * (v-y)) +
        A * (2*r^2*(v-y) + 2*r*((x-y)*(v-x))) := by
  obtain ⟨e1, h1⟩ := wall_gam f X s1
  obtain ⟨e2, h2⟩ := wall_gam f X s2
  have h3 := (gam_le_gapErr (f := f) (X := X) (y := y) (z := x) e2 e1).trans
    (hN y x hy hyx (hxv.trans hv))
  have h4 := (gam_le_gapErr (f := f) (X := X) (y := x) (z := v) e1 e2).trans
    (hN x v (hy.trans hyx) hxv hv)
  rw [h1, h1, h2]
  have h5 : -(s * (gam f X e2 x - gam f X e1 y)) ≤ A * (2*r^2 + r*(x-y)) := by
    rcases hs with rfl | rfl <;> linarith [(abs_le.mp h3).1, (abs_le.mp h3).2]
  have h6 : s * (gam f X e1 v - gam f X e2 x) ≤ A * (2*r^2 + r*(v-x)) := by
    rcases hs with rfl | rfl <;> linarith [(abs_le.mp h4).1, (abs_le.mp h4).2]
  have h7 := mul_le_mul_of_nonneg_right h5 (sub_nonneg.mpr hxv)
  have h8 := mul_le_mul_of_nonneg_right h6 (sub_nonneg.mpr hyx)
  nlinarith

section
set_option linter.unusedSectionVars false
variable (T : Taut (upCdf X) (loCdf X) S ε m t w) (h : Steep f d σ c L H) (hf : H1Density f)
  (hN : SmallNoise f X A r) (hA : 0 ≤ A) (hr : 0 < r) (hε : (2*A + 4*A^2/c)*r^2 < ε)

include T in
/-- At its ends a stretch is on the good side of the other wall. -/
theorem stretch_sides (H' : Stretch m w a b) :
    dir w a * S (t a) ≤ dir w a * wall X (-dir w a) (t a) + max 0 (-ε) ∧
      dir w a * S (t (b+1)) ≤ dir w a * wall X (-dir w a) (t (b+1)) + max 0 (-ε) := by
  have hm := H'.lt_m
  have hab := H'.lt
  have da := dir_step T H' (i := a) le_rfl hab
  have db := dir_step T H' (i := b-1) (by omega) (by omega)
  rw [show b-1+1 = b by omega] at db
  have m1 := le_max_left 0 (-ε)
  have m2 := le_max_right 0 (-ε)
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

include T h hf hN hA hr hε

/-- **Every stretch has the direction of f.** -/
theorem stretch_dir (H' : Stretch m w a b) : dir w a = σ := by
  by_contra hne
  have hc := h.c0
  have hε0 : 0 < ε := lt_of_le_of_lt (by positivity) hε
  have hs : dir w a = -σ := by
    rcases dir_or w a with e | e <;> rcases h.sign with e' | e'
    · exact absurd (e.trans e'.symm) hne
    · rw [e, e', neg_neg]
    · rw [e, e']
    · exact absurd (e.trans e'.symm) hne
  have hm := H'.lt_m
  have hab := H'.lt
  have h1 := chord T H' le_rfl le_rfl (x := t (a+1))
    ⟨T.mono (Nat.le_succ a), T.mono (by omega)⟩
  have h2 := touch T H' (i := a+1) (by omega) (by omega)
  obtain ⟨h3, h4⟩ := stretch_sides T H'
  rw [max_eq_left (by linarith), add_zero] at h3 h4
  have hp : 0 < t (a+1) - t a := sub_pos.mpr (T.lt a (by omega))
  have hq : 0 < t (b+1) - t (a+1) := sub_pos.mpr (T.strict (by omega) (by omega))
  have k0 := (knot_mem T (i := a) (by omega)).1
  have k1 := (knot_mem T (i := b+1) hm).2
  have h5 := three hN h.sign k0 (sub_pos.mp hp).le (sub_pos.mp hq).le k1 (-dir w a) (dir w a)
  have h6 := h.bend hf k0 (sub_pos.mp hp).le (sub_pos.mp hq).le k1
  -- the same with the other sign
  have h5' := three hN (s := -σ) (by rcases h.sign with e | e <;> rw [e] <;> norm_num) k0
    (sub_pos.mp hp).le (sub_pos.mp hq).le k1 (-dir w a) (dir w a)
  set s := dir w a
  have hss : s * s = 1 := dir_sq w a
  set P := t (a+1) - t a
  set Q := t (b+1) - t (a+1)
  have ePQ : t (b+1) - t a = P + Q := by simp only [P, Q]; ring
  rw [ePQ] at h1 h5' h6
  have h7 : s * S (t (a+1)) = s * wall X s (t (a+1)) + ε := by
    rw [h2, mul_add, ← mul_assoc, hss, one_mul]
  have h8 := mul_le_mul_of_nonneg_right h3 hq.le
  have h9 := mul_le_mul_of_nonneg_right h4 hp.le
  rw [← hs] at h5'
  have hsσ : σ = -s := by rw [hs, neg_neg]
  rw [hsσ] at h6
  have h10 : ε*(P+Q) + c/2*(P*Q*(P+Q)) ≤ A*(2*r^2*(P+Q) + 2*r*(P*Q)) := by
    have : s * wall X s (t (a+1)) * (P+Q) = s * S (t (a+1)) * (P+Q) - ε*(P+Q) := by rw [h7]; ring
    nlinarith
  have hPQ : 0 < P+Q := by linarith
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

/-- **The string turns one way only.** -/
theorem all_turns (hi : i+1 < m) : σ * w i < σ * w (i+1) := by
  have h0 := T.strict (Nat.succ_pos i) (by omega : 0 < m)
  have h1 : t (i+1) < 1 := T.one ▸ T.strict hi hi
  rw [T.zero] at h0
  obtain ⟨a, b, j, H', ha, hb, hj⟩ := exists_part T (by omega) (x := t (i+1)) ⟨h0.le, h1⟩
  have hbm := H'.lt_m
  have hc := cut_piece T H' ha hb
  have h2 : j ≤ i+1 := by
    by_contra h'
    exact absurd (hc.1.trans hj.1) (not_le.mpr (T.strict (by omega) (by omega)))
  have h3 : i+1 ≤ j := by
    by_contra h'
    exact absurd (hj.2.trans_le hc.2) (not_lt.mpr (T.mono (by omega)))
  obtain rfl : j = i+1 := by omega
  have h4 : a ≤ i := by
    by_contra h'
    have e : a = i+1 := by omega
    have h5 := hj.1
    rw [← e, cut_left T H', lo, ite_eq_right (by omega)] at h5
    linarith [T.lt a (by omega)]
  rw [← stretch_dir T h hf hN hA hr hε H']
  exact dir_step T H' h4 (by omega)

/-- The whole string is one stretch. -/
theorem one_stretch (hm : 2 ≤ m) : Stretch m w 0 (m-1) ∧ dir w 0 = σ := by
  have key := fun i hi => all_turns T h hf hN hA hr hε (i := i) hi
  have H' : Stretch m w 0 (m-1) := by
    refine ⟨by omega, by omega, .inl rfl, .inr (.inl (by omega)), fun e h1 h2 => ?_⟩
    simp only [StringSlope.Ext, not_or, not_not]
    refine ⟨by omega, by omega, ?_⟩
    have k1 := key (e-1) (by omega)
    have k2 := key e (by omega)
    rw [show e-1+1 = e by omega] at k1
    rcases h.sign with e' | e' <;> rw [e'] at k1 k2
    · exact iff_of_true (by linarith) (by linarith)
    · exact iff_of_false (by linarith) (by linarith)
  exact ⟨H', stretch_dir T h hf hN hA hr hε H'⟩

/-! ### The length of a bin -/

/-- The half length of a bin, with a loss e at its ends. -/
theorem half_bin (hi : i < m) {e : ℝ}
    (h1 : σ * wall X σ (t i) + ε - e ≤ σ * S (t i))
    (h2 : σ * wall X σ (t (i+1)) + ε - e ≤ σ * S (t (i+1))) :
    c*((t (i+1) - t i)/2)^2 ≤ 2*A*(2*r^2 + r*((t (i+1) - t i)/2)) + 2*e := by
  set p := (t (i+1) - t i)/2
  have hp : 0 < p := half_pos (sub_pos.mpr (T.lt i hi))
  set x := t i + p
  have k0 := (knot_mem T hi.le).1
  have k1 := (knot_mem T (i := i+1) hi).2
  have ev : t (i+1) = x + p := by simp only [x, p]; ring
  have hx : x ∈ Icc (t i) (t (i+1)) := ⟨by linarith, by linarith⟩
  have h3 := T.lin i hi x hx
  have h4 := T.lin i hi (t (i+1)) ⟨(T.lt i hi).le, le_rfl⟩
  have h5 := wall_side T h.sign (x := x) ⟨k0.trans hx.1, hx.2.trans k1⟩
  have h6 := three hN (s := σ) h.sign k0 hx.1 hx.2 k1 σ σ
  have h7 := h.bend hf k0 hx.1 hx.2 k1
  have h6' := three hN (s := -σ) (by rcases h.sign with e | e <;> rw [e] <;> norm_num) k0 hx.1 hx.2
    k1 σ σ
  have e1 : x - t i = p := by simp only [x]; ring
  have e2 : t (i+1) - x = p := by rw [ev]; ring
  have e3 : t (i+1) - t i = 2*p := by simp only [p]; ring
  rw [e1, e2, e3] at h7 h6'
  rw [e1] at h3
  rw [e3] at h4
  have h8 : σ * S (t i) + σ * S (t (i+1)) = 2*(σ * S x) := by rw [h3, h4]; ring
  have h9 : σ * wall X σ (t i) + σ * wall X σ (t (i+1)) - 2*(σ * wall X σ x) ≤ 2*e := by linarith
  have h10 := mul_le_mul_of_nonneg_right h9 hp.le
  have h11 : (c*p^2)*p ≤ (2*A*(2*r^2 + r*p) + 2*e)*p := by nlinarith
  exact le_of_mul_le_mul_right h11 hp

theorem solve_half {p e R : ℝ} (hc : 0 < c) (hp : 0 ≤ p) (hR : 0 < R) (hrR : r ≤ R) (he : e ≤ R^2)
    (h1 : c*p^2 ≤ 2*A*(2*r^2 + r*p) + 2*e) : p ≤ (1 + 6*(A+1)/c)*R := by
  clear h T hf hN hε
  by_contra! h2
  set D := 1 + 6*(A+1)/c
  have hD : 1 ≤ D := by have : 0 ≤ 6*(A+1)/c := by positivity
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

/-- **An inner bin is short.** -/
theorem bin_le (hi : 1 ≤ i) (hi' : i+1 < m) :
    t (i+1) - t i ≤ 2*(1 + 6*(A+1)/c)*r := by
  obtain ⟨H', hd⟩ := one_stretch T h hf hN hA hr hε (by omega)
  have key (l : ℕ) (h1 : 0 < l) (h2 : l ≤ m-1) : σ * wall X σ (t l) + ε - 0 ≤ σ * S (t l) := by
    have := touch T H' h1 h2
    rw [hd] at this
    rw [this, mul_add, ← mul_assoc, h.sq]; linarith
  have h1 := half_bin T h hf hN hA hr hε (by omega : i < m) (key i hi (by omega))
    (key (i+1) (by omega) (by omega))
  have h2 := solve_half T h hf hN hA hr hε h.c0 (by linarith [T.lt i (by omega)]) hr le_rfl
    (sq_nonneg r) h1
  linarith

/-- **The first and the last bin.** R² stands for ε. -/
theorem end_le (hi : i < m) {R : ℝ} (hR : 0 < R) (hrR : r ≤ R) (hεR : ε = R^2) :
    t (i+1) - t i ≤ 2*(1 + 6*(A+1)/c)*R := by
  have hε0 : 0 ≤ ε := by rw [hεR]; positivity
  have key (l : ℕ) (h2 : l ≤ m) : σ * wall X σ (t l) + ε - ε ≤ σ * S (t l) := by
    rcases Nat.eq_zero_or_pos l with h1 | h1
    · rw [h1, T.zero]
      rcases h.sign with e | e <;> rw [e]
      · rw [wall_one, T.left.2]; linarith
      · rw [wall_neg, T.left.1]; linarith
    · by_cases h3 : l = m
      · rw [h3, T.one]
        rcases h.sign with e | e <;> rw [e]
        · rw [wall_one, T.right.2]; linarith
        · rw [wall_neg, T.right.1]; linarith
      · obtain ⟨H', hd⟩ := one_stretch T h hf hN hA hr hε (by omega)
        have := touch T H' h1 (by omega)
        rw [hd] at this
        rw [this, mul_add, ← mul_assoc, h.sq]; linarith
  have h1 := half_bin T h hf hN hA hr hε hi (key i hi.le) (key (i+1) hi)
  have h2 := solve_half T h hf hN hA hr hε h.c0 (by linarith [T.lt i hi]) hR hrR hεR.le h1
  linarith

end

end OracleCount.StringLines
