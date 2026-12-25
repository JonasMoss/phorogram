module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# The inequality for one bin in a critical tail

Lemma 4(b) of `oracle/notes/gap-critical-lean.md`, as a statement on real numbers (`Bin.step`). `fa`,
`fb`, `mf` are the values of the density at the two ends of a bin `[a,b)` and its mean, and `ga`, `gb`,
`mg` are those of `g = -(t f)'`. `H` is the height, and `m²`, `k²` are the energies at the two ends.
-/

noncomputable section
@[expose] public section
namespace TameBins.Last

/-- The numbers of one bin, with `ε = 1/20000`. -/
structure Bin (a b fa fb mf ga gb mg H m k : ℝ) : Prop where
  a_pos : 0 < a
  lt : a < b
  fb_pos : 0 < fb
  fb_le : fb ≤ mf
  le_fa : mf ≤ fa
  convex : 2 * mf ≤ fa + fb
  cube : mf ^ 3 ≤ 4096 * (fb ^ 2 * fa)
  mean : (b - a) * mg = a * fa - b * fb
  gb_nonneg : 0 ≤ gb
  gb_le : gb ≤ mg
  le_ga : mg ≤ ga
  ga_le : ga ≤ fa / 20000
  mg_le : mg ≤ mf / 20000
  bend : a * (ga - mg) + b * (mg - gb) ≤ (b - a) * mf / 20000
  H_pos : 0 < H
  m_pos : 0 < m
  k_pos : 0 < k
  left : m ^ 2 = H ^ 2 - 2 * H * mf + 2 * H * fa
  right : k ^ 2 = H ^ 2 - 2 * H * mf + 2 * H * fb

namespace Bin

variable {a b fa fb mf ga gb mg H m k : ℝ}

theorem k_le (h : Bin a b fa fb mf ga gb mg H m k) : k ≤ H :=
  le_of_sq_le_sq (by nlinarith [h.right, mul_nonneg h.H_pos.le (sub_nonneg.2 h.fb_le)]) h.H_pos.le

theorem le_m (h : Bin a b fa fb mf ga gb mg H m k) : H ≤ m :=
  le_of_sq_le_sq (by nlinarith [h.left, mul_nonneg h.H_pos.le (sub_nonneg.2 h.le_fa)]) h.m_pos.le

/-- `H f̄ ≤ 256 W`. -/
theorem mean_le (h : Bin a b fa fb mf ga gb mg H m k) :
    H * mf ≤ 256 * (k ^ 2 + H * fb + H * (fa * fb / m)) := by
  have hH := h.H_pos
  have hm := h.m_pos
  have hfb := h.fb_pos
  have hmf : 0 < mf := hfb.trans_le h.fb_le
  have hfa : 0 < fa := hmf.trans_le h.le_fa
  have hr : 0 < fa * fb / m := by positivity
  rcases le_or_gt (4 * mf) H with h1 | h1
  · have : H * mf ≤ k ^ 2 := by
      rw [h.right]; nlinarith [mul_nonneg hH.le (sub_nonneg.2 h1), mul_pos hH hfb]
    nlinarith [mul_pos hH hfb, mul_pos hH hr, sq_nonneg k, mul_pos hH hmf]
  · have h2 : m ^ 2 ≤ 16 * (mf * fa) := by
      rw [h.left]
      nlinarith [mul_nonneg hH.le (sub_nonneg.2 h1.le), mul_nonneg hfa.le (sub_nonneg.2 h1.le),
        mul_nonneg hH.le (sub_nonneg.2 h.le_fa)]
    -- `f̄ m ≤ 256 fa fb`
    have h3 : (mf * m) ^ 2 ≤ (256 * (fa * fb)) ^ 2 := by
      calc (mf * m) ^ 2 = mf ^ 2 * m ^ 2 := by ring
        _ ≤ mf ^ 2 * (16 * (mf * fa)) := by gcongr
        _ = 16 * fa * mf ^ 3 := by ring
        _ ≤ 16 * fa * (4096 * (fb ^ 2 * fa)) := by gcongr; exact h.cube
        _ = _ := by ring
    have h4 : mf ≤ 256 * (fa * fb / m) := by
      rw [← mul_div_assoc, le_div_iff₀ hm]
      exact le_of_sq_le_sq h3 (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h4 hH.le, sq_nonneg k, mul_pos hH hfb]

/-- The main term is at least `W/32`. -/
theorem main_ge (h : Bin a b fa fb mf ga gb mg H m k) :
    (k ^ 2 + H * fb + H * (fa * fb / m)) / 32 ≤
      15 / 256 * k ^ 2 - H * fb / 8 + H * (fa * fb / m) / 2 := by
  have hH := h.H_pos
  have hm := h.m_pos
  have hfb := h.fb_pos
  have h1 := h.k_le
  have h2 := h.le_m
  have hk := h.k_pos
  have hfa : 2 * H * fa = 2 * H * fb + m ^ 2 - k ^ 2 := by rw [h.left, h.right]; ring
  set θ := k / m
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := (div_le_one hm).2 (h1.trans h2)
  have hkθ : k = θ * m := by simp only [θ]; field_simp
  have e : H * (fa * fb / m) = H / m * fb ^ 2 + fb * (m - θ * k) / 2 := by
    simp only [θ]; field_simp; linear_combination hfa
  have h3 : θ * fb ^ 2 ≤ H / m * fb ^ 2 := by simp only [θ]; gcongr
  have h4 : 0 ≤ 7 / 256 * k ^ 2 + 3 / 8 * θ * fb ^ 2 - 3 / 16 * θ * k * fb := by
    nlinarith [sq_nonneg (k - 24 / 7 * θ * fb), mul_nonneg hθ0.le (sub_nonneg.2 hθ1), sq_nonneg fb,
      mul_nonneg (mul_nonneg hθ0.le (sub_nonneg.2 hθ1)) (sq_nonneg fb)]
  have h5 : 0 ≤ H * (fa * fb / m) := by
    have : 0 < fa := hfb.trans_le (h.fb_le.trans h.le_fa)
    positivity
  have h6 : 0 ≤ fb * (m - H) := mul_nonneg hfb.le (sub_nonneg.2 h2)
  nlinarith

/-- The difference of both sides, for the terms that are left. -/
theorem gap_nonneg (h : Bin a b fa fb mf ga gb mg H m k) :
    k ^ 2 / 256 + fa * fb * (k * m / (m ^ 2 + k ^ 2)) + (k ^ 2 + 2 * H * fb) / 320000 +
      mg * m + H * (fa * fb / m) / 10000 ≤
    k ^ 2 / 16 - H * fb / 8 + mg * (m - H / 8) + 2 * H / (m + k) * (fa * fb) - H * mf / 10000 := by
  have hH := h.H_pos
  have hm := h.m_pos
  have hk := h.k_pos
  have hfb := h.fb_pos
  have hfa : 0 < fa := hfb.trans_le (h.fb_le.trans h.le_fa)
  have k1 := h.k_le
  have k2 := h.le_m
  have g1 := h.main_ge
  have g2 := h.mean_le
  have hS0 : 0 < m ^ 2 + k ^ 2 := by positivity
  have g3 : H * (fa * fb / m) / 2 ≤
      2 * H / (m + k) * (fa * fb) - fa * fb * (k * m / (m ^ 2 + k ^ 2)) := by
    have s2 : H / (2 * m) + H * m / (m ^ 2 + k ^ 2) ≤ 2 * H / (m + k) := by
      rw [div_add_div _ _ (by positivity) hS0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ H * (m - k) ^ 3 := mul_nonneg hH.le (pow_nonneg (by linarith) 3)
      linarith
    have s3 : k * m / (m ^ 2 + k ^ 2) ≤ H * m / (m ^ 2 + k ^ 2) := by gcongr
    have s4 := mul_le_mul_of_nonneg_left (by linarith : H / (2 * m) ≤
      2 * H / (m + k) - k * m / (m ^ 2 + k ^ 2)) (by positivity : 0 ≤ fa * fb)
    have s5 : fa * fb * (H / (2 * m)) = H * (fa * fb / m) / 2 := by field_simp
    linarith
  have g4 : H * mg ≤ H * mf / 20000 := by
    have := mul_le_mul_of_nonneg_left h.mg_le hH.le
    linarith
  have g5 : 0 < H * (fa * fb / m) := by positivity
  have g6 := mul_pos hH hfb
  have g7 := pow_pos hk 2
  linarith

/-- The right side. -/
theorem prod_le (h : Bin a b fa fb mf ga gb mg H m k) :
    (k ^ 2 / 16 - fb * k - 2 * H * (mg - gb)) * (m ^ 2 / 16 - fa * m + 2 * H * (ga - mg)) ≤
      (m ^ 2 + k ^ 2) * (k ^ 2 / 256 + fa * fb * (k * m / (m ^ 2 + k ^ 2)) +
        (k ^ 2 + 2 * H * fb) / 320000 + mg * m + H * (fa * fb / m) / 10000) := by
  have hH := h.H_pos
  have hm := h.m_pos
  have hk := h.k_pos
  have hfb := h.fb_pos
  have hfa : 0 < fa := hfb.trans_le (h.fb_le.trans h.le_fa)
  have hG1' : ga - mg ≤ fa / 20000 := by linarith [h.ga_le, h.gb_nonneg.trans h.gb_le]
  have hG2' : mg - gb ≤ mg := by linarith [h.gb_nonneg]
  have hG2'' : mg - gb ≤ fa / 20000 := by linarith [h.mg_le, h.le_fa]
  have hG1 : 0 ≤ ga - mg := sub_nonneg.2 h.le_ga
  have hG2 : 0 ≤ mg - gb := sub_nonneg.2 h.gb_le
  have hS0 : 0 < m ^ 2 + k ^ 2 := by positivity
  have hD : m ^ 2 - k ^ 2 = 2 * H * (fa - fb) := by rw [h.left, h.right]; ring
  have e1 : 2 * H * fa ≤ m ^ 2 + k ^ 2 + 2 * H * fb := by linarith [sq_nonneg k]
  have hkS : k ^ 2 ≤ m ^ 2 + k ^ 2 := by linarith [sq_nonneg m]
  have hmS : m ^ 2 ≤ m ^ 2 + k ^ 2 := by linarith [sq_nonneg k]
  have hrm : fa * fb / m * m = fa * fb := by field_simp
  have hr0 : 0 < fa * fb / m := by positivity
  have hc : (m ^ 2 + k ^ 2) * (fa * fb * (k * m / (m ^ 2 + k ^ 2))) = fa * fb * (k * m) := by
    field_simp
  generalize fa * fb / m = r at *
  generalize fa * fb * (k * m / (m ^ 2 + k ^ 2)) = z at *
  generalize ga - mg = G1 at *
  generalize mg - gb = G2 at *
  have t1 : k ^ 2 / 16 * (m ^ 2 / 16) ≤ (m ^ 2 + k ^ 2) * (k ^ 2 / 256) := by
    have := mul_le_mul_of_nonneg_right hmS (by positivity : 0 ≤ k ^ 2 / 256)
    linarith
  have t2 : k ^ 2 / 16 * (2 * H * G1) ≤
      (m ^ 2 + k ^ 2) * ((k ^ 2 + 2 * H * fb) / 320000) := by
    have s1 := mul_le_mul_of_nonneg_right hkS (by positivity : 0 ≤ 2 * H * fb)
    calc k ^ 2 / 16 * (2 * H * G1) ≤ k ^ 2 / 16 * (2 * H * (fa / 20000)) := by gcongr
      _ = k ^ 2 * (2 * H * fa) / 320000 := by ring
      _ ≤ k ^ 2 * (m ^ 2 + k ^ 2 + 2 * H * fb) / 320000 := by gcongr
      _ ≤ _ := by linarith
  have t3 : 2 * H * G2 * (fa * m) ≤
      (m ^ 2 + k ^ 2) * (mg * m) + (m ^ 2 + k ^ 2) * (H * r / 10000) := by
    have s1 : G2 * m * (2 * H * fa) ≤ G2 * m * (m ^ 2 + k ^ 2 + 2 * H * fb) := by gcongr
    have s2 : G2 * m * (m ^ 2 + k ^ 2) ≤ mg * m * (m ^ 2 + k ^ 2) := by gcongr
    have s3 : G2 * m * (2 * H * fb) ≤ (m ^ 2 + k ^ 2) * (H * r / 10000) := by
      calc _ ≤ fa / 20000 * m * (2 * H * fb) := by gcongr
        _ = m ^ 2 * (H * r / 10000) := by linear_combination -(m * H / 10000) * hrm
        _ ≤ _ := by gcongr
    linarith
  have t4 : 0 ≤ k ^ 2 / 16 * (fa * m) := by positivity
  have t5 : 0 ≤ fb * k * (m ^ 2 / 16) := by positivity
  have t6 : 0 ≤ fb * k * (2 * H * G1) := by positivity
  have t7 : 0 ≤ 2 * H * G2 * (m ^ 2 / 16) := by positivity
  have t8 : 0 ≤ 2 * H * G2 * (2 * H * G1) := by positivity
  linarith

/-- The left side. -/
theorem diff_ge (h : Bin a b fa fb mf ga gb mg H m k) :
    (b - a) * (k ^ 2 / 16 - H * fb / 8 + mg * (m - H / 8) + 2 * H / (m + k) * (fa * fb) -
        H * mf / 10000) ≤ b * (k ^ 2 / 16 - fb * k - 2 * H * (mg - gb)) -
      a * (m ^ 2 / 16 - fa * m + 2 * H * (ga - mg)) := by
  have hH := h.H_pos
  have hm := h.m_pos
  have hk := h.k_pos
  have hfb := h.fb_pos
  have hba : 0 < b - a := sub_pos.2 h.lt
  have hmg : 0 ≤ mg := h.gb_nonneg.trans h.gb_le
  have hD : m ^ 2 - k ^ 2 = 2 * H * (fa - fb) := by rw [h.left, h.right]; ring
  have haD : a * (fa - fb) = (b - a) * (fb + mg) := by linear_combination -h.mean
  have hbD : b * (fa - fb) = (b - a) * (fa + mg) := by linear_combination -h.mean
  have hmk : 0 < m + k := by positivity
  have ht0 : 0 < 2 * H / (m + k) := by positivity
  have htk : 2 * H / (m + k) * (m + k) = 2 * H := by field_simp
  generalize 2 * H / (m + k) = t at *
  have emk : m - k = t * (fa - fb) :=
    mul_right_cancel₀ hmk.ne' (by linear_combination hD - (fa - fb) * htk)
  have e1 : b * k ^ 2 - a * m ^ 2 = (b - a) * (k ^ 2 - 2 * H * (fb + mg)) := by
    linear_combination -a * hD - 2 * H * haD
  have e2 : a * fa * m - b * fb * k = (b - a) * mg * m + (b - a) * (t * (fa * fb)) +
      (b - a) * (t * fb * mg) := by
    linear_combination -m * h.mean + b * fb * emk + t * fb * hbD
  have e4 : 0 ≤ (b - a) * (t * fb * mg) := by positivity
  have e5 := mul_le_mul_of_nonneg_left h.bend (by positivity : 0 ≤ 2 * H)
  linarith

/-- **One bin.** With `P = Φ(b) - 2 H b Γ₂`, `Q = Φ(a) + 2 H a Γ₁`, `q = ab/(b-a)`, `S = m² + k²`. -/
theorem step (h : Bin a b fa fb mf ga gb mg H m k) {P Q q : ℝ}
    (hq : q * (b - a) = a * b)
    (hP : P = b * (k ^ 2 / 16 - fb * k - 2 * H * (mg - gb)))
    (hQ : Q = a * (m ^ 2 / 16 - fa * m + 2 * H * (ga - mg))) :
    0 < q * (m ^ 2 + k ^ 2) + P ∧ P * Q ≤ q * (m ^ 2 + k ^ 2) * (P - Q) := by
  have hH := h.H_pos
  have hm := h.m_pos
  have hk := h.k_pos
  have hfb := h.fb_pos
  have ha := h.a_pos
  have hba : 0 < b - a := sub_pos.2 h.lt
  have hb : 0 < b := ha.trans h.lt
  have k1 := h.k_le
  have hq0 : 0 < q := by
    by_contra! hc
    nlinarith [mul_pos ha hb]
  constructor
  · -- `q S = 2 q k² + 2 H b (fb + mg)`
    have hD : m ^ 2 - k ^ 2 = 2 * H * (fa - fb) := by rw [h.left, h.right]; ring
    have haD : a * (fa - fb) = (b - a) * (fb + mg) := by linear_combination -h.mean
    have e : q * (m ^ 2 + k ^ 2) = 2 * q * k ^ 2 + 2 * H * (b * (fb + mg)) :=
      mul_left_cancel₀ hba.ne' (by
        linear_combination a * b * hD + (m ^ 2 - k ^ 2) * hq + 2 * H * b * haD)
    rw [e, hP]
    have h1 : 0 < b * fb * (2 * H - k) := by
      have : 0 < 2 * H - k := by linarith
      positivity
    have h2 : 0 ≤ H * (b * gb) := by have := h.gb_nonneg; positivity
    have h3 : 0 < q * k ^ 2 := by positivity
    have h4 : 0 < b * k ^ 2 := by positivity
    linarith
  · have e1 := h.prod_le
    have e2 := h.gap_nonneg
    have e3 := h.diff_ge
    rw [← hP, ← hQ] at e3
    have e4 := e1.trans (mul_le_mul_of_nonneg_left e2 (by positivity))
    have e5 := mul_le_mul_of_nonneg_left e4 (by positivity : 0 ≤ a * b)
    have e6 := mul_le_mul_of_nonneg_left e3 (by positivity : 0 ≤ q * (m ^ 2 + k ^ 2))
    have e7 : P * Q = a * b * ((k ^ 2 / 16 - fb * k - 2 * H * (mg - gb)) *
        (m ^ 2 / 16 - fa * m + 2 * H * (ga - mg))) := by rw [hP, hQ]; ring
    rw [e7]
    refine e5.trans (le_trans (le_of_eq ?_) e6)
    generalize k ^ 2 / 16 - H * fb / 8 + mg * (m - H / 8) + 2 * H / (m + k) * (fa * fb) -
      H * mf / 10000 = L
    linear_combination -(m ^ 2 + k ^ 2) * L * hq

end Bin
end TameBins.Last
