module

public import SquareRisk.Facts.Cut
public import SquareRisk.Facts.Point

/-! # Lemma 5: the sums above one point

`interval` collects Lemma 1 and the facts (F2) and (F3) for one interval around x. `step_sum` and
`false_sum` are Lemma 5. The roughness of f² at x is at most A³. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Facts
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk RoughRisk

variable {f : ℝ → ℝ} {c e A x l w : ℝ} {K m j : ℕ}

theorem lineErr_nonneg (h : 0 ≤ w) : 0 ≤ lineErr f l (l+w) :=
  Real.iInf_nonneg fun _ =>
    intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _

theorem lineErr_le (h : 0 ≤ w) (a b : ℝ) :
    lineErr f l (l+w) ≤ ∫ y in l..(l+w), (f y - a - b*y)^2 :=
  ciInf_le (f := fun c : ℝ × ℝ => ∫ y in l..(l+w), (f y - c.1 - c.2*y)^2)
    ⟨0, by rintro _ ⟨c, rfl⟩
           exact intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _⟩ (a, b)

/-- **Lemma 1, (F2) and (F3)**, where a is the mean of f. -/
theorem interval (h : Nice f) (hL : Leb (sq f) x) (hA : 0 < A) (hF : Flat (sq f) c e (A^3) x)
    (hw : 0 < w) (hc : c ≤ l) (he : l+w ≤ e) (hl : l ≤ x) (hr : x ≤ l+w) {a : ℝ}
    (ha : a = (∫ y in l..(l+w), f y)/w) : 0 ≤ a ∧ lineErr f l (l+w) ≤ A^3*w^2 ∧
      a^2 * lineErr f l (l+w) ≤ A^6*w^3 ∧ |a^2 - f x^2| ≤ 5*(A^3*w) := by
  have hlr : l < l+w := by linarith
  have ew : l+w-l = w := by ring
  have h1 := hF l (l+w) hc hlr he hl hr
  have h2 := avg_near h.two (by positivity) hF hL hc hlr he hl hr
  rw [ew] at h1 h2
  set S := avg (sq f) l (l+w)
  have hS : S*w = ∫ y in l..(l+w), sq f y := by
    simp only [S, avg]; rw [h.two.prim_sub, ew]; field_simp
  have hS0 : 0 ≤ S := by
    have : 0 ≤ S*w := by
      rw [hS]; exact intervalIntegral.integral_nonneg_of_forall hlr.le fun _ => sq_nonneg _
    exact nonneg_of_mul_nonneg_left this hw
  set s := √S
  have hs : s^2 = S := Real.sq_sqrt hS0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg S
  have hb : bias (sq f) l (l+w) = ∫ y in l..(l+w), (sq f y - S)^2 := rfl
  have i1 := h.two.sq_int S l (l+w)
  have i2 : IntervalIntegrable (fun y => |sq f y - S|) volume l (l+w) :=
    ((h.two.int l (l+w)).sub intervalIntegrable_const).abs
  set P := ∫ y in l..(l+w), (f y - s)^2
  have hP0 : 0 ≤ P := intervalIntegral.integral_nonneg_of_forall hlr.le fun _ => sq_nonneg _
  have e1 (y : ℝ) : sq f y - S = (f y - s)*(f y + s) := by rw [sq, ← hs]; ring
  have p1 : P ≤ A^3*w^2 := by
    have h3 : P ≤ ∫ y in l..(l+w), |sq f y - S| :=
      intervalIntegral.integral_mono_on hlr.le (h.one.sq_int s l (l+w)) i2 fun y _ => by
        have := h.nonneg y
        rw [e1, abs_mul, abs_of_nonneg (by linarith : 0 ≤ f y + s), ← sq_abs, pow_two]
        gcongr
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h4 := sq_int_le i2 (by simpa only [sq_abs] using i1) hlr
    simp only [sq_abs] at h4
    rw [← hb, ew] at h4
    refine h3.trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    nlinarith
  have p2 : S*P ≤ A^6*w^3 := by
    have h3 := intervalIntegral.integral_mono_on hlr.le ((h.one.sq_int s l (l+w)).const_mul S) i1
      fun y _ => by
        have := h.nonneg y
        rw [e1, mul_pow, ← hs, mul_comm]
        gcongr; linarith
    rw [intervalIntegral.integral_const_mul, ← hb] at h3
    refine (h3.trans h1).trans_eq (by ring)
  have hE0 := lineErr_nonneg (f := f) (l := l) hw.le
  have p3 : lineErr f l (l+w) ≤ bias f l (l+w) := by
    refine (lineErr_le hw.le ((prim f (l+w) - prim f l)/(l+w-l)) 0).trans_eq ?_
    simp only [zero_mul, sub_zero]; rfl
  have p4 : bias f l (l+w) ≤ P := h.one.bias_le hlr s
  have p5 : S*w = bias f l (l+w) + a^2*w := by
    have h3 := h.one.sq_dist hlr 0
    simp only [sub_zero, zero_mul] at h3
    rw [hS, ew, h.one.prim_sub] at *
    rw [show (fun y => sq f y) = fun y => f y^2 from rfl] at *
    rw [h3, ha]; field_simp
  have hB0 := bias_nonneg (f := f) hlr.le
  have q1 : a^2 ≤ S := le_of_mul_le_mul_right (by linarith) hw
  have q2 : S - a^2 ≤ A^3*w := le_of_mul_le_mul_right (by nlinarith) hw
  refine ⟨?_, (p3.trans p4).trans p1, ?_, ?_⟩
  · rw [ha]
    exact div_nonneg (intervalIntegral.integral_nonneg_of_forall hlr.le h.nonneg) hw.le
  · exact (mul_le_mul q1 (p3.trans p4) hE0 hS0).trans p2
  · have h3 := abs_le.mp h2
    change -_ ≤ S - f x^2 ∧ S - f x^2 ≤ _ at h3
    have : 0 ≤ A^3*w := by positivity
    exact abs_le.mpr ⟨by linarith [h3.1], by linarith [h3.2]⟩

/-! ### Dyadic intervals -/

theorem lo_lt (j : ℕ) (x : ℝ) : lo j x < x := by
  rw [lo, div_lt_iff₀ (by positivity)]
  linarith [Int.ceil_lt_add_one (2^j*x)]

theorem le_hi (j : ℕ) (x : ℝ) : x ≤ lo j x + (1/2)^j := by
  have : lo j x + (1/2)^j = ⌈2^j*x⌉/2^j := by rw [lo, one_div, inv_pow]; field_simp; ring
  rw [this, le_div_iff₀ (by positivity)]
  linarith [Int.le_ceil (2^j*x)]

theorem lo_nonneg (j : ℕ) (hx : 0 < x) : 0 ≤ lo j x := by
  have h1 : 0 < ⌈2^j*x⌉ := Int.ceil_pos.mpr (by positivity)
  have h2 : (1:ℝ) ≤ ⌈2^j*x⌉ := by exact_mod_cast h1
  exact div_nonneg (by linarith) (by positivity)

theorem hi_le (j : ℕ) (hx : x ≤ 1) : lo j x + (1/2)^j ≤ 1 := by
  have : lo j x + (1/2)^j = ⌈2^j*x⌉/2^j := by rw [lo, one_div, inv_pow]; field_simp; ring
  rw [this, div_le_one (by positivity)]
  have h1 : ⌈2^j*x⌉ ≤ 2^j := Int.ceil_le.mpr (by push_cast; nlinarith [pow_pos (two_pos (α := ℝ)) j])
  exact_mod_cast h1

/-! ### The units -/

theorem pow_third (m : ℕ) : ((m:ℝ)^(1/3:ℝ))^3 = m ∧ ((m:ℝ)^(1/3:ℝ))^2 = (m:ℝ)^(2/3:ℝ) ∧
    ((m:ℝ)^(1/3:ℝ))^4 = (m:ℝ)^(4/3:ℝ) := by
  have h (k : ℕ) : ((m:ℝ)^(1/3:ℝ))^k = (m:ℝ)^(k/3:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]; congr 1; ring
  refine ⟨?_, by rw [h]; norm_num, by rw [h]; norm_num⟩
  rw [h]; norm_num

theorem sqrt_two_sum {c : ℝ} (hc : 0 ≤ c) :
    ∑' j : ℕ, ENNReal.ofReal (two (c*√2^j)) ≤ ENNReal.ofReal 12 := by
  have h1 : (1.4:ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  refine (two_sum (by linarith) hc).trans (ENNReal.ofReal_le_ofReal ?_)
  have h2 : √2^2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem two_two_sum {c : ℝ} (hc : 0 ≤ c) :
    ∑' j : ℕ, ENNReal.ofReal (two (c*2^j)) ≤ ENNReal.ofReal 6 :=
  (two_sum (by norm_num) hc).trans_eq (by norm_num)

/-- The sum of both kinds of terms. -/
theorem both_sum {a b : ℝ} {t s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ∑' j : ℕ, ENNReal.ofReal (a*two (t*2^j) + b*two (s*√2^j)) ≤ ENNReal.ofReal (6*a + 12*b) := by
  have e (j : ℕ) : ENNReal.ofReal (a*two (t*2^j) + b*two (s*√2^j)) =
      ENNReal.ofReal a * ENNReal.ofReal (two (t*2^j)) +
        ENNReal.ofReal b * ENNReal.ofReal (two (s*√2^j)) := by
    have h1 := two_nonneg (by positivity : 0 ≤ t*2^j)
    have h2 := two_nonneg (by positivity : 0 ≤ s*√2^j)
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul ha,
      ENNReal.ofReal_mul hb]
  simp only [e]
  rw [_root_.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
    ENNReal.ofReal_add (by positivity) (by positivity), mul_comm 6 a, mul_comm 12 b,
    ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  gcongr
  · exact two_two_sum ht
  · exact sqrt_two_sum hs

end OracleCount.SquareRisk.Facts
