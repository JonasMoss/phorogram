module

public import TautString.Tube
public import TautString.NoiseDefs

/-! # The error of the slope: one case

Lemmas 2 and 3 of section 3 of the paper proof, for a fixed sample, for the upper error of the slope
on an interval where f is nonincreasing. The other three cases follow by the reflections S ↦ -S
and x ↦ 1-x, since both `Comp` and `Noisy` are closed under them. See `Slope.lean`.

* `Comp L U S ε v a b`: [a,b] is a component of {s ≥ v}. This is all that the proof uses of S.
* `Noisy L U f E ε h O Q R`: E bounds the error of all intervals. R is the bound of inequality (1)
  and Q is the bound R_h for intervals of length at least h. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString

variable {m j : ℕ} {ε h v a b p q x y z d d' c : ℝ} {L U S f O Q R : ℝ → ℝ} {E : ℝ → ℝ → ℝ}
  {t w : ℕ → ℝ}

/-- The path S is between the walls, all its chords in [a,b] have slope at least v, a is 0 or a
point on the upper wall, and b is 1 or a point on the lower wall. -/
structure Comp (L U S : ℝ → ℝ) (ε v a b : ℝ) : Prop where
  nonneg : 0 ≤ a
  lt : a < b
  le_one : b ≤ 1
  left : S 0 = L 0 ∧ S 0 = U 0
  right : S 1 = L 1 ∧ S 1 = U 1
  low : ∀ x ∈ Icc (0:ℝ) 1, L x - ε ≤ S x
  high : ∀ x ∈ Icc (0:ℝ) 1, S x ≤ U x + ε
  start : a = 0 ∨ 0 < a ∧ S a = U a + ε
  stop : b = 1 ∨ b < 1 ∧ S b = L b - ε
  chord : ∀ y z, a ≤ y → y ≤ z → z ≤ b → v * (z-y) ≤ S z - S y

/-- Every bin lies in the component of {s ≥ s(x)} of its points x. -/
theorem Taut.comp (h : Taut L U S ε m t w) (hj : j < m) :
    ∃ a b, Comp L U S ε (w j) a b ∧ a ≤ t j ∧ t (j+1) ≤ b := by
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6⟩ := h.component hj
  refine ⟨t a, t b, ⟨(h.mem a (by omega)).1, h.strict (by omega) (by omega), (h.mem b h3).2, h.left,
    h.right, h.low, h.high, ?_, ?_, fun y z hy hyz hz => h.chord h3 h4 hy hyz hz⟩, h.mono h1,
    h.mono h2⟩
  · rcases h5 with rfl | h5
    · exact .inl h.zero
    · exact .inr ⟨h.zero ▸ h.strict h5.1 (by omega), h5.2.2⟩
  · rcases h6 with rfl | h6
    · exact .inl h.one
    · exact .inr ⟨h.one ▸ h.strict h6.1 h6.1, h6.2.2⟩

theorem Comp.flip (h : Comp L U S ε v a b) : Comp (fun x => -U (1-x)) (fun x => -L (1-x))
    (fun x => -S (1-x)) ε v (1-b) (1-a) where
  nonneg := by linarith [h.le_one]
  lt := by linarith [h.lt]
  le_one := by linarith [h.nonneg]
  left := by simp [← h.right.1, ← h.right.2]
  right := by simp [← h.left.1, ← h.left.2]
  low x hx := by linarith [h.high (1-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
  high x hx := by linarith [h.low (1-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
  start := by
    rcases h.stop with h1 | h1
    · exact .inl (by linarith)
    · exact .inr ⟨by linarith, by rw [sub_sub_cancel, h1.2]; ring⟩
  stop := by
    rcases h.start with h1 | h1
    · exact .inl (by linarith)
    · exact .inr ⟨by linarith, by rw [sub_sub_cancel, h1.2]; ring⟩
  chord y z hy hyz hz := by
    have := h.chord (1-z) (1-y) (by linarith) (by linarith) (by linarith)
    linarith

/-- Bounds for the errors of L and U as estimates of the integral of f, and for f. -/
structure Noisy (L U f : ℝ → ℝ) (E : ℝ → ℝ → ℝ) (ε h : ℝ) (O Q R : ℝ → ℝ) : Prop where
  int : IntervalIntegrable f volume 0 1
  osc : ∀ x ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, |s-x| ≤ h → |f s - f x| ≤ O x
  LL : ∀ y z, 0 ≤ y → y ≤ z → z ≤ 1 → |L z - L y - ∫ s in y..z, f s| ≤ E y z
  UU : ∀ y z, 0 ≤ y → y ≤ z → z ≤ 1 → |U z - U y - ∫ s in y..z, f s| ≤ E y z
  LU : ∀ y z, 0 ≤ y → y ≤ z → z ≤ 1 → |L z - U y - ∫ s in y..z, f s| ≤ E y z
  UL : ∀ y z, 0 ≤ y → y ≤ z → z ≤ 1 → |U z - L y - ∫ s in y..z, f s| ≤ E y z
  near : ∀ y x z, 0 ≤ y → y ≤ x → x ≤ z → z ≤ 1 → y < z → E y z - ε ≤ R x * (z-y)
  far : ∀ y x z, 0 ≤ y → y ≤ x → x ≤ z → z ≤ 1 → h ≤ z-y → E y z ≤ Q x * (z-y)
  R_nonneg : ∀ x, 0 ≤ R x
  Q_nonneg : ∀ x, 0 ≤ Q x

theorem Noisy.neg (hN : Noisy L U f E ε h O Q R) :
    Noisy (fun x => -U x) (fun x => -L x) (fun x => -f x) E ε h O Q R where
  int := hN.int.neg
  osc x hx s hs h1 := by rw [neg_sub_neg, abs_sub_comm]; exact hN.osc x hx s hs h1
  LL y z h1 h2 h3 := by
    rw [intervalIntegral.integral_neg, ← abs_neg]; convert hN.UU y z h1 h2 h3 using 2; ring
  UU y z h1 h2 h3 := by
    rw [intervalIntegral.integral_neg, ← abs_neg]; convert hN.LL y z h1 h2 h3 using 2; ring
  LU y z h1 h2 h3 := by
    rw [intervalIntegral.integral_neg, ← abs_neg]; convert hN.UL y z h1 h2 h3 using 2; ring
  UL y z h1 h2 h3 := by
    rw [intervalIntegral.integral_neg, ← abs_neg]; convert hN.LU y z h1 h2 h3 using 2; ring
  near := hN.near
  far := hN.far
  R_nonneg := hN.R_nonneg
  Q_nonneg := hN.Q_nonneg

theorem Noisy.flip (hN : Noisy L U f E ε h O Q R) :
    Noisy (fun x => -U (1-x)) (fun x => -L (1-x)) (fun x => f (1-x)) (fun y z => E (1-z) (1-y)) ε h
      (fun x => O (1-x)) (fun x => Q (1-x)) (fun x => R (1-x)) where
  int := by simpa using! (hN.int.comp_sub_left 1).symm
  osc x hx s hs h1 := hN.osc _ ⟨by linarith [hx.2], by linarith [hx.1]⟩ _
    ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by
      rw [show 1-s-(1-x) = -(s-x) by ring, abs_neg]; exact h1)
  LL y z h1 h2 h3 := by
    rw [intervalIntegral.integral_comp_sub_left (fun s => f s) 1]
    convert hN.UU (1-z) (1-y) (by linarith) (by linarith) (by linarith) using 2; ring
  UU y z h1 h2 h3 := by
    rw [intervalIntegral.integral_comp_sub_left (fun s => f s) 1]
    convert hN.LL (1-z) (1-y) (by linarith) (by linarith) (by linarith) using 2; ring
  LU y z h1 h2 h3 := by
    rw [intervalIntegral.integral_comp_sub_left (fun s => f s) 1]
    convert hN.LU (1-z) (1-y) (by linarith) (by linarith) (by linarith) using 2; ring
  UL y z h1 h2 h3 := by
    rw [intervalIntegral.integral_comp_sub_left (fun s => f s) 1]
    convert hN.UL (1-z) (1-y) (by linarith) (by linarith) (by linarith) using 2; ring
  near y x z h1 h2 h3 h4 h5 := by
    have := hN.near (1-z) (1-x) (1-y) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
    rwa [show 1-y-(1-z) = z-y by ring] at this
  far y x z h1 h2 h3 h4 h5 := by
    have := hN.far (1-z) (1-x) (1-y) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
    rwa [show 1-y-(1-z) = z-y by ring] at this
  R_nonneg x := hN.R_nonneg _
  Q_nonneg x := hN.Q_nonneg _

section
variable (hc : Comp L U S ε v a b) (hN : Noisy L U f E ε h O Q R)
include hN

theorem Noisy.int_on (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ 1) : IntervalIntegrable f volume y z :=
  hN.int.mono_set (by rw [uIcc_of_le hyz, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hy hz)

theorem Noisy.O_nonneg (hh : 0 ≤ h) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ O x :=
  (abs_nonneg _).trans (hN.osc x hx x hx (by simpa using hh))

/-- An upper bound for f bounds its integral. -/
theorem Noisy.int_le (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ 1) (hf : ∀ s ∈ Icc y z, f s ≤ c) :
    ∫ s in y..z, f s ≤ c * (z-y) := by
  have := intervalIntegral.integral_mono_on hyz (hN.int_on hy hyz hz) intervalIntegrable_const hf
  simpa [mul_comm] using this

include hc

/-- Inequality (2) from a to a point z on the lower wall. -/
theorem Comp.from_start (hz : a < z) (hzb : z ≤ b) (hS : S z ≤ L z - ε ∨ z = 1) (hε : 0 ≤ ε)
    (h1 : 0 < a ∨ S z ≤ L z - ε) : v * (z-a) ≤ (∫ s in a..z, f s) + E a z - ε := by
  have h2 := hc.chord a z le_rfl hz.le hzb
  have hz1 := hzb.trans hc.le_one
  have h3 := (abs_le.mp (hN.LU a z hc.nonneg hz.le hz1)).2
  have h4 := (abs_le.mp (hN.LL a z hc.nonneg hz.le hz1)).2
  have h5 : S z ≤ L z := by
    rcases hS with h5 | rfl
    · linarith
    · exact hc.right.1.le
  rcases hc.start with h6 | ⟨h6, h7⟩
  · rcases h1 with h1 | h1
    · linarith
    · subst h6; linarith [hc.left.1]
  · linarith

/-- **Lemma 2 (a).** Let x be in the component of {s ≥ v} and in an interval [p,q] on which f is
nonincreasing. Let the component end inside (0,1) before q, or let f fall by enough after x. Then
v - f(x) is at most the oscillation of f plus the noise. -/
theorem plain_bound (hε : 0 < ε) (hh : 0 < h) (hx : x ∈ Icc a b) (hxp : p ≤ x) (hxq : x ≤ q)
    (hq : q ≤ 1) (hf : AntitoneOn f (Icc p q))
    (hplain : (b ≤ q ∧ b < 1) ∨ 3*ε ≤ ∫ s in x..q, (f x - f s)) : v ≤ f x + O x + Q x + R x := by
  have hR := hN.R_nonneg x
  have hQ := hN.Q_nonneg x
  have hx0 : 0 ≤ x := hc.nonneg.trans hx.1
  have hx1 : x ≤ 1 := hx.2.trans hc.le_one
  have hO0 : 0 ≤ O x := hN.O_nonneg hh.le ⟨hx0, hx1⟩
  have hO (s) (hs : s ∈ Icc (0:ℝ) 1) (h1 : |s-x| ≤ h) : f s ≤ f x + O x := by
    linarith [(abs_le.mp (hN.osc x ⟨hx0, hx1⟩ s hs h1)).2]
  let y := max a (x-h)
  have hya : a ≤ y := le_max_left _ _
  have hyx : y ≤ x := max_le hx.1 (by linarith)
  have hy0 : 0 ≤ y := hc.nonneg.trans hya
  have hf1 : ∀ s ∈ Icc y x, f s ≤ f x + O x := fun s hs => hO s ⟨hy0.trans hs.1, hs.2.trans hx1⟩ (by
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, le_max_right a (x-h)])
  -- the bound follows from an inequality for the integral from y to z
  have key (z : ℝ) (hyz : y < z) (h1 : v * (z-y) ≤ (f x + O x) * (z-y) + Q x * (z-y) ∨
      v * (z-y) ≤ (f x + O x) * (z-y) + R x * (z-y)) : v ≤ f x + O x + Q x + R x := by
    have hp := sub_pos.mpr hyz
    refine le_of_mul_le_mul_right ?_ hp
    rcases h1 with h1 | h1 <;> nlinarith [mul_nonneg hR hp.le, mul_nonneg hQ hp.le]
  by_cases hb : b ≤ q ∧ b < 1
  · have hS := (hc.stop.resolve_left hb.2.ne).2
    have hyb : y < b := max_lt hc.lt (by linarith [hx.2])
    have hint : ∫ s in y..b, f s ≤ (f x + O x) * (b-y) := hN.int_le hy0 hyb.le hc.le_one fun s hs => by
      rcases le_total s x with h1 | h1
      · exact hf1 s ⟨hs.1, h1⟩
      · linarith [hf ⟨hxp, hxq⟩ ⟨hxp.trans h1, hs.2.trans hb.1⟩ h1]
    refine key b hyb ?_
    rcases le_total (x-h) a with h1 | h1
    · have hyA : y = a := max_eq_left h1
      right
      have h2 := hc.from_start hN hc.lt le_rfl (.inl hS.le) hε.le (.inr hS.le)
      have h3 := hN.near a x b hc.nonneg hx.1 hx.2 hc.le_one hc.lt
      rw [hyA] at hint ⊢
      linarith
    · have hyA : y = x-h := max_eq_right h1
      left
      have h2 := hc.chord y b hya hyb.le le_rfl
      have h3 := (abs_le.mp (hN.LL y b hy0 hyb.le hc.le_one)).2
      have h4 := hc.low y ⟨hy0, hyx.trans hx1⟩
      have h5 := hN.far y x b hy0 hyx hx.2 hc.le_one (by linarith [hx.2])
      linarith
  · have hqb : q ≤ b := by
      by_contra! h1; exact hb ⟨h1.le, h1.trans_le hq⟩
    have hD := hplain.resolve_left hb
    have hxq' : x < q := lt_of_le_of_ne hxq fun h1 => by
      rw [h1, intervalIntegral.integral_same] at hD; linarith
    have hyq := hyx.trans_lt hxq'
    have hint : ∫ s in y..q, f s ≤ (f x + O x) * (q-y) - 3*ε := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hN.int_on hy0 hyx hx1)
        (hN.int_on hx0 hxq hq)]
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hN.int_on hx0 hxq hq),
        intervalIntegral.integral_const, smul_eq_mul] at hD
      have h1 := hN.int_le hy0 hyx hx1 hf1
      nlinarith [mul_nonneg hO0 (sub_nonneg.mpr hxq)]
    refine key q hyq (.inr ?_)
    have h2 := hc.chord y q hya hyq.le hqb
    have h3 := hN.near y x q hy0 hyx hxq hq hyq
    have h4 := hc.high q ⟨hx0.trans hxq, hq⟩
    have h5 := hc.low y ⟨hy0, hyx.trans hx1⟩
    have h6 := (abs_le.mp (hN.UL y q hy0 hyq.le hq)).2
    linarith

/-- **Lemma 2 (b).** If the component goes on beyond the end q of the interval, then
(v - f(x)) (q-x) is at most 2ε plus the error of [x,q]. -/
theorem zone_bound (hx : x ∈ Icc a b) (hxp : p ≤ x) (hxq : x ≤ q) (hqb : q ≤ b)
    (hf : AntitoneOn f (Icc p q)) : (v - f x) * (q-x) ≤ 2*ε + E x q := by
  have hx0 : 0 ≤ x := hc.nonneg.trans hx.1
  have hq := hqb.trans hc.le_one
  have h2 := hc.chord x q hx.1 hxq hqb
  have h4 := hc.high q ⟨hx0.trans hxq, hq⟩
  have h5 := hc.low x ⟨hx0, hxq.trans hq⟩
  have h6 := (abs_le.mp (hN.UL x q hx0 hxq hq)).2
  have h7 := hN.int_le hx0 hxq hq fun s hs => hf ⟨hxp, hxq⟩ ⟨hxp.trans hs.1, hs.2⟩ hs.1
  nlinarith

/-- **The middle case of Lemma 3.** A component that begins inside (0,1) and ends at b, on which f
is at most c: then v ≤ c + R(x). It is enough that one end of the component is inside (0,1). -/
theorem inner_bound (hε : 0 ≤ ε) (hx : x ∈ Icc a b) (hf : ∀ s ∈ Icc a b, f s ≤ c)
    (h1 : 0 < a ∨ b < 1) : v ≤ c + R x := by
  have h2 := hN.int_le hc.nonneg hc.lt.le hc.le_one hf
  have h3 := hN.near a x b hc.nonneg hx.1 hx.2 hc.le_one hc.lt
  have h4 := hc.from_start hN hc.lt le_rfl (hc.stop.symm.imp (fun h => h.2.le) id) hε
    (h1.imp_right fun h => (hc.stop.resolve_left h.ne).2.le)
  refine le_of_mul_le_mul_right ?_ (sub_pos.mpr hc.lt)
  linarith

end

end OracleCount.TautString
