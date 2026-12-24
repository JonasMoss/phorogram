module

public import StringSlope.Fit
import Mathlib.Tactic

/-! # The string in a stretch and in a piece

`support`: in a stretch the string is on one side of its lines. `shape`: so its fitted slope has the
sign of the stretch, and f' cannot have the other sign on average (`sign_trend`). On an interval in
one piece the string is linear, so the fitted slope of the density is small (`flat_trend`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.StringSlope
open GeneralPilot TautString

variable {n m a b i j : ℕ} {X : Fin n → ℝ} {f S : ℝ → ℝ} {t w : ℕ → ℝ} {ε g u v x y : ℝ}

/-- Each point is in a piece. -/
theorem exists_piece (h1 : a ≤ b)
    (hx : x ∈ Icc (t a) (t (b+1))) : ∃ i, a ≤ i ∧ i ≤ b ∧ x ∈ Icc (t i) (t (i+1)) := by
  classical
  let P (i : ℕ) : Prop := a ≤ i ∧ t i ≤ x
  let i := Nat.findGreatest P b
  have hi : P i := Nat.findGreatest_spec h1 ⟨le_rfl, hx.1⟩
  have hib : i ≤ b := Nat.findGreatest_le _
  refine ⟨i, hi.1, hib, hi.2, ?_⟩
  by_contra! h
  rcases hib.eq_or_lt with h3 | h3
  · rw [h3] at h; linarith [hx.2]
  · exact Nat.findGreatest_is_greatest (show i < i+1 by omega) (by omega) ⟨by omega, h.le⟩

section
variable (T : Taut (upCdf X) (loCdf X) S ε m t w) (H : Stretch m w a b)
include T H

theorem dir_mono_le (h1 : a ≤ i) (h2 : i ≤ j) (h3 : j ≤ b) : dir w a * w i ≤ dir w a * w j := by
  rcases h2.eq_or_lt with rfl | h2
  · rfl
  · exact (dir_mono T H h1 h2 h3).le

theorem support_right (h1 : a ≤ i) (h2 : i ≤ j) (h3 : j ≤ b) :
    ∀ y ∈ Icc (t j) (t (j+1)), 0 ≤ dir w a * (S y - S (t i) - w i * (y - t i)) := by
  have hm := H.lt_m
  induction j, h2 using Nat.le_induction with
  | base =>
    intro y hy
    rw [T.lin i (by omega) y hy]
    apply le_of_eq; ring
  | succ j h2 ih =>
    intro y hy
    have h4 := ih (by omega) (t (j+1)) ⟨(T.lt j (by omega)).le, le_rfl⟩
    have h5 := T.lin (j+1) (by omega) y hy
    have h6 := dir_mono_le T H h1 (show i ≤ j+1 by omega) h3
    have h7 := mul_nonneg (sub_nonneg.mpr h6) (sub_nonneg.mpr hy.1)
    rw [h5]; nlinarith

theorem support_left (h1 : a ≤ j) (h2 : j ≤ i) (h3 : i ≤ b) :
    ∀ y ∈ Icc (t j) (t (j+1)), 0 ≤ dir w a * (S y - S (t i) - w i * (y - t i)) := by
  have hm := H.lt_m
  -- from j up to i
  have key : ∀ d j, j + d = i → a ≤ j → ∀ y ∈ Icc (t j) (t (j+1)),
      0 ≤ dir w a * (S y - S (t i) - w i * (y - t i)) := by
    intro d
    induction d with
    | zero =>
      rintro j rfl h1 y hy
      rw [Nat.add_zero, T.lin j (by omega) y hy]; apply le_of_eq; ring
    | succ d ih =>
      intro j hj h1 y hy
      have h4 := ih (j+1) (by omega) (by omega) (t (j+1)) ⟨le_rfl, (T.lt (j+1) (by omega)).le⟩
      have h5 := T.lin j (by omega) y hy
      have h5' := step T (i := j) (by omega)
      have h6 := dir_mono_le T H h1 (show j ≤ i by omega) h3
      have h7 := mul_nonneg (sub_nonneg.mpr h6) (sub_nonneg.mpr hy.2)
      have e : S y = S (t (j+1)) - w j * (t (j+1) - y) := by linarith
      rw [e]; nlinarith
  exact key (i-j) j (by omega) h1

/-- The string is on one side of the line of each piece. -/
theorem support (h1 : a ≤ i) (h2 : i ≤ b) (hx : x ∈ Icc (t i) (t (i+1)))
    (hy : y ∈ Icc (t a) (t (b+1))) : 0 ≤ dir w a * (S y - S x - w i * (y - x)) := by
  obtain ⟨j, h3, h4, h5⟩ := exists_piece H.lt.le hy
  have h6 := T.lin i (by have := H.lt_m; omega) x hx
  have e : S y - S x - w i * (y-x) = S y - S (t i) - w i * (y - t i) := by rw [h6]; ring
  rw [e]
  rcases le_total i j with h7 | h7
  · exact support_right T H h1 h7 h4 y h5
  · exact support_left T H h3 h7 h2 y h5

/-- The string is on one side of its chords. -/
theorem chord (hu : t a ≤ u) (hv : v ≤ t (b+1)) (hx : x ∈ Icc u v) :
    dir w a * ((S x - S u) * (v-u)) ≤ dir w a * ((S v - S u) * (x-u)) := by
  have hx' : x ∈ Icc (t a) (t (b+1)) := ⟨hu.trans hx.1, hx.2.trans hv⟩
  obtain ⟨i, h1, h2, h3⟩ := exists_piece H.lt.le hx'
  have h4 := support T H h1 h2 h3 (y := u) ⟨hu, hx.1.trans hx'.2⟩
  have h5 := support T H h1 h2 h3 (y := v) ⟨hx'.1.trans hx.2, hv⟩
  have h6 := mul_nonneg h4 (sub_nonneg.mpr hx.2)
  have h7 := mul_nonneg h5 (sub_nonneg.mpr hx.1)
  nlinarith

end

/-- The string is continuous. -/
theorem string_cont (T : Taut (upCdf X) (loCdf X) S ε m t w) : ContinuousOn S (Icc 0 1) := by
  have key : ∀ k ≤ m, ContinuousOn S (Icc 0 (t k)) := by
    intro k
    induction k with
    | zero => intro _; rw [T.zero, Icc_self]; exact continuousOn_singleton _ _
    | succ k ih =>
      intro hk
      have h0 : 0 ≤ t k := (knot_mem T (by omega)).1
      rw [← Icc_union_Icc_eq_Icc h0 (T.lt k (by omega)).le]
      refine (ih (by omega)).union_of_isClosed ?_ isClosed_Icc isClosed_Icc
      have : ContinuousOn (fun x => S (t k) + w k * (x - t k)) (Icc (t k) (t (k+1))) := by fun_prop
      exact this.congr fun x hx => T.lin k (by omega) x hx
  have := key m le_rfl
  rwa [T.one] at this

/-- The string is close to the distribution function. -/
theorem string_near (T : Taut (upCdf X) (loCdf X) S ε m t w)
    (hg : ∀ x ∈ Icc (0:ℝ) 1, gapErr f X 0 x ≤ g) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) : |S x - prim f x| ≤ ε + g := by
  have h1 := abs_le.mp (closed_le_gapErr.trans (hg x hx))
  have h2 := abs_le.mp (rightOpen_le_gapErr.trans (hg x hx))
  have e1 : prim f 0 = 0 := by simp [prim]
  rw [loCdf_zero hX, e1] at h1 h2
  have h3 := T.low x hx
  have h4 := T.high x hx
  rw [abs_le]; constructor <;> linarith

theorem trend_string (T : Taut (upCdf X) (loCdf X) S ε m t w) (h : H1Density f)
    (hg : ∀ x ∈ Icc (0:ℝ) 1, |S x - prim f x| ≤ g) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    |12/(v-u)^3 * moment u v (fun x => S x - S u) - trend f u v| ≤ 36*g/(v-u)^2 := by
  have hw : 0 < v-u := sub_pos.mpr huv
  have hi : IntervalIntegrable (fun x => S x - S u) volume u v := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le huv.le]
    exact ((string_cont T).mono (Icc_subset_Icc hu hv)).sub continuousOn_const
  have h1 := moment_le (g := 2*g) (D := fun x => (S x - S u) - (prim f x - prim f u)) huv.le
    fun x hx => by
      have h1 := abs_le.mp (hg x ⟨hu.trans hx.1, hx.2.trans hv⟩)
      have h2 := abs_le.mp (hg u ⟨hu, huv.le.trans hv⟩)
      rw [abs_le]; constructor <;> linarith
  rw [moment_sub hi (prim_int h hu huv.le hv)] at h1
  rw [trend, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ 12/(v-u)^3 * (3/2*(v-u)*(2*g)) := by gcongr
    _ = _ := by field_simp; ring

/-- In a piece the density has little slope. -/
theorem flat_trend (T : Taut (upCdf X) (loCdf X) S ε m t w) (h : H1Density f)
    (hg : ∀ x ∈ Icc (0:ℝ) 1, |S x - prim f x| ≤ g) (hi : i < m) (hu : t i ≤ u) (huv : u < v)
    (hv : v ≤ t (i+1)) : |trend f u v| ≤ 36*g/(v-u)^2 := by
  have h1 := trend_string T h hg ((knot_mem T hi.le).1.trans hu) huv
    (hv.trans (knot_mem T (i := i+1) hi).2)
  have e : moment u v (fun x => S x - S u) = 0 := by
    rw [← moment_linear (u := u) (v := v) (w i)]
    have e1 (x) (hx : x ∈ Icc u v) : S x - S u = w i * (x-u) := by
      rw [T.lin i hi x ⟨hu.trans hx.1, hx.2.trans hv⟩, T.lin i hi u ⟨hu, huv.le.trans hv⟩]; ring
    unfold moment
    beta_reduce
    rw [e1 v ⟨huv.le, le_rfl⟩, intervalIntegral.integral_congr fun x hx => e1 x (by
      rwa [uIcc_of_le huv.le] at hx)]
  rw [e, mul_zero, zero_sub, abs_neg] at h1
  exact h1

/-- In a stretch the density has little slope in the other direction. -/
theorem sign_trend (T : Taut (upCdf X) (loCdf X) S ε m t w) (H : Stretch m w a b)
    (h : H1Density f) (hg : ∀ x ∈ Icc (0:ℝ) 1, |S x - prim f x| ≤ g) (hu : t a ≤ u) (huv : u < v)
    (hv : v ≤ t (b+1)) : -(36*g/(v-u)^2) ≤ dir w a * trend f u v := by
  have hm := H.lt_m
  have hw : 0 < v-u := sub_pos.mpr huv
  have hu0 := (knot_mem T (i := a) (by have := H.lt; omega)).1.trans hu
  have hv1 := hv.trans (knot_mem T (i := b+1) hm).2
  have h1 := trend_string T h hg hu0 huv hv1
  have hc : ContinuousOn (fun x => S x - S u) (uIcc u v) := by
    rw [uIcc_of_le huv.le]
    exact ((string_cont T).mono (Icc_subset_Icc hu0 hv1)).sub continuousOn_const
  have h2 : 0 ≤ dir w a * moment u v (fun x => S x - S u) := by
    have h3 : ∫ x in u..v, dir w a * (S x - S u) ≤
        ∫ x in u..v, dir w a * ((S v - S u)/(v-u) * (x-u)) := by
      refine intervalIntegral.integral_mono_on huv.le (hc.intervalIntegrable.const_mul _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
      have h4 := chord T H hu hv hx
      rw [show dir w a * ((S v - S u)/(v-u) * (x-u)) =
        dir w a * ((S v - S u) * (x-u)) / (v-u) by ring, le_div_iff₀ hw]
      linarith
    have h5 := moment_linear (u := u) (v := v) ((S v - S u)/(v-u))
    unfold moment at h5 ⊢
    beta_reduce at h5 ⊢
    rw [div_mul_cancel₀ _ hw.ne'] at h5
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h3
    rw [mul_sub, sub_nonneg]
    refine h3.trans_eq ?_
    rw [← sub_eq_zero.mp h5]
  have h6 : 0 ≤ dir w a * (12/(v-u)^3 * moment u v (fun x => S x - S u)) := by
    rw [mul_left_comm]; positivity
  have h7 := abs_le.mp h1
  rcases dir_or w a with hd | hd <;> rw [hd] at h6 ⊢ <;> linarith [h7.1, h7.2]

end OracleCount.StringSlope
