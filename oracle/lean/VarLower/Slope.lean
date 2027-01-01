module

public import TameBins.RestTight
public import TameBins.NormalPieces
import Mathlib.Tactic

/-!
# The slope in a window

In a window the density has a slope of one sign with `|f'| ≥ κ > 0` (`window_slope`). So the gain of
a knot in the middle of an interval of length `l` is at least `κ² l³/16` (`gain_ge`), and a best
histogram of a sample with small count errors has a knot in each interval that is not too short
(`knot_short`). Nothing is used of the second derivative.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace VarLower
open TameBins TameBins.Rest
open TameBins.Gap (gain)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {lo hi u w κ r x : ℝ}

/-- On `[lo,hi]` the function `f` increases with slope at least `κ`, or it decreases so. -/
def Slant (f : ℝ → ℝ) (κ lo hi : ℝ) : Prop :=
  (∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, x ≤ y → κ * (y - x) ≤ f y - f x) ∨
    ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, x ≤ y → κ * (y - x) ≤ f x - f y

theorem window_slope (h : IsWindow f lo hi) : ∃ κ S : ℝ, 0 < κ ∧ 0 < S ∧ Slant f κ lo hi ∧
    ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, |f x - f y| ≤ S * |x - y| := by
  obtain ⟨ρ, hρ, h1, h2, h3⟩ := h.sub
  have d1 : DifferentiableOn ℝ f (Ioo (lo - ρ) (hi + ρ)) := h2.differentiableOn (by norm_num)
  have c1 : ContinuousOn (deriv f) (Icc lo hi) :=
    (h2.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono h1
  have hd : ∀ x ∈ Icc lo hi, DifferentiableAt ℝ f x := fun x hx =>
    d1.differentiableAt (isOpen_Ioo.mem_nhds (h1 hx))
  have cf : ContinuousOn f (Icc lo hi) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have di : DifferentiableOn ℝ f (interior (Icc lo hi)) := fun x hx =>
    (hd x (interior_subset hx)).differentiableWithinAt
  have hne : (Icc lo hi).Nonempty := nonempty_Icc.2 h.lt.le
  obtain ⟨y, hy, hm⟩ := isCompact_Icc.exists_isMinOn hne c1.abs
  obtain ⟨z, hz, hM⟩ := isCompact_Icc.exists_isMaxOn hne c1.abs
  have hκ : 0 < |deriv f y| := abs_pos.2 (h3 y (h1 hy)).2
  have hS : 0 < |deriv f z| := abs_pos.2 (h3 z (h1 hz)).2
  refine ⟨_, _, hκ, hS, ?_, fun a ha b hb => ?_⟩
  · have hs : (∀ x ∈ Icc lo hi, 0 < deriv f x) ∨ ∀ x ∈ Icc lo hi, deriv f x < 0 := by
      by_contra! hc
      obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hc
      obtain ⟨c, hc, h0⟩ := isPreconnected_Icc.intermediate_value ha hb c1 ⟨ha', hb'⟩
      exact (h3 c (h1 hc)).2 h0
    refine hs.imp (fun hs a ha b hb hab => ?_) fun hs a ha b hb hab => ?_
    · refine (convex_Icc lo hi).mul_sub_le_image_sub_of_le_deriv cf di (fun x hx => ?_) a ha b hb hab
      have hx := interior_subset hx
      have : |deriv f y| ≤ |deriv f x| := hm hx
      rwa [abs_of_pos (hs x hx)] at this
    · have k := (convex_Icc lo hi).image_sub_le_mul_sub_of_deriv_le cf di
        (C := -|deriv f y|) (fun x hx => ?_) a ha b hb hab
      · linarith
      have hx := interior_subset hx
      have : |deriv f y| ≤ |deriv f x| := hm hx
      rw [abs_of_neg (hs x hx)] at this
      linarith
  · have := (convex_Icc lo hi).norm_image_sub_le_of_norm_deriv_le (f := f) hd
      (fun x hx => hM hx) hb ha
    simpa [Real.norm_eq_abs] using this

theorem Slant.mono {lo' hi' : ℝ} (h : Slant f κ lo hi) (h1 : lo ≤ lo') (h2 : hi' ≤ hi) :
    Slant f κ lo' hi' := by
  have hs := Icc_subset_Icc h1 h2
  exact h.imp (fun h x hx y hy => h x (hs hx) y (hs hy)) fun h x hx y hy => h x (hs hx) y (hs hy)

/-- **The gain of a knot in the middle** of an interval. -/
theorem gain_ge (hf : Density f) (h : Slant f κ lo hi) (hκ : 0 ≤ κ) (hu : lo ≤ u) (huw : u < w)
    (hw : w ≤ hi) : κ ^ 2 * (w - u) ^ 3 / 16 ≤ gain f u ((u + w) / 2) w := by
  set l := (w - u) / 2 with hl
  have hl0 : 0 < l := by linarith
  set m := (u + w) / 2 with hm
  have e1 : m - u = l := by linarith
  have e2 : w - m = l := by linarith
  have hI (x y : ℝ) : IntervalIntegrable f volume x y := hf.integrable.intervalIntegrable
  have e3 : ∫ x in m..w, f x = ∫ x in u..m, f (x + l) := by
    rw [intervalIntegral.integral_comp_add_right]; congr 1 <;> linarith
  have i1 : IntervalIntegrable (fun x => f (x + l)) volume u m :=
    (hf.integrable.comp_add_right l).intervalIntegrable
  have hum : u ≤ m := by linarith
  have ht : κ * l * l ≤ |(∫ x in m..w, f x) - ∫ x in u..m, f x| := by
    have c : ∫ _ in u..m, κ * l = κ * l * l := by
      rw [intervalIntegral.integral_const, e1, smul_eq_mul]; ring
    have p (x : ℝ) (hx : x ∈ Icc u m) : x ∈ Icc lo hi ∧ x + l ∈ Icc lo hi :=
      ⟨⟨hu.trans hx.1, by linarith [hx.2]⟩, by linarith [hx.1], by linarith [hx.2]⟩
    rw [e3]
    rcases h with h | h
    · refine le_trans ?_ (le_abs_self _)
      rw [← intervalIntegral.integral_sub i1 (hI _ _), ← c]
      refine intervalIntegral.integral_mono_on hum intervalIntegrable_const (i1.sub (hI _ _))
        fun x hx => ?_
      have := h x (p x hx).1 _ (p x hx).2 (by linarith)
      rwa [add_sub_cancel_left] at this
    · refine le_trans ?_ (neg_le_abs _)
      rw [neg_sub, ← intervalIntegral.integral_sub (hI _ _) i1, ← c]
      refine intervalIntegral.integral_mono_on hum intervalIntegrable_const ((hI _ _).sub i1)
        fun x hx => ?_
      have := h x (p x hx).1 _ (p x hx).2 (by linarith)
      rwa [add_sub_cancel_left] at this
  have i2 := intervalIntegral.integral_add_adjacent_intervals (hI u m) (hI m w)
  unfold gain
  rw [← i2, e1, e2, show w - u = 2 * l by linarith]
  set A := ∫ x in u..m, f x
  set B := ∫ x in m..w, f x
  have e : A ^ 2 / l + B ^ 2 / l - (A + B) ^ 2 / (2 * l) = (B - A) ^ 2 / (2 * l) := by
    field_simp; ring
  rw [e, le_div_iff₀ (by positivity), ← sq_abs (B - A)]
  calc κ ^ 2 * (2 * l) ^ 3 / 16 * (2 * l) = (κ * l * l) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) ht 2

/-- **Each best histogram has a knot in each interval of length `8 r`**, if all count errors are at
most `κ r²`. -/
theorem knot_short (hf : Density f) (hX : Function.Injective X) (h : Slant f κ lo hi) (hκ : 0 < κ)
    (hr : 0 < r) (ht : Tight f (κ * r ^ 2) X) (hI : Icc lo hi ⊆ D) (h1 : lo ≤ x) (h2 : x + 8 * r ≤ hi)
    {s : List FreeCuts.Knot} (hs : Gap.IsBest f D X s) : ∃ p ∈ s, p.1 ∈ Icc x (x + 8 * r) := by
  have hg := gain_ge hf h hκ.le (u := x + r) (w := x + 7 * r) (by linarith) (by linarith)
    (by linarith)
  have hlt : 4 * ((κ * r ^ 2) ^ 2 / r) < κ ^ 2 * (x + 7 * r - (x + r)) ^ 3 / 16 := by
    have e1 : 4 * ((κ * r ^ 2) ^ 2 / r) = 4 * (κ ^ 2 * r ^ 3) := by field_simp
    have e2 : κ ^ 2 * (x + 7 * r - (x + r)) ^ 3 / 16 = 13.5 * (κ ^ 2 * r ^ 3) := by ring
    rw [e1, e2]
    have : 0 < κ ^ 2 * r ^ 3 := by positivity
    linarith
  obtain ⟨p, hp, hp'⟩ := knot_wide ht hf.integrable hX (u := x + r) (w := x + 7 * r)
    (m := (x + r + (x + 7 * r)) / 2) ((Icc_subset_Icc (by linarith) (by linarith)).trans hI) hr
    (by linarith) (by linarith) (hlt.trans_le hg) hs
  exact ⟨p, hp, by linarith [hp'.1], by linarith [hp'.2]⟩

end VarLower
