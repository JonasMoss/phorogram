module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Second differences on an observation gap

The one-dimensional estimate in §3 of `ramp-gap.md`. Only values in the open gap are used.
In particular the value function may be discontinuous where observations coincide.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace LinearZero.GapIntegral

variable {f : ℝ → ℝ} {s a C L l r A B b : ℝ}

/-- Centred second difference at step `s`. -/
def diff (f : ℝ → ℝ) (s x : ℝ) : ℝ := f (x + s) + f (x - s) - 2 * f x

/-- Regularity required on each gap between consecutive fixed observations. -/
structure Regular (f : ℝ → ℝ) (s C L l r : ℝ) : Prop where
  lip : ∀ x ∈ Ioo l r, ∀ y ∈ Ioo l r, |f x - f y| ≤ L * |x - y|
  upper : ∀ x ∈ Ioo (l + s) (r - s), diff f s x ≤ 2 * C * s ^ 2

/-- On an interval where both translations stay inside the gap, integration cancels
all but the first differences over two strips of length `s`. The strips may overlap. -/
theorem telescope (hs : 0 < s) (hL : 0 ≤ L) (hf : Regular f s C L l r)
    (hl : l + s ≤ A) (hAB : A ≤ B) (hr : B ≤ r - s) :
    IntervalIntegrable (diff f s) volume A B ∧
      |∫ x in A..B, diff f s x| ≤ 2 * L * s ^ 2 := by
  let F := fun x => f (x + s) - f x
  have hc : ContinuousOn f (Ioo l r) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨L, hL⟩) ?_).continuousOn
    intro x hx y hy
    simp only [Real.dist_eq]
    exact hf.lip x hx y hy
  have bound : ∀ x ∈ Ioo (A-s) B, |F x| ≤ L * s := by
    intro x hx
    rcases hx with ⟨hx, hy⟩
    simpa only [add_sub_cancel_left, abs_of_pos hs] using
      hf.lip (x+s) ⟨by linarith, by linarith⟩ x ⟨by linarith, by linarith⟩
  have ic : ∀ {u v : ℝ}, A - s ≤ u → u ≤ v → v ≤ B → IntervalIntegrable F volume u v := by
    intro u v hu huv hv
    have hcont : ContinuousOn F (Ioo u v) := by
      refine (hc.comp (continuousOn_id.add continuousOn_const) ?_).sub (hc.mono ?_)
      · rintro x ⟨hx,hy⟩
        change x + s ∈ Ioo l r
        exact ⟨by linarith, by linarith⟩
      · rintro x ⟨hx,hy⟩
        exact ⟨by linarith, by linarith⟩
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le huv]
    refine IntegrableOn.of_bound measure_Ioo_lt_top
      (hcont.aestronglyMeasurable measurableSet_Ioo) (L * s) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]
    exact bound x ⟨hu.trans_lt hx.1, hx.2.trans_le hv⟩
  have strip (u : ℝ) (hu : A ≤ u) (hv : u ≤ B) :
      |∫ x in u-s..u, F x| ≤ L * s ^ 2 := by
    have h0 : u-s ≤ u := by linarith
    have i := ic (sub_le_sub_right hu s) h0 hv
    refine (intervalIntegral.abs_integral_le_integral_abs h0).trans ?_
    have h := intervalIntegral.integral_mono_on_of_le_Ioo h0 i.abs
      (intervalIntegrable_const (c := L * s)) fun x hx =>
        bound x ⟨(sub_le_sub_right hu s).trans_lt hx.1, hx.2.trans_le hv⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    exact h.trans_eq (by ring)
  have i := ic (by linarith) hAB le_rfl
  have j := ic le_rfl (sub_le_sub_right hAB s) (by linarith)
  have k : IntervalIntegrable (fun x => F (x - s)) volume A B := by
    simpa using j.comp_sub_right s
  have e : diff f s = fun x => F x - F (x-s) := by
    funext x
    simp only [diff, F, sub_add_cancel]
    ring
  rw [e]
  refine ⟨i.sub k, ?_⟩
  rw [intervalIntegral.integral_sub i k, intervalIntegral.integral_comp_sub_right]
  have lhs := intervalIntegral.integral_add_adjacent_intervals
    (ic le_rfl (by linarith : A - s ≤ A) hAB) i
  have rhs := intervalIntegral.integral_add_adjacent_intervals j
    (ic (sub_le_sub_right hAB s) (by linarith) le_rfl)
  rw [abs_le]
  have h₁ := abs_le.mp (strip A le_rfl hAB)
  have h₂ := abs_le.mp (strip B hAB le_rfl)
  constructor <;> linarith


/-- Markov's inequality applied to the nonnegative deficit below the upper bound.
No measurability of the tested subset is needed. -/
theorem interior_volume (hs : 0 < s) (ha : 0 < a) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hf : Regular f s C L l r) (hl : l + s ≤ A) (hAB : A ≤ B) (hr : B ≤ r - s)
    {S : Set ℝ} (hS : S ⊆ Ioo A B) (hbad : ∀ x ∈ S, diff f s x ≤ -(a * s / 4)) :
    volume S ≤ ENNReal.ofReal (8 * (C * (r - l) + L) * s / a) := by
  obtain ⟨hi, ht⟩ := telescope hs hL hf hl hAB hr
  have hp : 0 < a * s / 4 := by positivity
  have hfi : Integrable (fun x => 2 * C * s ^ 2 - diff f s x) (volume.restrict (Ioo A B)) :=
    (integrableOn_const measure_Ioo_lt_top.ne).sub
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hAB).mp hi)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo A B)]
      (fun x => (2 * C * s ^ 2 - diff f s x) / (a * s / 4)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact div_nonneg (sub_nonneg.mpr (hf.upper x ⟨hl.trans_lt hx.1, hx.2.trans_le hr⟩)) hp.le
  have hm := (hfi.div_const (a * s / 4)).measure_le_integral hnonneg (s := S) (by
    intro x hx
    rw [one_le_div hp]
    linarith [hbad x hx, show 0 ≤ 2 * C * s ^ 2 by positivity])
  rw [Measure.restrict_apply' measurableSet_Ioo, inter_eq_self_of_subset_left hS, integral_div,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hAB,
    intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const, smul_eq_mul] at hm
  refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_iff₀ hp]
  have hlen : (B - A) * (2 * C * s ^ 2) ≤ (r - l) * (2 * C * s ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hcancel : 8 * (C * (r - l) + L) * s / a * (a * s / 4) =
      (r - l) * (2 * C * s ^ 2) + 2 * L * s ^ 2 := by field_simp; ring
  linarith [(abs_le.mp ht).1]

/-- Volume in a whole gap, including excluded strips. Use `b = s` for the gap test
and `b = 2*s` when validating approximate inputs. -/
theorem gap_volume (hs : 0 < s) (ha : 0 < a) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hb : s ≤ b) (hlr : l ≤ r) (hf : Regular f s C L l r)
    {S : Set ℝ} (hbad : ∀ x ∈ S, x ∈ Ioo (l + b) (r - b) → diff f s x ≤ -(a * s / 4)) :
    volume (S ∩ Icc l r) ≤ ENNReal.ofReal (2*b + 8 * (C * (r - l) + L) * s / a) := by
  have hb0 := hs.trans_le hb
  have hpos : 0 ≤ 8 * (C * (r - l) + L) * s / a := by
    have := sub_nonneg.mpr hlr
    positivity
  by_cases h : l + b ≤ r - b
  · have hi := interior_volume hs ha hC hL hf (by linarith) h (by linarith)
      (inter_subset_right (s := S)) (fun x hx => hbad x hx.1 hx.2)
    have hsub : S ∩ Icc l r ⊆ (Icc l (l+b) ∪ Icc (r-b) r) ∪ (S ∩ Ioo (l+b) (r-b)) := by
      rintro x ⟨hx,hx₁,hx₂⟩
      rcases le_or_gt x (l+b) with h₁|h₁
      · exact Or.inl (Or.inl ⟨hx₁,h₁⟩)
      rcases le_or_gt (r-b) x with h₂|h₂
      · exact Or.inl (Or.inr ⟨h₂,hx₂⟩)
      exact Or.inr ⟨hx,h₁,h₂⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [ENNReal.ofReal_add (by positivity) hpos]
    refine add_le_add ((measure_union_le _ _).trans ?_) hi
    rw [Real.volume_Icc, Real.volume_Icc, add_sub_cancel_left, sub_sub_cancel, two_mul,
      ENNReal.ofReal_add hb0.le hb0.le]
  · refine (measure_mono inter_subset_right).trans ?_
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end LinearZero.GapIntegral
