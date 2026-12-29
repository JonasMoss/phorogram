module
public import KernelSlope.UniformTailOne
import Mathlib.Tactic

/-! # Two-sided concentration of the slope score

For oracle/notes/ratio-one-general.md, §1. The rate constant depends
only on the error tolerance. A common envelope V for the absolute
score and its second moment gives an exponent proportional to n/V.
-/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope

theorem uniform_tail {P : Measure ℝ} [IsProbabilityMeasure P] {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ}, 0 < n → ∀ {V : ℝ}, 1 ≤ V → ∀ {Y : ℝ → ℝ},
      Continuous Y → (∀ t, |Y t| ≤ V) → (∫ t, (Y t)^2 ∂P) ≤ V →
      (iidLaw P n).real {X | ε < |(∑ i, Y (X i))/(n:ℝ) - ∫ t, Y t ∂P|} ≤
        2 * exp (-c*n/V) := by
  let u := min (ε/2) 1
  have hu : 0 < u := lt_min (half_pos he) zero_lt_one
  have hu' : u ≤ 1 := min_le_right _ _
  have hε : 0 < ε-u := sub_pos.mpr ((min_le_left _ _).trans_lt (half_lt_self he))
  refine ⟨u*(ε-u),mul_pos hu hε,?_⟩
  intro n hn V hV Y hY hb hv
  have hr := uniform_tail_one hn hV hY hb hv hu hu' ε
  have hl := uniform_tail_one (Y := -Y) (P := P) hn hV hY.neg
    (fun t => by simpa using hb t) (by simpa using hv) hu hu' ε
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_div, integral_neg] at hl
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hr hl))
  intro X hX
  rcases lt_abs.mp hX.out with h|h
  · exact .inl h
  · exact .inr (by rw [mem_ofPred_eq]; linarith)

end OracleCount.KernelSlope
