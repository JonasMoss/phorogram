import Survey.EqualWords
import OneFunction.Main

/-! # All best histograms are one function

The remark in section 7 of oracle/survey.md on flat pieces. Two best histograms can have different edges, if one of them
cuts a bin into two bins of the same height. As functions they are equal, with high probability.

Here a best histogram exists. An edge may sit exactly at an observation, and this observation may be counted in the bin to
the left or in the one to the right. So a histogram is given by a list of pairs (t, i): an edge t, and the number i of
observations that count as left of it. The list runs from (0, 0) to (1, n). The library has `FreeCuts.IsPartition` for
this, and `OneFunction.histogram` for the function: on the bin between (s, i) and (t, j) it is (j - i)/(n(t - s)).

* `one_best`: all best histograms are equal with probability at least 1 - C exp(-c n^(1/6)). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey
open FreeCuts (Knot)
variable {n : ℕ} {f F : ℝ → ℝ}

/-- No histogram with edges on [0,1] has a smaller loss. -/
def IsBest (f : ℝ → ℝ) (X : Sample n) (s : List Knot) : Prop :=
  FreeCuts.IsPartition X s ∧ ∀ t, FreeCuts.IsPartition X t →
    loss f (OneFunction.histogram n s) ≤ loss f (OneFunction.histogram n t)

theorem histogram_cons (p r : Knot) (s : List Knot) (x : ℝ) : OneFunction.histogram n (p :: r :: s) x =
    if p.1 ≤ x ∧ x < r.1 then FreeCuts.height n p r else OneFunction.histogram n (r :: s) x := rfl

/-- A continuous function on [0,1], continued by 0, is measurable. -/
theorem measurable_cut (hc : ContinuousOn f (Icc 0 1)) : Measurable (cut f) := by
  classical
  have h := hc.measurable_piecewise (g := fun _ => (0:ℝ)) continuousOn_const measurableSet_Icc
  have e : cut f = (Icc (0:ℝ) 1).piecewise f fun _ => 0 := (piecewise_eq_indicator ..).symm
  rw [e]; exact h

/-- The loss of the library leaves out ∫ f². -/
theorem cuts_loss (h1 : Integrable F) (h2 : Integrable fun x => F x^2) (q : Knot) (s : List Knot) (p : Knot)
    (hs : (p :: s).IsChain fun p q => p.1 < q.1 ∧ p.2 ≤ q.2) (hq : (p :: s).getLast? = some q) :
    p.1 ≤ q.1 ∧ IntervalIntegrable (fun x => (OneFunction.histogram n (p :: s) x - F x)^2) volume p.1 q.1 ∧
      ∫ x in p.1..q.1, (OneFunction.histogram n (p :: s) x - F x)^2 =
        FreeCuts.loss F n (p :: s) + ∫ x in p.1..q.1, F x^2 := by
  induction s generalizing p with
  | nil =>
    obtain rfl : p = q := by simpa using hq
    simp [FreeCuts.loss]
  | cons r s ih =>
    obtain ⟨⟨hpr, -⟩, hc⟩ := List.isChain_cons_cons.1 hs
    obtain ⟨k1, k2, k3⟩ := ih r hc (by simpa using hq)
    have e1 : ∀ x ∈ Ioc r.1 q.1, (OneFunction.histogram n (r :: s) x - F x)^2 =
        (OneFunction.histogram n (p :: r :: s) x - F x)^2 := fun x hx => by
      rw [histogram_cons p r s x, ite_eq_right fun h => hx.1.not_gt h.2]
    have e2 : ∀ᵐ x : ℝ, x ∈ uIoc p.1 r.1 → (FreeCuts.height n p r - F x)^2 =
        (OneFunction.histogram n (p :: r :: s) x - F x)^2 := by
      have h : ∀ᵐ x : ℝ, x ≠ r.1 := by simp [ae_iff]
      filter_upwards [h] with x hx hx'
      rw [uIoc_of_le hpr.le] at hx'
      rw [histogram_cons p r s x, ite_eq_left ⟨hx'.1.le, hx'.2.lt_of_ne hx⟩]
    have hsq (x : ℝ) : (FreeCuts.height n p r - F x)^2 =
        FreeCuts.height n p r ^ 2 - 2 * FreeCuts.height n p r * F x + F x^2 := by ring
    have i1 : IntervalIntegrable (fun x => FreeCuts.height n p r ^ 2 - 2 * FreeCuts.height n p r * F x) volume p.1 r.1 :=
      intervalIntegrable_const.sub (h1.intervalIntegrable.const_mul _)
    have i2 : IntervalIntegrable (fun x => (FreeCuts.height n p r - F x)^2) volume p.1 r.1 := by
      simp only [hsq]; exact i1.add h2.intervalIntegrable
    have j1 := i2.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr e2)
    have j2 : IntervalIntegrable (fun x => (OneFunction.histogram n (p :: r :: s) x - F x)^2) volume r.1 q.1 := by
      refine k2.congr ?_
      rw [uIoc_of_le k1]; exact e1
    refine ⟨hpr.le.trans k1, j1.trans j2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals j1 j2, ← intervalIntegral.integral_congr_ae e2,
      ← intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e1 x (by rwa [uIoc_of_le k1] at hx)), k3,
      FreeCuts.loss, ← intervalIntegral.integral_add_adjacent_intervals (h2.intervalIntegrable (a := p.1) (b := r.1))
        (h2.intervalIntegrable (a := r.1) (b := q.1))]
    simp only [hsq]
    rw [intervalIntegral.integral_add i1 h2.intervalIntegrable, intervalIntegral.integral_sub intervalIntegrable_const
      (h1.intervalIntegrable.const_mul _), intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      FreeCuts.binLoss, smul_eq_mul]
    ring

theorem isBest_iff (hc : ContinuousOn f (Icc 0 1)) (X : Sample n) (s : List Knot) :
    IsBest f X s ↔ FreeCuts.IsOptimal (cut f) X s := by
  have h1 : Integrable (cut f) := (integrable_indicator_iff measurableSet_Icc).mpr (hc.integrableOn_Icc)
  have h2 : Integrable fun x => cut f x^2 := by
    have e : (fun x => cut f x^2) = (Icc 0 1).indicator fun x => f x^2 := by
      funext x
      by_cases hx : x ∈ Icc (0:ℝ) 1 <;> simp [cut, hx]
    rw [e, integrable_indicator_iff measurableSet_Icc]
    exact (hc.pow 2).integrableOn_Icc
  have h (t : List Knot) (ht : FreeCuts.IsPartition X t) : loss f (OneFunction.histogram n t) =
      FreeCuts.loss (cut f) n t + ∫ x in (0:ℝ)..1, cut f x^2 := by
    obtain ⟨u, rfl⟩ := List.head?_eq_some_iff.1 ht.first
    rw [← (cuts_loss h1 h2 (1, n) u (0, 0) ht.chain ht.last).2.2, loss]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [cut_eq hx]
  refine and_congr_right fun hs => forall₂_congr fun t ht => ?_
  rw [h s hs, h t ht, add_le_add_iff_right]

/-- **One function.** Let f be a positive density with two continuous derivatives on [0,1]. It may have flat pieces. Then
all best histograms for the sample are the same function, with probability at least 1 - C exp(-c n^(1/6)). The constants
c, C > 0 depend on f. The bound is for the outer measure of the exception. -/
theorem one_best (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (h1 : ∫ x in (0:ℝ)..1, f x = 1) (h2 : ContDiffOn ℝ 2 f (Icc 0 1)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, (samples f n).real {X | ¬ ∀ s t, IsBest f X s → IsBest f X t →
      OneFunction.histogram n s = OneFunction.histogram n t} ≤ C * Real.exp (-(c * (n:ℝ)^(1/6:ℝ))) := by
  have hc := h2.continuousOn
  have hu : UniqueDiffOn ℝ (Icc (0:ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h3 : ContDiffOn ℝ 1 (derivWithin f (Icc 0 1)) (Icc 0 1) := h2.derivWithin hu (by norm_num)
  have hf : Rigid.Smooth2 (cut f) (derivWithin f (Icc 0 1)) (derivWithin (derivWithin f (Icc 0 1)) (Icc 0 1)) := by
    refine ⟨⟨?_, fun x => indicator_nonneg (fun x hx => (h0 x hx).le) x, fun x hx => indicator_of_notMem hx _,
      (integrable_indicator_iff measurableSet_Icc).mpr hc.integrableOn_Icc, ?_⟩, fun x hx => ?_, fun x hx => ?_,
      fun x hx => ?_, h3.continuousOn_derivWithin hu le_rfl⟩
    · exact measurable_cut hc
    · refine Eq.trans ?_ h1
      exact intervalIntegral.integral_congr fun x hx => cut_eq (by rwa [uIcc_of_le zero_le_one] at hx)
    · rw [cut_eq hx]; exact h0 x hx
    · exact ((h2.differentiableOn (by norm_num) x hx).hasDerivWithinAt).congr (fun y hy => cut_eq hy) (cut_eq hx)
    · exact (h3.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  obtain ⟨C, c, hc0, h⟩ := OneFunction.one_histogram _ _ _ hf
  refine ⟨max C 1, c, by positivity, hc0, fun n => ?_⟩
  simp only [samples_cut (f := f), isBest_iff hc]
  exact (h n).trans (by gcongr; exact le_max_left _ _)

end Survey
