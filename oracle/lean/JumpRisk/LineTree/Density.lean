module

public import JumpRisk.LineRule
public import JumpRisk.Tree.Select
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # The unit intervals of a density of bounded variation on the line

The increments of f are at most those of a bounded monotone function U. So f is at most
`cap f U k` on (k,k+1], the mass there plus the increment of U, and the sum of all caps is finite.
`shift_box`: the law of an observation, shifted by k, has a density with values in [0,cap f U k]
on (0,1]. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
variable {f U : ℝ → ℝ} {C : ℝ}

/-- A density whose increments are at most those of a bounded function, which increases. -/
structure Rises (f U : ℝ → ℝ) (C : ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  int : Integrable f
  total : ∫ x, f x = 1
  strict : StrictMono U
  var : ∀ x y, x ≤ y → |f y - f x| ≤ U y - U x
  bdd : ∀ x, |U x| ≤ C

/-- The term arctan makes U strictly monotone. -/
theorem LineBV.rises (h : LineBV f) : ∃ U C, Rises f U C := by
  have hv := h.bv.locallyBoundedVariationOn
  have ha : StrictMono Real.arctan := Real.arctan_strictMono
  refine ⟨fun x => variationOnFromTo f univ 0 x + Real.arctan x,
    (eVariationOn f univ).toReal + Real.pi / 2, h.bv.measurable, h.nonneg, ?_, h.total, ?_,
    fun x y hxy => ?_, fun x => (abs_add_le _ _).trans (add_le_add ?_ ?_)⟩
  · by_contra hi
    have := h.total
    rw [integral_undef hi] at this
    exact zero_ne_one this
  · exact (monotoneOn_univ.mp (variationOnFromTo.monotoneOn hv (mem_univ 0))).add_strictMono ha
  · have := variationOnFromTo.abs_sub_le_sub_of_le hv (mem_univ 0) (mem_univ x) (mem_univ y) hxy
    linarith [ha.monotone hxy]
  · exact variationOnFromTo.abs_le_eVariationOn h.bv
  · exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩

/-- The bound for f on (k,k+1]. -/
def cap (f U : ℝ → ℝ) (k : ℤ) : ℝ := (∫ x in (k:ℝ)..(k+1), f x) + (U (k+1) - U k)

/-- The law of an observation, shifted by k. -/
def moved (P : Measure ℝ) (k : ℤ) : Measure ℝ := P.map fun x => x - k

theorem moved_prob (P : Measure ℝ) [IsProbabilityMeasure P] (k : ℤ) :
    IsProbabilityMeasure (moved P k) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- The density in the interval (k,k+1], moved to (0,1]. -/
def shift (f : ℝ → ℝ) (k : ℤ) : ℝ → ℝ := (Ioc 0 1).indicator fun x => f (x + k)

namespace Rises
variable (h : Rises f U C)
include h

theorem step_pos (k : ℤ) : 0 < U (k+1) - U k := sub_pos.mpr (h.strict (lt_add_one _))

theorem step_le (k : ℤ) : U (k+1) - U k ≤ cap f U k :=
  le_add_of_nonneg_left (intervalIntegral.integral_nonneg (by linarith) fun x _ => h.nonneg x)

theorem cap_pos (k : ℤ) : 0 < cap f U k := (h.step_pos k).trans_le (h.step_le k)

theorem cap_le (k : ℤ) : cap f U k ≤ 1 + 2 * C := by
  have h1 : ∫ x in (k:ℝ)..(k+1), f x ≤ 1 := by
    rw [intervalIntegral.integral_of_le (by linarith), ← h.total]
    exact setIntegral_le_integral h.int (ae_of_all _ h.nonneg)
  unfold cap
  linarith [abs_le.mp (h.bdd (k+1)), abs_le.mp (h.bdd k)]

theorem cap_summable : Summable (cap f U) := by
  have h1 := h.int.hasSum_intervalIntegral 0
  simp only [zero_add] at h1
  refine h1.summable.add (.of_nat_of_neg_add_one ?_ ?_)
  · refine summable_of_sum_range_le (c := 2 * C) (fun n => (h.step_pos n).le) fun n => ?_
    have := Finset.sum_range_sub (fun n : ℕ => U n) n
    simp only [Nat.cast_add, Nat.cast_one, Int.cast_natCast] at this ⊢
    rw [this]
    linarith [abs_le.mp (h.bdd n), abs_le.mp (h.bdd (0:ℕ))]
  · refine summable_of_sum_range_le (c := 2 * C) (fun n => (h.step_pos _).le) fun n => ?_
    have := Finset.sum_range_sub' (fun n : ℕ => U (-n)) n
    simp only [Nat.cast_add, Nat.cast_one] at this
    have e : ∀ i : ℕ, U (((-(i+1) : ℤ) : ℝ) + 1) - U ((-(i+1) : ℤ) : ℝ) =
        U (-(i:ℝ)) - U (-((i:ℝ)+1)) := fun i => by push_cast; congr 2; ring
    simp only [e, this]
    linarith [abs_le.mp (h.bdd (-n)), abs_le.mp (h.bdd (-(0:ℕ)))]

theorem le_cap {k : ℤ} {x : ℝ} (hx : x ∈ Icc (k:ℝ) (k+1)) : f x ≤ cap f U k := by
  have hi : IntervalIntegrable f volume k (k+1) := h.int.intervalIntegrable
  have h1 := intervalIntegral.integral_mono_on (a := (k:ℝ)) (b := k+1) (f := fun _ => f x)
    (g := fun y => f y + (U (k+1) - U k)) (by linarith) intervalIntegrable_const
    (hi.add intervalIntegrable_const) fun y hy => by
      have m := h.strict.monotone
      rcases le_total x y with hxy | hxy
      · linarith [abs_le.mp (h.var x y hxy), m hx.1, m hy.2]
      · linarith [abs_le.mp (h.var y x hxy), m hy.1, m hx.2]
  rw [intervalIntegral.integral_add hi intervalIntegrable_const] at h1
  simpa [cap] using h1

theorem prob : IsProbabilityMeasure (tailLaw f) where
  measure_univ := by
    rw [tailLaw, withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal h.int (ae_of_all _ h.nonneg), h.total,
      ENNReal.ofReal_one]

/-- **One unit interval.** -/
theorem shift_box (k : ℤ) :
    Box (cap f U k) (moved (tailLaw f) k) (shift f k) where
  meas := (h.meas.comp (measurable_id.add_const _)).indicator measurableSet_Ioc
  nonneg := indicator_nonneg fun _ _ => h.nonneg _
  le := indicator_le' (fun x hx => h.le_cap ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    fun _ _ => (h.cap_pos k).le
  out _ hx := indicator_of_notMem hx _
  prob := by
    have := h.prob
    exact moved_prob _ k
  law := by
    have hk : Measurable fun x : ℝ => x - k := by fun_prop
    ext s hs
    have hsI := hs.inter (measurableSet_Ioc (a := (0:ℝ)) (b := 1))
    rw [Measure.restrict_apply hs, moved, Measure.map_apply hk hsI, tailLaw,
      withDensity_apply _ (hk hsI), withDensity_apply _ hs, ← lintegral_indicator (hk hsI),
      ← lintegral_indicator hs, ← lintegral_add_right_eq_self _ (k:ℝ)]
    refine lintegral_congr fun x => ?_
    have e : x + k ∈ (fun x => x - (k:ℝ)) ⁻¹' (s ∩ Ioc 0 1) ↔ x ∈ s ∩ Ioc 0 1 := by
      rw [mem_preimage, add_sub_cancel_right]
    by_cases h1 : x ∈ s <;> by_cases h2 : x ∈ Ioc (0:ℝ) 1 <;>
      simp [shift, indicator, e, h1, h2, -mem_Ioc, -mem_preimage, -preimage_inter]

end Rises

end OracleCount.JumpRisk
