module

public import JumpRisk.LineTree.Main

/-! # One estimate for all densities of bounded variation on [0,1]

A density of bounded variation on [0,1] is one on the line if it is set to zero outside of (0,1].
So the estimate on the line is good for it, too. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot LineRisk
variable {f : ℝ → ℝ}

/-- The density on the line. -/
def onLine (f : ℝ → ℝ) : ℝ → ℝ := (Ioc 0 1).indicator f

theorem onLine_bv (h : BoundedVariationOn f (Icc 0 1)) : BoundedVariationOn (onLine f) univ := by
  let c : ℝ → ℝ := fun x => max 0 (min 1 x)
  have h0 : BoundedVariationOn (f ∘ c) univ := ne_top_of_le_ne_top h
    (eVariationOn.comp_le_of_monotoneOn f c (fun x _ y _ hxy =>
      max_le_max le_rfl (min_le_min le_rfl hxy)) fun x _ =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
  have h1 : ∀ a : ℝ, BoundedVariationOn (fun x => if a < x then (1:ℝ) else 0) univ := fun a =>
    MonotoneOn.boundedVariationOn (C := 1) (fun x _ y _ hxy => by
      split_ifs with p q <;> first | exact absurd (p.trans_le hxy) q | norm_num) fun x _ => by
      split_ifs <;> simp
  have h2 := (LipschitzWith.of_dist_le_mul (K := 1) fun x y : ℝ => by
    rw [dist_sub_left, NNReal.coe_one, one_mul] : LipschitzWith 1 fun x : ℝ => 1 - x)
    |>.comp_boundedVariationOn (h1 1)
  convert ((h1 0).mul h2).mul h0 using 1
  ext x
  simp only [onLine, indicator_apply, mem_Ioc, Pi.mul_apply, Function.comp_apply, c]
  rcases lt_or_ge 0 x with p | p <;> rcases le_or_gt x 1 with q | q <;>
    simp [p, q, not_lt_of_ge, not_le_of_gt, le_of_lt]

/-- **An estimate on the line is good on [0,1], too.** -/
theorem unit_pilot {q : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hq : ∀ n, LinePilot (q n))
    (h : ∀ f : ℝ → ℝ, LineBV f → LinePilotRisk f q) (hf : BVDensity f) : PilotRisk f q := by
  have hv := onLine_bv hf.bv
  have hm := hv.measurable
  have hL : LineBV (onLine f) := by
    refine ⟨hv, indicator_nonneg fun x hx => hf.nonneg x (Ioc_subset_Icc_self hx), ?_⟩
    rw [onLine, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, hf.mass]
  obtain ⟨h1, h2, h3⟩ := h _ hL
  have el : tailLaw (onLine f) = densLaw f := by
    rw [densLaw, ← withDensity_indicator measurableSet_Ioc, tailLaw]
    congr 1
    ext x
    by_cases hx : x ∈ Ioc (0:ℝ) 1 <;> simp [onLine, hx, -mem_Ioc]
  rw [el] at h2 h3
  have ed : ∀ u, sqDist u f = ∫ x in Ioc (0:ℝ) 1, (u x - onLine f x) ^ 2 := fun u => by
    rw [sqDist, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by
      simp only [onLine, indicator_of_mem hx]
  obtain ⟨U, C, hU⟩ := hL.rises
  have hi := fun n X => (((hq n).memLp X).sub hU.memLp).integrable_sq
  have hle : ∀ n X, sqDist (q n X) f ≤ ∫ x, (q n X x - onLine f x) ^ 2 := fun n X => by
    rw [ed]; exact setIntegral_le_integral (hi n X) (ae_of_all _ fun _ => sq_nonneg _)
  refine ⟨fun n => ⟨(hq n).meas, fun X => (h1 n X).restrict _⟩, h2.mono fun n hn => ?_, ?_⟩
  · refine hn.mono' ?_ (ae_of_all _ fun X => ?_)
    · have h4 : Measurable fun p : (Fin n → ℝ) × ℝ => (q n p.1 p.2 - onLine f p.2) ^ 2 :=
        ((hq n).meas.sub (hm.comp measurable_snd)).pow_const 2
      simp only [ed]
      exact (measurable_int (G := fun X x => (q n X x - onLine f x) ^ 2) _ h4).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sqDist_nonneg _ _)]
      exact hle n X
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
      (Eventually.of_forall fun n => mul_nonneg (by positivity)
        (integral_nonneg fun _ => sqDist_nonneg _ _)) (h2.mono fun n hn => ?_)
    exact mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
      (ae_of_all _ fun _ => sqDist_nonneg _ _) hn (ae_of_all _ (hle n))) (by positivity)

/-- **One estimate for all densities of bounded variation on [0,1].** -/
theorem onePilot : OnePilot :=
  let ⟨q, hq, h⟩ := lineOnePilot
  ⟨q, fun _ hf => unit_pilot hq h hf⟩

end OracleCount.JumpRisk
