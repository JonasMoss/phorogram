module

public import JumpRisk.LineTree.Parts
public import JumpRisk.LineTree.Rate

/-! # The estimate on the line

`lineEst` puts the estimates on the unit intervals together. It is bounded, and zero outside of the
unit intervals with observations. `loss_sum`: its loss is the sum of the losses on the unit
intervals. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot
variable {f U : ℝ → ℝ} {C : ℝ} {n : ℕ} {q : Fitter} (hq : q.Good)

/-- The estimate on (k,k+1], moved to (0,1]. -/
def cellEst (n : ℕ) (k : ℤ) (X : Fin n → ℝ) : ℝ → ℝ :=
  piece hq (size (n/3)) (n/3) (parts k X)

/-- **The estimate.** The point x lies in (k,k+1] for k = ⌈x⌉-1. -/
def lineEst (n : ℕ) (X : Fin n → ℝ) (x : ℝ) : ℝ := cellEst hq n (⌈x⌉ - 1) X (x - (⌈x⌉ - 1 : ℤ))

theorem measurable_cellEst (n : ℕ) (k : ℤ) : Measurable (Function.uncurry (cellEst hq n k)) := by
  refine measurable_part (measurable_piece hq _ _) (φ := parts k) ?_
  unfold parts
  fun_prop

theorem lineEst_cand (X : Fin n → ℝ) (x : ℝ) :
    0 ≤ lineEst hq n X x ∧ lineEst hq n X x ≤ 2 * 2 ^ size (n/3) :=
  ⟨(piece_cand hq _).nonneg _, (piece_cand hq _).le _⟩

theorem measurable_lineEst (n : ℕ) :
    Measurable fun p : (Fin n → ℝ) × ℝ => lineEst hq n p.1 p.2 := by
  have hF : Measurable fun r : ℤ × (Fin n → ℝ) × ℝ => cellEst hq n r.1 r.2.1 (r.2.2 - r.1) :=
    measurable_from_prod_countable_right fun k => by
      have h := (measurable_cellEst hq n k).comp
        (measurable_fst.prodMk (measurable_snd.sub_const (k:ℝ)))
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using h
  have h2 : ∀ F : ℤ × (Fin n → ℝ) × ℝ → ℝ, Measurable F →
      Measurable fun r : (Fin n → ℝ) × ℝ => F (⌈r.2⌉ - 1, r) := fun F h => by fun_prop
  exact h2 _ hF

/-- Zero far away from the observations. -/
theorem lineEst_far (X : Fin n → ℝ) {x : ℝ} (hx : x ∉ Icc (-(∑ i, |X i| + 1)) (∑ i, |X i| + 1)) :
    lineEst hq n X x = 0 := by
  have h : cellEst hq n (⌈x⌉ - 1) X = 0 := hq.dead (height_nonneg _) fun i hi => hx <| by
    set j := place n (.inl (.inl i)) with hj
    have h1 := Finset.single_le_sum (f := fun i => |X i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
    have h2 : X j - (⌈x⌉ - 1 : ℤ) ∈ Ioc (0:ℝ) 1 := hi
    push_cast at h2
    have h3 := abs_le.mp h1
    exact ⟨by linarith [h2.1, h2.2, Int.le_ceil x, Int.ceil_lt_add_one x],
      by linarith [h2.1, h2.2, Int.le_ceil x, Int.ceil_lt_add_one x]⟩
  rw [lineEst, h, Pi.zero_apply]

theorem linePilot (n : ℕ) : LinePilot (lineEst hq n) := by
  have hm : ∀ X, Measurable (lineEst hq n X) := fun X =>
    (measurable_lineEst hq n).comp measurable_prodMk_left
  have hi : ∀ X, Integrable (lineEst hq n X) := fun X => by
    rw [← integrableOn_iff_integrable_of_support_subset
      (s := Icc (-(∑ i, |X i| + 1)) (∑ i, |X i| + 1)) fun x hx => by_contra fun h => hx
        (lineEst_far hq X h)]
    refine Measure.integrableOn_of_bounded (M := 2 * 2 ^ size (n/3)) measure_Icc_lt_top.ne
      (hm X).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (lineEst_cand hq X x).1]
    exact (lineEst_cand hq X x).2
  refine ⟨measurable_lineEst hq n, hi, fun X => ?_⟩
  refine (memLp_two_iff_integrable_sq (hm X).aestronglyMeasurable).mpr
    (((hi X).const_mul (2 * 2 ^ size (n/3))).mono' ((hm X).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_))
  have h := lineEst_cand hq X x
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right h.2 h.1

/-- The loss on one unit interval. -/
def cellLoss (f : ℝ → ℝ) (n : ℕ) (k : ℤ) (X : Fin n → ℝ) : ℝ :=
  sqDist (cellEst hq n k X) (shift f k)

theorem Rises.memLp (h : Rises f U C) : MemLp f 2 := by
  refine (memLp_two_iff_integrable_sq h.meas.aestronglyMeasurable).mpr
    ((h.int.const_mul (1 + 2 * C)).mono' (h.meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_))
  have h1 : f x ≤ 1 + 2 * C := (h.le_cap ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩).trans
    (h.cap_le _)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right h1 (h.nonneg x)

/-- **The loss is the sum of the losses on the unit intervals.** -/
theorem loss_sum (h : Rises f U C) (X : Fin n → ℝ) :
    HasSum (fun k => cellLoss hq f n k X) (∫ x, (lineEst hq n X x - f x) ^ 2) := by
  have h1 := (((linePilot hq n).memLp X).sub h.memLp).integrable_sq
  refine h1.hasSum_intervalIntegral_comp_add_int.congr_fun fun k => ?_
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
  rw [uIoc_of_le zero_le_one] at hx
  have h2 : ⌈x + k⌉ - 1 = k := by
    rw [Int.ceil_add_intCast, show ⌈x⌉ = 1 from Int.ceil_eq_iff.mpr (by simpa using hx)]
    ring
  simp only [Pi.sub_apply, lineEst, h2, add_sub_cancel_right, shift, indicator_of_mem hx]

end OracleCount.JumpRisk
