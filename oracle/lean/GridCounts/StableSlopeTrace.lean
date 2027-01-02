module
public import GridCounts.ConeNoTie
public import GridCounts.StableCrossAlgebra
import Mathlib.Tactic

/-! # The Gaussian trace before a last increment

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
The complete centered path between two deterministic endpoints is
independent of the next Brownian increment.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open OracleCount.Penalised.Local

def slopeTrace (a b : ℝ) (p : Path × Path) (t : ℝ) : ℝ :=
  linePath p (min b (max a t)) - linePath p a

theorem measurable_slopeTrace (a b : ℝ) : Measurable (slopeTrace a b) := by
  refine Measurable.of_eval fun t => ?_
  unfold slopeTrace linePath
  fun_prop

theorem slopeTrace_indep {a b c : ℝ} (hab : a ≤ b) (hbc : b < c) :
    IndepFun (slopeTrace a b) (fun p => linePath p c-linePath p b) lineLaw := by
  let B := fun (x : ℝ≥0) p => linePath p (a+x) - linePath p a
  let r := (b-a).toNNReal
  let d := (c-b).toNNReal
  have hr : a+(r:ℝ) = b := by rw [Real.coe_toNNReal _ (sub_nonneg.mpr hab)]; ring
  have hc : a+((r+d:ℝ≥0):ℝ) = c := by
    rw [NNReal.coe_add,← add_assoc,hr,Real.coe_toNNReal _ (sub_nonneg.mpr hbc.le)]; ring
  let j := fun t : ℝ => (⟨(min b (max a t) - a).toNNReal,
    Real.toNNReal_le_toNNReal (sub_le_sub (min_le_left _ _) le_rfl)⟩ : Iic r)
  have hj : slopeTrace a b = (fun y : Iic r → ℝ => fun t => y (j t)) ∘
      (fun p (q : Iic r) => B q p) := by
    funext p t
    have hm : a ≤ min b (max a t) := le_min hab (le_max_left _ _)
    have he : a + ((j t).val:ℝ) = min b (max a t) := by
      simp only [j,Real.coe_toNNReal _ (sub_nonneg.mpr hm)]
      ring
    simp only [Function.comp_apply,B,he,slopeTrace]
  have he : (fun p => linePath p c-linePath p b) =
      (fun y : ℝ≥0 → ℝ => y d) ∘ (fun p q => B (r+q) p - B r p) := by
    funext p
    simp only [Function.comp_apply,B,hc,hr,sub_sub_sub_cancel_right]
  rw [hj,he]
  exact ((linePath_brownian a).toIsPreBrownianReal.indepFun_shift r).symm.comp
    (Measurable.of_eval fun t => measurable_pi_apply _) (measurable_pi_apply _)

theorem slopeTrace_law {b c : ℝ} (hbc : b < c) :
    HasLaw (fun p => linePath p c-linePath p b) (gaussianReal 0 (c-b).toNNReal) lineLaw := by
  have h := (linePath_brownian b).hasLaw_eval (c-b).toNNReal
  have hs : b + ((c-b).toNNReal:ℝ) = c := by
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hbc.le)]; ring
  simpa only [hs] using h

theorem slopeTrace_edge {a b x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (p : Path × Path) :
    edgeSlope (slopeTrace a b p) x y = edgeSlope (linePath p) x y := by
  simp only [edgeSlope,slopeTrace,max_eq_right hx.1,max_eq_right hy.1,
    min_eq_right hx.2,min_eq_right hy.2,sub_sub_sub_cancel_right]

end OracleCount.GridCone
