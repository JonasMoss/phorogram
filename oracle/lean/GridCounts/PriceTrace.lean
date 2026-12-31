module
public import GridCounts.PriceShift
public import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Tactic

/-! # Stationarity of increments across the origin

For oracle/notes/ratio-one-general.md §3, (3.2). Every finite family
of offsets can be seen from a single deterministic point to its left.
Only the rightward Brownian law is needed.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def priceTrace (a : ℝ) (p : Path × Path) (t : ℝ) := linePath p (a+t) - linePath p a

theorem measurable_priceTrace (a : ℝ) : Measurable (priceTrace a) := by
  refine measurable_pi_iff.mpr fun t => ?_
  unfold priceTrace linePath
  fun_prop

private def priceRight (a : ℝ) (p : Path × Path) (t : ℝ≥0) := priceTrace a p t

private theorem measurable_priceRight (a : ℝ) : Measurable (priceRight a) :=
  measurable_pi_iff.mpr fun t => (measurable_pi_apply (t:ℝ)).comp (measurable_priceTrace a)

private theorem priceRight_law (a : ℝ) :
    IsProjectiveLimit (α := fun _ : ℝ≥0 => ℝ)
      (lineLaw.map (priceRight a)) BrownianReal.projectiveFamily := by
  intro I
  rw [Measure.map_map I.measurable_restrict (measurable_priceRight a)]
  exact ((linePath_brownian a).toIsPreBrownianReal.hasLaw I).map_eq

theorem priceTrace_law (a b : ℝ) :
    lineLaw.map (priceTrace a) = lineLaw.map (priceTrace b) := by
  refine (map_eq_iff_forall_finset_map_restrict_eq
    (X := fun t p => priceTrace a p t) (Y := fun t p => priceTrace b p t)
    (measurable_priceTrace a).aemeasurable (measurable_priceTrace b).aemeasurable).mpr ?_
  intro I
  let l := (insert 0 I).min' (by simp)
  have hl : l ≤ 0 := Finset.min'_le _ _ (by simp)
  let F := fun (z : ℝ≥0 → ℝ) (i : I) => z (i.val-l).toNNReal - z (-l).toNNReal
  have hm : Measurable F := by unfold F; fun_prop
  have eq (x : ℝ) : (fun p => I.restrict (priceTrace x p)) = F ∘ priceRight (x+l) := by
    funext p i
    have ht : l ≤ i.val := Finset.min'_le _ _ (Finset.mem_insert_of_mem i.property)
    simp only [F,Function.comp_apply,Finset.restrict_def,priceRight,priceTrace,
      coe_toNNReal _ (sub_nonneg.mpr ht),coe_toNNReal _ (neg_nonneg.mpr hl),
      sub_sub_sub_cancel_right,add_neg_cancel_right,add_add_sub_cancel]
  rw [eq a,eq b,← Measure.map_map hm (measurable_priceRight _),
    ← Measure.map_map hm (measurable_priceRight _),
    (priceRight_law (a+l)).unique (priceRight_law (b+l))]

end OracleCount.GridCone
