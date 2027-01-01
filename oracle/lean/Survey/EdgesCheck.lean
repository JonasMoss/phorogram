import Survey.Edges
import Penalised.Mean

/-! The hypotheses of `Survey.Edges` hold for f = ½ + x, and the axioms. Run with
`lake env lean oracle/lean/Survey/EdgesCheck.lean`. -/

open MeasureTheory Set Filter Survey
open scoped Topology ENNReal

/-- The uniform density of edges, for the regular grid. -/
theorem even_edges : EdgeDensity fun _ => 1 where
  integrable := integrableOn_const (by simp)
  nonneg := ae_of_all _ fun _ => zero_le_one
  mass := by simp

/-- I_5 is finite for ½ + x. -/
theorem line_sum : powerSum line 5 ≠ ⊤ := by
  rw [powerSum_eq line_density]
  exact OracleCount.EdgePlaces.edgeInt_of_pos (c := 1/2) line_density.h1 (by norm_num)
    fun x hx => by unfold line; linarith [hx.1]

example := bins_needed line_density line_notUniform
example := bins_limit line_density line_notUniform one_pos
example := best_menu line_density line_notUniform one_pos
example := (best_density line_density line_notUniform (by norm_num : (0:ℝ) < 5) one_pos).2 line_sum
example := bins_tail.choose_spec.2.total line_density line_notUniform line_sum
example := menus_tail.choose_spec.2.1.total line_density line_notUniform
  (powerSum_finite line_density (by norm_num) (by norm_num))
example := menu_order line_density line_notUniform

/-- The regular grid with about n^(1/3) cells. -/
example := menu_limit (G := fun n => ⌊(n:ℝ)^(1/3:ℝ)⌋₊) line_density line_notUniform even_edges one_pos
  (ae_of_all _ fun _ => le_rfl) one_pos
  ((tendsto_nat_floor_div_atTop (R := ℝ)).comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop))

/-- Menus with about n^(1/6) cells. -/
example := few_edges (K := fun n => ⌊(n:ℝ)^(1/6:ℝ)⌋₊) line_density
  (tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp tendsto_natCast_atTop_atTop)) (by
  have h := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/6 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  refine squeeze_zero' (.of_forall fun n => by positivity) ?_ h
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Function.comp_apply, div_le_iff₀ (by positivity), ← Real.rpow_add hn']
  norm_num
  exact Nat.floor_le (by positivity))

/-- There is a Brownian motion, so the two statements about the curves are not empty. -/
example := menu_curve OracleCount.Penalised.Local.wiener_brownian one_pos

#print axioms menu_curve
#print axioms bin_curve
#print axioms bins_needed
#print axioms bins_limit
#print axioms menu_limit
#print axioms best_menu
#print axioms best_density
#print axioms bins_tail
#print axioms menus_tail
#print axioms curves
#print axioms few_edges
#print axioms menu_order
