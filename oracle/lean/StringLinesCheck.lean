import StringLines.Mean
import Mathlib.Tactic

/-! Audit of the bound for the mean number of faces of a convex minorant, with an example. Run with
`lake env lean oracle/lean/StringLinesCheck.lean`. The example is the uniform density. -/

open MeasureTheory Set
open OracleCount.StringSlope OracleCount.StringLines
open scoped ENNReal
noncomputable section

#print axioms face_count
#print axioms face_region

/-- Five uniform observations, all in [0,1], and the faces with a mean gap between 1/10 and 1/5. -/
example : ∫⁻ y in region 5 (Icc 0 1) 0 4, sampleFaces 1 (Ioo (1/10) (1/5)) 0 4 y *
      ∏ l, (Icc (0:ℝ) 1).indicator 1 (y l) ≤
    ∑ j ∈ Finset.Icc 1 (labels 5 0 4).length, ENNReal.ofReal (1/j) *
      ∫⁻ y in region 5 (Icc 0 1) 0 4 ∩ {y | FirstGaps 1 (Ioo (1/10) (1/5)) 0 4 j y},
        ∏ l, (Icc (0:ℝ) 1).indicator 1 (y l) := by
  have hR : MeasurableSet (region 5 (Icc (0:ℝ) 1) 0 4) := by
    have e : region 5 (Icc (0:ℝ) 1) 0 4 = (⋂ i : Fin 5, ⋂ j : Fin 5, ⋂ _ : i < j, {y | y i < y j}) ∩
        ⋂ l : Fin 5, {y | y l ∈ Icc (0:ℝ) 1 ↔ 0 ≤ l.val ∧ l.val ≤ 4} := by
      ext y; simp only [region, StrictMono, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [e]
    exact (MeasurableSet.iInter fun i => .iInter fun j => .iInter fun _ =>
      measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)).inter
      (.iInter fun l => (measurable_pi_apply l measurableSet_Icc).iff (.const _))
  exact face_region one_ne_zero measurableSet_Ioo
    (measurable_one.indicator measurableSet_Icc) (c := 1)
    (fun x hx => by rw [indicator_of_mem hx]; rfl) 0 4 hR
