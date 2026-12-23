module

public import GridGeneral.Basic

/-! # The two extreme counts on a grid, for a general density

`gridMinOf f G X` and `gridMaxOf f G X` (in `GridGeneral/Basic`) are the least and the greatest
numbers of occupied bins among the exact minimizers of ∫ (H - f)² over partitions with knots in
{0, 1/G, ..., 1}. Here: both are attained, measurable, bounded by n, and depend on f on [0,1] only. -/

open MeasureTheory Set Filter
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open GeneralPilot SharpRisk GridGeneral
variable {f f' g : ℝ → ℝ} {n G : ℕ} {X : Fin n → ℝ} {B : Bins}

/-- Some partition on the grid is a minimizer. -/
theorem gridFit_exists (f : ℝ → ℝ) (X : Fin n → ℝ) (hG : 0 < G) : ∃ B, GridFit f X G B := by
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image (gridPartitions G) (histLoss f X)
    ⟨_, mem_gridPartitions.mpr (unit_partition hG)⟩
  exact ⟨B, mem_gridPartitions.mp hB, fun C hC => hmin C (mem_gridPartitions.mpr hC)⟩

theorem gridFit_pos (h : GridFit f X G B) : 0 < G := by
  by_contra! h0
  obtain ⟨e, he, -⟩ := h.1.covers 0 ⟨le_rfl, zero_lt_one⟩
  obtain ⟨i, -, hi⟩ := (h.1.knots _ he).2
  have hp := (h.1.proper e he).1.trans_lt (h.1.proper e he).2.1
  simp [hi, Nat.eq_zero_of_le_zero h0] at hp

/-- Every minimizer has a count between the two extremes. -/
theorem gridFit_between (h : GridFit f X G B) :
    gridMinOf f G X ≤ occupied X B ∧ (occupied X B : ℝ) ≤ gridMaxOf f G X := by
  let i : ↥(gridPartitions G) := ⟨B, mem_gridPartitions.mpr h.1⟩
  constructor
  · refine (ciInf_le (finite_range _).bddBelow i).trans ?_
    simp [i, h]
  · refine le_trans ?_ (le_ciSup (finite_range _).bddAbove i)
    simp [i, h]

/-- Both extremes are attained. -/
theorem counts_attained (f : ℝ → ℝ) (X : Fin n → ℝ) (hG : 0 < G) :
    ∃ B C, GridFit f X G B ∧ GridFit f X G C ∧
      gridMinOf f G X = occupied X B ∧ gridMaxOf f G X = occupied X C := by
  obtain ⟨D, hD⟩ := gridFit_exists f X hG
  have hne : Nonempty ↥(gridPartitions G) := ⟨⟨D, mem_gridPartitions.mpr hD.1⟩⟩
  have h1 : ((gridPartitions G).filter (GridFit f X G)).Nonempty :=
    ⟨D, Finset.mem_filter.mpr ⟨mem_gridPartitions.mpr hD.1, hD⟩⟩
  obtain ⟨B, hB, hBm⟩ := Finset.exists_min_image _ (occupied X) h1
  obtain ⟨C, hC, hCm⟩ := Finset.exists_max_image _ (occupied X) h1
  have hB' := (Finset.mem_filter.mp hB).2
  have hC' := (Finset.mem_filter.mp hC).2
  refine ⟨B, C, hB', hC', le_antisymm (gridFit_between hB').1 (le_ciInf fun E => ?_),
    le_antisymm (ciSup_le fun E => ?_) (gridFit_between hC').2⟩
  · split
    next h => exact_mod_cast hBm _ (Finset.mem_filter.mpr ⟨E.2, h⟩)
    next => exact_mod_cast hB'.1.occupied_le X
  · split
    next h => exact_mod_cast hCm _ (Finset.mem_filter.mpr ⟨E.2, h⟩)
    next => positivity

theorem gridMinOf_zero (f : ℝ → ℝ) (X : Fin n → ℝ) (h : ¬ 0 < G) :
    gridMinOf f G X = 0 ∧ gridMaxOf f G X = 0 := by
  have : IsEmpty ↥(gridPartitions G) := by
    refine ⟨fun B => h ?_⟩
    have hB := mem_gridPartitions.mp B.2
    obtain ⟨e, he, -⟩ := hB.covers 0 ⟨le_rfl, zero_lt_one⟩
    obtain ⟨i, hi, hi'⟩ := (hB.knots _ he).2
    have hp := (hB.proper e he).1.trans_lt (hB.proper e he).2.1
    by_contra h0
    have : G = 0 := by omega
    simp [hi', this] at hp
  exact ⟨Real.iInf_of_isEmpty _, Real.iSup_of_isEmpty _⟩

theorem counts_range (f : ℝ → ℝ) (G : ℕ) (X : Fin n → ℝ) :
    0 ≤ gridMinOf f G X ∧ gridMinOf f G X ≤ gridMaxOf f G X ∧ gridMaxOf f G X ≤ n := by
  by_cases hG : 0 < G
  · obtain ⟨B, C, hB, hC, h1, h2⟩ := counts_attained f X hG
    refine ⟨h1.symm ▸ Nat.cast_nonneg _, (gridFit_between hB).1.trans (gridFit_between hB).2, ?_⟩
    rw [h2]; exact_mod_cast hC.1.occupied_le X
  · obtain ⟨h1, h2⟩ := gridMinOf_zero f X hG
    rw [h1, h2]; exact ⟨le_rfl, le_rfl, Nat.cast_nonneg _⟩

theorem measurableSet_gridFit (hf : Continuous f) (n : ℕ) (hB : B ∈ gridPartitions G) :
    MeasurableSet {X : Fin n → ℝ | GridFit f X G B} := by
  have h1 := mem_gridPartitions.mp hB
  have h2 : {X : Fin n → ℝ | GridFit f X G B} =
      ⋂ C : ↥(gridPartitions G), {X | lossOf f X B ≤ lossOf f X C.val} := by
    ext X
    simp only [mem_iInter, mem_ofPred_eq, GridFit]
    refine ⟨fun h C => ?_, fun h => ⟨h1, fun C hC => ?_⟩⟩
    · rw [← h1.histLoss_cont X hf, ← (mem_gridPartitions.mp C.2).histLoss_cont X hf]
      exact h.2 _ (mem_gridPartitions.mp C.2)
    · rw [h1.histLoss_cont X hf, hC.histLoss_cont X hf]
      exact h ⟨C, mem_gridPartitions.mpr hC⟩
  rw [h2]
  exact MeasurableSet.iInter fun C => measurableSet_le (measurable_lossOf h1 hf n)
    (measurable_lossOf (mem_gridPartitions.mp C.2) hf n)

theorem counts_measurable (hf : Continuous f) (n G : ℕ) :
    Measurable (gridMinOf (n := n) f G) ∧ Measurable (gridMaxOf (n := n) f G) := by
  constructor
  · unfold gridMinOf
    exact Measurable.iInf fun B => Measurable.ite (measurableSet_gridFit hf n B.2)
      (measurable_occupied n B.val) measurable_const
  · unfold gridMaxOf
    exact Measurable.iSup fun B => Measurable.ite (measurableSet_gridFit hf n B.2)
      (measurable_occupied n B.val) measurable_const

theorem counts_integrable (h : Dens f g) (n G : ℕ) :
    Integrable (gridMinOf f G) (iidLaw (densLaw f) n) ∧
      Integrable (gridMaxOf f G) (iidLaw (densLaw f) n) := by
  have := h.prob
  obtain ⟨h1, h2⟩ := counts_measurable h.cont n G
  constructor
  · refine Integrable.of_bound h1.aestronglyMeasurable n (ae_of_all _ fun X => ?_)
    obtain ⟨a, b, c⟩ := counts_range f G X
    rw [Real.norm_of_nonneg a]; exact b.trans c
  · refine Integrable.of_bound h2.aestronglyMeasurable n (ae_of_all _ fun X => ?_)
    obtain ⟨a, b, c⟩ := counts_range f G X
    rw [Real.norm_of_nonneg (a.trans b)]; exact c

/-- Only the values of f on [0,1] matter. -/
theorem counts_congr (h : ∀ x ∈ Icc (0:ℝ) 1, f x = f' x) :
    gridMinOf (n := n) f G = gridMinOf f' G ∧ gridMaxOf (n := n) f G = gridMaxOf f' G := by
  have hl (X : Fin n → ℝ) (B : Bins) : histLoss f X B = histLoss f' X B := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [h x hx]
  have hF (X : Fin n → ℝ) (B : Bins) : GridFit f X G B ↔ GridFit f' X G B := by
    simp only [GridFit, hl]
  constructor <;> funext X
  · unfold gridMinOf; simp only [hF]
  · unfold gridMaxOf; simp only [hF]

/-- A minimizer in terms of the loss written as a sum over the bins. -/
theorem gridFit_lossOf (hf : Continuous f) (h : GridFit f X G B) {C : Bins}
    (hC : PartitionOn (OnGrid G) C) : lossOf f X B ≤ lossOf f X C := by
  rw [← h.1.histLoss_cont X hf, ← hC.histLoss_cont X hf]; exact h.2 C hC

end OracleCount.GridH1
