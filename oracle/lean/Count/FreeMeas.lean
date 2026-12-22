module

public import Count.FreeCounts
public import Count.ApproxGrid

/-! A strict loss sublevel can be tested on the countable family of all grid
partitions. The approximating grid may depend on the sample. -/

open MeasureTheory Set Filter
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount

variable {n : ℕ} {X : Fin n → ℝ} {v τ : ℝ} {k : ℕ}

theorem freeLoss_lt_grid : freeLoss X < v ↔
    ∃ i : GridCandidate, totalLoss X i.2.val < v := by
  constructor
  · intro h
    obtain ⟨B,hB,hv⟩ := freeLoss_lt_iff.mp h
    obtain ⟨G,C,hC,_,hl⟩ := (hB.approx_grid X hv).exists
    exact ⟨⟨G,⟨C,mem_gridPartitions.mpr hC⟩⟩,hl⟩
  · rintro ⟨i,hi⟩
    exact (freeLoss_le X (mem_gridPartitions.mp i.2.property)).trans_lt hi

theorem freeLoss_measurable (n : ℕ) : Measurable (freeLoss (n:=n)) := by
  apply measurable_of_Iio
  intro v
  have h : freeLoss (n:=n) ⁻¹' Iio v =
      ⋃ i : GridCandidate, {X | totalLoss X i.2.val < v} := by
    ext X
    simp only [mem_preimage,mem_Iio,freeLoss_lt_grid,mem_iUnion,mem_ofPred_eq]
  rw [h]
  exact MeasurableSet.iUnion fun i => measurableSet_lt
    ((mem_gridPartitions.mp i.2.property).measurable_totalLoss n) measurable_const

theorem mem_nearCounts_grid : k ∈ nearCounts X τ ↔
    ∃ i : GridCandidate, totalLoss X i.2.val < freeLoss X + τ ∧ occupied X i.2.val = k := by
  constructor
  · intro h
    obtain ⟨B,hB,hv,rfl⟩ := mem_nearCounts.mp h
    obtain ⟨G,C,hC,he,hl⟩ := (hB.approx_grid X hv).exists
    exact ⟨⟨G,⟨C,mem_gridPartitions.mpr hC⟩⟩,hl,he⟩
  · rintro ⟨i,hi,he⟩
    exact mem_nearCounts.mpr ⟨_,(mem_gridPartitions.mp i.2.property).free,hi,he⟩

theorem nearCounts_measurable (n : ℕ) (τ : ℝ) :
    Measurable (fun X : Fin n → ℝ => nearCounts X τ) := by
  apply measurable_finset_iff.mpr
  intro k
  apply measurableSet_setOfPred.mp
  have h : {X : Fin n → ℝ | k ∈ nearCounts X τ} =
      ⋃ i : GridCandidate, {X | totalLoss X i.2.val < freeLoss X + τ} ∩
        {X | (occupied X i.2.val:ℝ) = k} := by
    ext X
    simp [mem_nearCounts_grid]
  rw [h]
  exact MeasurableSet.iUnion fun i => (measurableSet_lt
    ((mem_gridPartitions.mp i.2.property).measurable_totalLoss n)
    ((freeLoss_measurable n).add measurable_const)).inter
    (measurableSet_eq_fun (measurable_occupied n i.2.val) measurable_const)

theorem limitCounts_measurable (n : ℕ) : Measurable (limitCounts (n:=n)) := by
  apply measurable_finset_iff.mpr
  intro k
  apply measurableSet_setOfPred.mp
  have h : {X : Fin n → ℝ | k ∈ limitCounts X} =
      ⋂ j : ℕ, {X | k ∈ nearCounts X (1/((j:ℝ)+1))} := by
    ext X
    simp only [mem_ofPred_eq,mem_limitCounts,mem_iInter]
    constructor
    · exact fun h j => h _ (by positivity)
    · intro h τ hτ
      obtain ⟨j,hj⟩ := exists_nat_one_div_lt hτ
      exact nearCounts_mono hj.le (h j)
  rw [h]
  exact MeasurableSet.iInter fun j => measurableSet_setOfPred.mpr
    (measurable_finset_iff.mp (nearCounts_measurable n _) k)

/-- Uniformity over all ties, for a fixed sample. -/
theorem grid_eventually_in_limits (X : Fin n → ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ B, GridMinimizer X G B → occupied X B ∈ limitCounts X := by
  obtain ⟨τ,he,hτ⟩ := ((nearCounts_stable X).and self_mem_nhdsWithin).exists
  obtain ⟨C,hC,hv⟩ := freeLoss_lt_iff.mp (lt_add_of_pos_right (freeLoss X) hτ)
  filter_upwards [hC.approx_grid X hv] with G hg
  obtain ⟨D,hD,_,hl⟩ := hg
  intro B hB
  rw [← he]
  exact mem_nearCounts.mpr ⟨B,hB.valid.free,by linarith only [hl,hB.bound D hD],rfl⟩

end OracleCount
