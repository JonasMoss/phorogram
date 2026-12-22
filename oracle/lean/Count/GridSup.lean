module

public import Count.Fit
public import Count.UniformTime

/-! Supremum of the occupied counts over all grid sizes and all tied
minimizers. The count is bounded by the sample size, including with ties. -/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

variable {n G : ℕ} {X : Fin n → ℝ} {B : Bins}

/-- Choose one observation from each occupied bin. The assignment is
injective because distinct half-open bins are disjoint. -/
theorem PartitionOn.occupied_le {allowed : ℝ → Prop} (h : PartitionOn allowed B)
    (X : Fin n → ℝ) : occupied X B ≤ n := by
  let S := B.filter fun e => 0 < sampleMass X e.1 e.2
  have exists_index (e : ↥S) : ∃ i, X i ∈ Ico e.val.1 e.val.2 := by
    have hpos := (Finset.mem_filter.mp e.property).2
    rw [sampleMass_card] at hpos
    by_contra! hnone
    simp [hnone] at hpos
  choose f hf using exists_index
  have hi : Function.Injective f := by
    intro e g heq
    apply Subtype.ext
    by_contra hne
    have hd := h.disjoint (Finset.mem_filter.mp e.property).1 (Finset.mem_filter.mp g.property).1 hne
    exact disjoint_left.mp hd (hf e) (heq.symm ▸ hf g)
  change S.card ≤ n
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hi

theorem measurable_sampleMass (n : ℕ) (l r : ℝ) :
    Measurable (fun X : Fin n → ℝ => sampleMass X l r) := by
  unfold sampleMass
  exact (Finset.measurable_sum _ fun i _ =>
    Measurable.ite ((measurable_pi_apply i) measurableSet_Ico) measurable_const measurable_const).div_const _

theorem measurable_occupied (n : ℕ) (B : Bins) :
    Measurable (fun X : Fin n → ℝ => (occupied X B : ℝ)) := by
  unfold occupied
  simp_rw [← Finset.sum_boole]
  exact Finset.measurable_sum _ fun e _ =>
    Measurable.ite (measurableSet_lt measurable_const (measurable_sampleMass n _ _))
      measurable_const measurable_const

theorem PartitionOn.measurable_totalLoss {allowed : ℝ → Prop} (h : PartitionOn allowed B)
    (n : ℕ) : Measurable (fun X : Fin n → ℝ => totalLoss X B) := by
  unfold totalLoss sampleLoss
  apply Finset.measurable_sum
  intro e he
  simp_rw [binLoss_eq (h.proper e he).2.1]
  exact measurable_const.add (((measurable_sampleMass n _ _).sub measurable_const).pow_const
    (2:ℕ) |>.div_const _)

theorem measurableSet_gridMinimizer (n : ℕ) (hb : B ∈ gridPartitions G) :
    MeasurableSet {X : Fin n → ℝ | GridMinimizer X G B} := by
  have hB := mem_gridPartitions.mp hb
  have heq : {X : Fin n → ℝ | GridMinimizer X G B} =
      ⋂ C : ↥(gridPartitions G), {X | totalLoss X B ≤ totalLoss X C.val + 0} := by
    ext X
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun h C => h.bound C.val (mem_gridPartitions.mp C.property),
      fun h => ⟨hB, fun C hc => h ⟨C, mem_gridPartitions.mpr hc⟩⟩⟩
  rw [heq]
  exact MeasurableSet.iInter fun C => measurableSet_le (hB.measurable_totalLoss n)
    (((mem_gridPartitions.mp C.property).measurable_totalLoss n).add measurable_const)

/-- Countable enumeration of the candidates across all grid sizes. -/
abbrev GridCandidate := Σ G : ℕ, ↥(gridPartitions G)

/-- A nonminimizer contributes zero to the supremum. -/
def gridScore (i : GridCandidate) (X : Fin n → ℝ) : ℝ :=
  if GridMinimizer X i.1 i.2.val then (occupied X i.2.val:ℝ) else 0

def gridSup (X : Fin n → ℝ) : ℝ := ⨆ i : GridCandidate, gridScore i X

theorem gridSup_measurable (n : ℕ) : Measurable (gridSup (n:=n)) := by
  unfold gridSup gridScore
  exact Measurable.iSup fun i => Measurable.ite (measurableSet_gridMinimizer n i.2.property)
    (measurable_occupied n i.2.val) measurable_const

theorem GridMinimizer.le_gridSup (h : GridMinimizer X G B) :
    (occupied X B:ℝ) ≤ gridSup X := by
  have hb : BddAbove (range (fun i : GridCandidate => gridScore i X)) := by
    refine ⟨(n:ℝ),?_⟩
    rintro _ ⟨i,rfl⟩
    change gridScore i X ≤ n
    unfold gridScore
    split
    next hm => exact_mod_cast hm.valid.occupied_le X
    next => positivity
  let i : GridCandidate := ⟨G,B,mem_gridPartitions.mpr h.valid⟩
  have hscore : gridScore i X = (occupied X B:ℝ) := ite_eq_left h
  exact hscore.ge.trans (le_ciSup hb i)

theorem gridSup_nonneg (X : Fin n → ℝ) : 0 ≤ gridSup X := by
  obtain ⟨B,h⟩ := gridMinimizer_exists X Nat.one_pos
  exact (Nat.cast_nonneg _).trans h.le_gridSup

theorem gridSup_le {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ G B, GridMinimizer X G B → (occupied X B:ℝ) ≤ C) : gridSup X ≤ C := by
  have : Nonempty GridCandidate :=
    ⟨⟨1,_,mem_gridPartitions.mpr (unit_partition Nat.one_pos)⟩⟩
  unfold gridSup
  apply ciSup_le
  intro i
  unfold gridScore
  split
  next hm => exact h _ _ hm
  next => exact hc

theorem gridSup_le_n (X : Fin n → ℝ) : gridSup X ≤ n :=
  gridSup_le (Nat.cast_nonneg _) fun _ _ h => by exact_mod_cast h.valid.occupied_le X

end OracleCount
