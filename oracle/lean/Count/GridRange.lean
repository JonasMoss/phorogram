module

public import Count.GridSup
public import Count.Lower

/-! Measurable least and greatest occupied counts among all minimizers
on one grid. A zero-resolution grid has no admissible partition, and
both statistics are set to zero there. -/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

variable {n G : ℕ} {X : Fin n → ℝ} {B : Bins}

def gridMinCount (G : ℕ) (X : Fin n → ℝ) : ℝ :=
  if 0 < G then
    ⨅ B : ↥(gridPartitions G), if GridMinimizer X G B.val then (occupied X B.val:ℝ) else (n:ℝ)
  else 0

def gridMaxCount (G : ℕ) (X : Fin n → ℝ) : ℝ :=
  if 0 < G then
    ⨆ B : ↥(gridPartitions G), if GridMinimizer X G B.val then (occupied X B.val:ℝ) else 0
  else 0

theorem gridMinCount_measurable (n G : ℕ) : Measurable (gridMinCount (n:=n) G) := by
  unfold gridMinCount
  by_cases h : 0 < G
  · simp only [ite_eq_left h]
    exact Measurable.iInf fun B => Measurable.ite (measurableSet_gridMinimizer n B.property)
      (measurable_occupied n B.val) measurable_const
  · simp only [ite_eq_right h]
    exact measurable_const

theorem gridMaxCount_measurable (n G : ℕ) : Measurable (gridMaxCount (n:=n) G) := by
  unfold gridMaxCount
  by_cases h : 0 < G
  · simp only [ite_eq_left h]
    exact Measurable.iSup fun B => Measurable.ite (measurableSet_gridMinimizer n B.property)
      (measurable_occupied n B.val) measurable_const
  · simp only [ite_eq_right h]
    exact measurable_const

theorem gridCounts_attained (X : Fin n → ℝ) (hG : 0 < G) :
    ∃ Bmin Bmax, GridMinimizer X G Bmin ∧ GridMinimizer X G Bmax ∧
      gridMinCount G X = (occupied X Bmin:ℝ) ∧ gridMaxCount G X = (occupied X Bmax:ℝ) := by
  obtain ⟨C,D,hC,hD,he⟩ := grid_extrema X hG
  have : Nonempty ↥(gridPartitions G) := ⟨⟨C,mem_gridPartitions.mpr hC.valid⟩⟩
  refine ⟨C,D,hC,hD,?_,?_⟩
  · rw [gridMinCount, ite_eq_left hG]
    apply ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
    · intro B
      split
      next h => exact_mod_cast (he _ h).1
      next => exact_mod_cast hC.valid.occupied_le X
    · intro y hy
      refine ⟨⟨C,mem_gridPartitions.mpr hC.valid⟩,?_⟩
      simpa [hC] using hy
  · rw [gridMaxCount, ite_eq_left hG]
    apply ciSup_eq_of_forall_le_of_forall_lt_exists_gt
    · intro B
      split
      next h => exact_mod_cast (he _ h).2
      next => positivity
    · intro y hy
      refine ⟨⟨D,mem_gridPartitions.mpr hD.valid⟩,?_⟩
      simpa [hD] using hy

theorem GridMinimizer.gridCounts (h : GridMinimizer X G B) :
    gridMinCount G X ≤ (occupied X B:ℝ) ∧ (occupied X B:ℝ) ≤ gridMaxCount G X := by
  have hg : 0 < G := by
    by_contra! h0
    obtain ⟨e,he,_⟩ := h.valid.covers 0 ⟨le_rfl,zero_lt_one⟩
    obtain ⟨i,_,hi⟩ := (h.valid.knots _ he).2
    have hp := (h.valid.proper e he).1.trans_lt (h.valid.proper e he).2.1
    simp [hi, Nat.eq_zero_of_le_zero h0] at hp
  let i : ↥(gridPartitions G) := ⟨B,mem_gridPartitions.mpr h.valid⟩
  rw [gridMinCount, gridMaxCount, ite_eq_left hg, ite_eq_left hg]
  constructor
  · refine (ciInf_le (finite_range _).bddBelow i).trans ?_
    simp [i,h]
  · refine le_trans ?_ (le_ciSup (finite_range _).bddAbove i)
    simp [i,h]

theorem gridMinCount_nonneg (G : ℕ) (X : Fin n → ℝ) : 0 ≤ gridMinCount G X := by
  by_cases hg : 0 < G
  · obtain ⟨_,_,_,_,h,_⟩ := gridCounts_attained X hg
    exact h.ge.trans' (Nat.cast_nonneg _)
  · simp [gridMinCount,hg]

theorem gridMinCount_le_gridMaxCount (G : ℕ) (X : Fin n → ℝ) :
    gridMinCount G X ≤ gridMaxCount G X := by
  by_cases hg : 0 < G
  · obtain ⟨_,h⟩ := gridMinimizer_exists X hg
    exact h.gridCounts.1.trans h.gridCounts.2
  · simp [gridMinCount,gridMaxCount,hg]

theorem gridMaxCount_le_gridSup (G : ℕ) (X : Fin n → ℝ) :
    gridMaxCount G X ≤ gridSup X := by
  by_cases hg : 0 < G
  · obtain ⟨_,_,_,h,_,he⟩ := gridCounts_attained X hg
    exact he.trans_le h.le_gridSup
  · simpa [gridMaxCount,hg] using gridSup_nonneg X

theorem gridMaxCount_nonneg (G : ℕ) (X : Fin n → ℝ) : 0 ≤ gridMaxCount G X :=
  (gridMinCount_nonneg G X).trans (gridMinCount_le_gridMaxCount G X)

theorem gridMaxCount_integrable (n G : ℕ) :
    Integrable (gridMaxCount G) (iidLaw linearLaw n) := by
  apply Integrable.of_bound (gridMaxCount_measurable n G).aestronglyMeasurable (n:ℝ)
  refine ae_of_all _ fun X => ?_
  rw [Real.norm_of_nonneg (gridMaxCount_nonneg G X)]
  exact (gridMaxCount_le_gridSup G X).trans (gridSup_le_n X)

theorem gridMinCount_integrable (n G : ℕ) :
    Integrable (gridMinCount G) (iidLaw linearLaw n) := by
  apply Integrable.of_bound (gridMinCount_measurable n G).aestronglyMeasurable (n:ℝ)
  refine ae_of_all _ fun X => ?_
  rw [Real.norm_of_nonneg (gridMinCount_nonneg G X)]
  exact (gridMinCount_le_gridMaxCount G X).trans
    ((gridMaxCount_le_gridSup G X).trans (gridSup_le_n X))

/-- A common event for all sufficiently fine grids gives the same lower
bound in expectation even for the least occupied minimizer. -/
theorem gridMinCount_integral_lower {D c : ℝ} {E : Set (Fin n → ℝ)}
    (hc : 0 ≤ c) (hG : 0 < G) (hg : D*(n:ℝ)^2 ≤ G)
    (hm : MeasurableSet E) (hp : 1/2 ≤ (iidLaw linearLaw n).real E)
    (h : ∀ X ∈ E, LargeCounts X D c) :
    (c/2)*(n:ℝ)^(2/3:ℝ) ≤ ∫ X, gridMinCount G X ∂iidLaw linearLaw n := by
  let b := c*(n:ℝ)^(2/3:ℝ)
  have hb : 0 ≤ b := by unfold b; positivity
  have hle (X : Fin n → ℝ) : E.indicator (fun _ => b) X ≤ gridMinCount G X := by
    by_cases hx : X ∈ E
    · rw [indicator_of_mem hx]
      obtain ⟨C,_,hC,_,he,_⟩ := gridCounts_attained X hG
      exact ((h X hx).1 G hg C hC).trans_eq he.symm
    · rw [indicator_of_notMem hx]
      exact gridMinCount_nonneg G X
  refine le_trans ?_ (integral_mono ((integrable_const b).indicator hm)
    (gridMinCount_integrable n G) hle)
  rw [integral_indicator_const _ hm, smul_eq_mul]
  exact le_trans (by unfold b; exact le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hp hb)

end OracleCount
