module

public import Count.FreeMeas
public import Count.GridRange

/-! The two extremal occupied counts as the optimization tolerance decreases.
The count functions are real-valued for integration. -/

open MeasureTheory Set Filter
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount

variable {n : ℕ} {X : Fin n → ℝ} {k : ℕ}

def countMin (s : Finset ℕ) : ℝ := if h : s.Nonempty then (s.min' h:ℝ) else 0

def countMax (s : Finset ℕ) : ℝ := if h : s.Nonempty then (s.max' h:ℝ) else 0

def freeMinCount (X : Fin n → ℝ) : ℝ := countMin (limitCounts X)

def freeMaxCount (X : Fin n → ℝ) : ℝ := countMax (limitCounts X)

theorem free_counts_stable (X : Fin n → ℝ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, countMin (nearCounts X τ) = freeMinCount X ∧
      countMax (nearCounts X τ) = freeMaxCount X := by
  filter_upwards [nearCounts_stable X] with τ h
  exact ⟨congrArg countMin h,congrArg countMax h⟩

theorem freeMinCount_measurable (n : ℕ) : Measurable (freeMinCount (n:=n)) :=
  (measurable_of_countable countMin).comp (limitCounts_measurable n)

theorem freeMaxCount_measurable (n : ℕ) : Measurable (freeMaxCount (n:=n)) :=
  (measurable_of_countable countMax).comp (limitCounts_measurable n)

theorem free_counts_bounds (h : k ∈ limitCounts X) :
    freeMinCount X ≤ k ∧ (k:ℝ) ≤ freeMaxCount X := by
  have hs := limitCounts_nonempty X
  rw [freeMinCount,freeMaxCount,countMin,countMax,dite_eq_left hs,dite_eq_left hs]
  exact ⟨Nat.cast_le.mpr (Finset.min'_le _ k h),Nat.cast_le.mpr (Finset.le_max' _ k h)⟩

theorem free_counts_mem (X : Fin n → ℝ) :
    (∃ k ∈ limitCounts X, freeMinCount X = (k:ℝ)) ∧
    (∃ k ∈ limitCounts X, freeMaxCount X = (k:ℝ)) := by
  have hs := limitCounts_nonempty X
  exact ⟨⟨_,Finset.min'_mem _ hs,dite_eq_left hs⟩,⟨_,Finset.max'_mem _ hs,dite_eq_left hs⟩⟩

theorem free_counts_range (X : Fin n → ℝ) :
    0 ≤ freeMinCount X ∧ freeMinCount X ≤ freeMaxCount X ∧ freeMaxCount X ≤ n := by
  obtain ⟨⟨i,hi,h⟩,⟨j,hj,h'⟩⟩ := free_counts_mem X
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  exact ⟨(Nat.cast_nonneg i).trans_eq h.symm,h.trans_le (free_counts_bounds hi).2,
    h'.trans_le (Nat.cast_le.mpr hj')⟩

theorem free_counts_integrable (n : ℕ) :
    Integrable freeMinCount (iidLaw linearLaw n) ∧ Integrable freeMaxCount (iidLaw linearLaw n) := by
  constructor
  · refine Integrable.of_bound (freeMinCount_measurable n).aestronglyMeasurable n
      (ae_of_all _ fun X => ?_)
    obtain ⟨h,h',h''⟩ := free_counts_range X
    rw [Real.norm_of_nonneg h]
    exact h'.trans h''
  · refine Integrable.of_bound (freeMaxCount_measurable n).aestronglyMeasurable n
      (ae_of_all _ fun X => ?_)
    obtain ⟨h,h',h''⟩ := free_counts_range X
    rw [Real.norm_of_nonneg (h.trans h')]
    exact h''

theorem grid_eventually_between (X : Fin n → ℝ) :
    ∀ᶠ G : ℕ in atTop, freeMinCount X ≤ gridMinCount G X ∧ gridMaxCount G X ≤ freeMaxCount X := by
  filter_upwards [grid_eventually_in_limits X,eventually_gt_atTop 0] with G hall hG
  obtain ⟨B,C,hB,hC,hmin,hmax⟩ := gridCounts_attained X hG
  rw [hmin,hmax]
  exact ⟨(free_counts_bounds (hall B hB)).1,(free_counts_bounds (hall C hC)).2⟩

theorem freeMinCount_pos {i : Fin n} (hx : X i ∈ Ico (0:ℝ) 1) : 0 < freeMinCount X := by
  obtain ⟨k,hk,he⟩ := (free_counts_mem X).1
  obtain ⟨B,hB,_,rfl⟩ := mem_nearCounts.mp (mem_limitCounts.mp hk 1 zero_lt_one)
  obtain ⟨e,he',hi⟩ := hB.covers _ hx
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  rw [he,Nat.cast_pos,occupied,Finset.card_pos]
  refine ⟨e,Finset.mem_filter.mpr ⟨he',?_⟩⟩
  rw [sampleMass_card]
  exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)) (by positivity)

end OracleCount
