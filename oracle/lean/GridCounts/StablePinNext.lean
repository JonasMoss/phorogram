module
public import GridCounts.StableSlideTriangle
import Mathlib.Tactic

/-! # One nonnegative increment per prescribed site

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Insert sites from right to left. For each insertion the only
relevant interval is the prefix ending at the next site, or the
right endpoint when this is the first insertion.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def pinNext (A : Finset ℝ) (r a : ℝ) :=
  (insert r (A.filter (a < ·))).min' (insert_nonempty _ _)

def pinToll (S : Set ℝ) (l a b : ℝ) (F : ℝ → ℝ → ℝ) :=
  segmentValue S l a F + segmentValue S a b F - segmentValue S l b F

variable {A : Finset ℝ} {a b l r : ℝ} {S : Set ℝ}

theorem pinNext_mem (A : Finset ℝ) (r a : ℝ) :
    pinNext A r a = r ∨ (pinNext A r a ∈ A ∧ a < pinNext A r a) :=
  (mem_insert.mp (min'_mem _ (insert_nonempty r (A.filter (a < ·))))).imp_right mem_filter.mp

theorem pinNext_le (h : b = r ∨ b ∈ A ∧ a < b) : pinNext A r a ≤ b :=
  min'_le _ _ (mem_insert.mpr (h.imp_right mem_filter.mpr))

theorem pinNext_last (ha : ∀ z ∈ A, z < b) (r : ℝ) : pinNext (insert b A) r b = r := by
  rcases pinNext_mem (insert b A) r b with h|⟨h,hb⟩
  · exact h
  rcases mem_insert.mp h with he|he
  · exact (hb.ne he.symm).elim
  exact (hb.not_ge (ha _ he).le).elim

theorem pinNext_insert (ha : ∀ z ∈ A, z < b) (hb : b ≤ r) (h : a ∈ A) :
    pinNext (insert b A) r a = pinNext A b a := by
  apply le_antisymm
  · rcases pinNext_mem A b a with he|⟨he,hgt⟩
    · rw [he]
      exact pinNext_le (.inr ⟨mem_insert_self _ _,ha _ h⟩)
    exact pinNext_le (.inr ⟨mem_insert_of_mem he,hgt⟩)
  · rcases pinNext_mem (insert b A) r a with he|⟨he,hgt⟩
    · rw [he]
      exact (pinNext_le (.inl rfl)).trans hb
    rcases mem_insert.mp he with he|he
    · exact pinNext_le (.inl he)
    exact pinNext_le (.inr ⟨he,hgt⟩)

theorem pinToll_nonneg (hs : (S ∩ Icc l r).Finite) (hl : l ∈ S) (hr : r ∈ S)
    (ha : ∀ z ∈ A, z ∈ S ∩ Icc l r) (h : a ∈ A) (F : ℝ → ℝ → ℝ) :
    0 ≤ pinToll S l a (pinNext A r a) F := by
  have he := pinNext_le (A:=A) (a:=a) (r:=r) (.inl rfl)
  have hm : pinNext A r a ∈ S ∧ a ≤ pinNext A r a := by
    rcases pinNext_mem A r a with h₁|⟨h₁,h₂⟩
    · rw [h₁]
      exact ⟨hr,(ha _ h).2.2⟩
    exact ⟨(ha _ h₁).1,h₂.le⟩
  refine sub_nonneg.mpr (segmentValue_triangle (hs.subset ?_) hl hm.1
    ⟨(ha _ h).1,(ha _ h).2.1,hm.2⟩ F)
  exact Set.inter_subset_inter_right _ (Set.Icc_subset_Icc le_rfl he)

end OracleCount.GridCone
