module
public import GridCounts.StableThinTurn
public import GridCounts.StableSteep
public import GridCounts.StableDeleteTest
import Mathlib.Tactic

/-! # Partition a family of missing knots by the deletion threshold

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Besides the exceptional triples there are just two possibilities.
One is charged inside coarse bins and the other to the fine edges.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

open Finset

variable {W : ℝ → ℝ} {s d : ℝ} {x y : ℕ → ℝ} {j m : ℕ}

theorem delete_cover (W : ℝ → ℝ) (s d : ℝ) (x : ℕ → ℝ) (j : ℕ)
    (y : ℕ → ℝ) (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((missedKnots y m x j).filter P).card ≤
      ((thinKnots W s d x j y m).filter P).card + (steepKnots W s d y m).card +
        (deleteExceptions W s d y m).card := by
  refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  intro i hi
  obtain ⟨hi,hP⟩ := mem_filter.mp hi
  have hi' := (mem_filter.mp hi).2.1
  have hr : i ∈ range (m-1) := mem_range.mpr (by omega)
  by_cases h : deleteTest W s d (y i) (y (i+1)) (y (i+2))
  · exact mem_union_right _ (mem_filter.mpr ⟨hr,h⟩)
  unfold deleteTest at h
  push Not at h
  rcases h with ⟨hl,hr',hv⟩
  apply Finset.mem_union_left
  rcases lt_abs.mp hv with ht|ht
  · exact mem_union_right _ (mem_filter.mpr ⟨hr,hl.le,hr'.le,by linarith only [ht]⟩)
  · exact mem_union_left _ (mem_filter.mpr
      ⟨mem_filter.mpr ⟨hi,hl.le,hr'.le,by linarith only [ht]⟩,hP⟩)

theorem delete_count {s d γ : ℝ} {P : ℕ → Prop} [DecidablePred P]
    (hs : 0 < s) (hd : 0 < d)
    (hthin : s^2*d*(((thinKnots W s d x j y m).filter P).card:ℝ) ≤ 16*γ)
    (hsteep : ((steepKnots W s d y m).card:ℝ)*s^2*d ≤ 2*γ) :
    (((missedKnots y m x j).filter P).card:ℝ) ≤
      (deleteExceptions W s d y m).card + 18*γ/(s^2*d) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (delete_cover W s d x j y m P)
  push_cast at h
  refine h.trans ?_
  rw [add_comm _ (↑(deleteExceptions W s d y m).card : ℝ)]
  exact add_le_add le_rfl ((le_div_iff₀ (by positivity)).mpr (by linarith only [hthin,hsteep]))

end OracleCount.GridCone
