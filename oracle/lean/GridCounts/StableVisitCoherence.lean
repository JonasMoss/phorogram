module
public import GridCounts.StableVisitShare
import Mathlib.Tactic

/-! # Retained blocks with similar count shares in their subdivisions

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Discarding parents with large weighted variance loses at most the
total variance divided by the tolerance, even in absolute count.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def visitScatter (b : ℝ) (N M r : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m i : ℕ) :=
  ∑ a ∈ visitIndices b N r x j y m with a/M = i,
    visitWeight b N r x j y m a *
      (visitShare b N r x j y m a - visitShare b (N*M) r x j y m i)^2

def visitCoherent (b : ℝ) (N M r : ℕ) (s A c η : ℝ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  let I := visitIndices b (N*M) r x j y m
  let X := visitLoad b (N*M) r x j
  let Y := visitLoad b (N*M) r y m
  (visitRetained I X Y s A c).filter fun i =>
    visitScatter b N M r x j y m i ≤ η * visitWeight b (N*M) r x j y m i

def visitCoherentSum (b : ℝ) (N M r : ℕ) (s A c η : ℝ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  ∑ i ∈ visitCoherent b N M r s A c η x j y m,
    (visitLoad b (N*M) r y m i - visitLoad b (N*M) r x j i)

variable {b s A c η : ℝ} {N M r : ℕ} {x y : ℕ → ℝ} {j m : ℕ}

theorem visitScatter_sum_le (I : Finset ℕ) :
    ∑ i ∈ I, visitScatter b N M r x j y m i ≤ visitSpread b N M r x j y m := by
  let f (a : ℕ) := visitWeight b N r x j y m a *
    (visitShare b N r x j y m a - visitShare b (N*M) r x j y m (a/M))^2
  calc
    _ = ∑ i ∈ I, ∑ a ∈ visitIndices b N r x j y m with a/M = i, f a := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun a ha => ?_
      unfold f
      rw [(mem_filter.mp ha).2]
    _ ≤ _ := by
      refine sum_fiberwise_le_sum_of_sum_fiber_nonneg (g := fun a : ℕ => a/M)
        (f := f) fun _ _ => sum_nonneg fun a _ => ?_
      unfold f visitWeight visitLoad
      positivity

theorem visitCoherentSum_error (hη : 0 < η) :
    |visitBalance b (N*M) r s A c x j y m - visitCoherentSum b N M r s A c η x j y m| ≤
      visitSpread b N M r x j y m / η := by
  let I := visitIndices b (N*M) r x j y m
  let X := visitLoad b (N*M) r x j
  let Y := visitLoad b (N*M) r y m
  let R := visitRetained I X Y s A c
  let U := visitCoherent b N M r s A c η x j y m
  have hu : U ⊆ R := filter_subset _ _
  change |∑ i ∈ R, (Y i-X i) - ∑ i ∈ U, (Y i-X i)| ≤ _
  rw [← sum_sdiff hu,add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [le_div_iff₀ hη,sum_mul]
  refine (sum_le_sum ?_).trans (visitScatter_sum_le (R \ U))
  intro i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have hs : η * (X i + Y i) < visitScatter b N M r x j y m i :=
    lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hi,h⟩)
  have hab : |Y i-X i| ≤ X i+Y i := by
    have hx : 0 ≤ X i := Nat.cast_nonneg _
    have hy : 0 ≤ Y i := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hab hη.le).trans hs.le

theorem visitCoherent_children {i : ℕ} {d : ℝ} (hd : 0 < d)
    (hi : i ∈ visitCoherent b N M r s A c η x j y m) :
    ∑ a ∈ visitIndices b N r x j y m with a/M = i ∧
        d ≤ |visitShare b N r x j y m a - visitShare b (N*M) r x j y m i|,
        visitWeight b N r x j y m a ≤ η * visitWeight b (N*M) r x j y m i / d^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hd),sum_mul]
  refine le_trans ?_ (show visitScatter b N M r x j y m i ≤ _ from (mem_filter.mp hi).2)
  unfold visitScatter
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro a ha
    have h := (mem_filter.mp ha).2.2
    have h' := pow_le_pow_left₀ hd.le h 2
    rw [sq_abs] at h'
    exact mul_le_mul_of_nonneg_left h' (by unfold visitWeight visitLoad; positivity)
  · intro a ha
    obtain ⟨ha,h,_⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha,h⟩
  · intro a _ _
    unfold visitWeight visitLoad
    positivity

end OracleCount.GridCone
