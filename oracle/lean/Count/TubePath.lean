module

public import Count.Region
public import Count.BufferTubes

/-! Increments of the rescaled path are measurable in their own interval. -/

open MeasureTheory Set ProbabilityTheory Real Filter
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount

def batchZ (n : ℕ) (T : ℝ) (w : Batch) (t : ℝ) :=
  ((∑ i, if w.2 i ≤ t/T then (1:ℝ) else 0) - (n:ℝ)*(t/T))/T

abbrev zone (T a b : ℝ) := Ioc (a/T) (b/T)
abbrev batchLaw (n : ℕ) := poissonSample uniformTime n

variable {n : ℕ} {T a b : ℝ}

theorem batchZ_sample (n : ℕ) (T : ℝ) (X : Fin n → ℝ) :
    batchZ n T (sampleTimes n X) = blockCenter X T := rfl

theorem batchZ_inc (hT : 0 < T) (hn : (n:ℝ) = T^3) (hab : a ≤ b) (w : Batch) :
    batchZ n T w b - batchZ n T w a =
      ((countIn (zone T a b) w:ℝ) - T^2*(b-a))/T := by
  have hs : (countIn (zone T a b) w:ℝ) =
      (∑ i, if w.2 i ≤ b/T then (1:ℝ) else 0) - ∑ i, if w.2 i ≤ a/T then (1:ℝ) else 0 := by
    rw [countIn, Nat.cast_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have := div_le_div_of_nonneg_right hab hT.le
    simp only [zone, mem_Ioc]
    split_ifs <;> norm_num <;> grind
  rw [batchZ,batchZ,hs,hn]
  have eq (t : ℝ) : T^3 * (t/T) = T^2*t := by field_simp
  rw [eq,eq,← sub_div]
  ring

end OracleCount
