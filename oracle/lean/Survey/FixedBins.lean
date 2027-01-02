import Survey.Attainment
import FixedLink.Hindsight

/-! # Hindsight with a fixed number of bins

Section 6 of oracle/survey.md. Fix the number K of bins. Then f itself has a best histogram with at most K bins, and for
large n the best one for the sample is hardly better.

* `best_cuts`: there is a best histogram of f itself.
* `hindsight_gain`: what hindsight gains is at most the sum of its heights, divided by n. -/

open MeasureTheory Set
noncomputable section
namespace Survey
open OracleCount.FactorFour.FixedLink
variable {n K : ℕ} {f : ℝ → ℝ} {B : Bins}

/-- The average of f over the bin e. -/
def average (f : ℝ → ℝ) (e : ℝ × ℝ) : ℝ := (∫ x in e.1..e.2, f x) / (e.2 - e.1)

/-- The histogram of f itself: its height on a bin is the average of f there. -/
def histOf (f : ℝ → ℝ) (B : Bins) (x : ℝ) : ℝ := ∑ e ∈ B, (Ico e.1 e.2).indicator (fun _ => average f e) x

/-- B has at most K bins, and no histogram of f itself with at most K bins has a smaller loss. -/
def BestFor (f : ℝ → ℝ) (K : ℕ) (B : Bins) : Prop :=
  B ∈ atMost K ∧ ∀ D ∈ atMost K, loss f (histOf f B) ≤ loss f (histOf f D)

theorem histOf_loss (f : ℝ → ℝ) (B : Bins) : loss f (histOf f B) = stepLoss f B (mean f) := by
  simp only [loss, stepLoss, sub_sq_comm (histOf f B _)]; rfl

theorem BestFor.loss_eq (h : BestFor f K B) : loss f (histOf f B) = bestLoss f K := by
  have : Nonempty {B : Bins // OracleCount.FreePartition B ∧ B.card ≤ K} :=
    ⟨⟨B, isPartition_iff.mp h.1.1, h.1.2⟩⟩
  rw [histOf_loss]
  refine le_antisymm (le_ciInf fun D => ?_) (bestLoss_mean f (isPartition_iff.mp h.1.1) h.1.2)
  simpa only [histOf_loss] using h.2 D.1 ⟨isPartition_iff.mpr D.2.1, D.2.2⟩

/-- **There is a best histogram of f itself** with at most K ≥ 1 bins. -/
theorem best_cuts (hf : Density f) (hK : 0 < K) : ∃ B, BestFor f K B := by
  obtain ⟨t, ht⟩ := exists_square hf.h1 hK
  refine ⟨binsOf t, ⟨isPartition_iff.mpr (binsOf_free ht.1), binsOf_card t⟩, fun D hD => ?_⟩
  rw [histOf_loss, histOf_loss, binsOf_loss ht.1, ← bestLoss_eq hf.h1 hK ht]
  exact bestLoss_mean f (isPartition_iff.mp hD.1) hD.2

/-- **With a fixed number of bins hindsight gains little.** Let B be the bins of a best histogram of f itself with at
most K bins. Take the least loss over all histograms of the sample with at most K bins, chosen with f known. Its mean is
at least the loss of the histogram of f. It is larger by at most the sum of the heights of that histogram, divided
by n. -/
theorem hindsight_gain (hf : Density f) (hn : 0 < n) (hB : BestFor f K B) :
    0 ≤ (∫ X : Sample n, best (atMost K) f X ∂samples f n) - loss f (histOf f B) ∧
    (∫ X : Sample n, best (atMost K) f X ∂samples f n) - loss f (histOf f B) ≤ (∑ e ∈ B, average f e) / n := by
  have h := hindsight hf.h1 hn (isPartition_iff.mp hB.1.1) hB.1.2 (by rw [← histOf_loss, hB.loss_eq])
  rw [hB.loss_eq, samples_eq]
  simp only [best_atMost]
  rw [div_eq_inv_mul, ← one_div]
  exact h

end Survey
