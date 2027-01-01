import Survey.Attainment
import SmallClaims.Shift

/-! # A pilot need not be close to the density

A remark after Theorem 4.1 of oracle/survey.md. All histograms have the integral one. So a constant added to the pilot
changes no comparison. -/

open MeasureTheory Set
noncomputable section
namespace Survey
variable {n : ℕ} {f g : ℝ → ℝ} {τ : ℝ} {X : Sample n} {B : Bins}

/-- **A constant changes nothing.** For a sample in [0,1), the same histograms are closest to g + c as to g. -/
theorem same_choice (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hg : MemLp g 2 (volume.restrict (Icc 0 1)))
    (c τ : ℝ) : Closest partitions (fun x => g x + c) X B τ ↔ Closest partitions g X B τ := by
  have key (q : ℝ → ℝ) : Closest partitions q X B τ ↔ OracleCount.GeneralPilot.PilotNear q X B τ := by
    simp only [Closest, partitions, mem_ofPred_eq, OracleCount.GeneralPilot.PilotNear, isPartition_iff, loss_hist]
  rw [key, key]
  exact OracleCount.SmallClaims.near_shift hn hX (by rwa [unit_eq] at hg) c τ

/-- **The pilot f + c is perfect.** The histogram closest to it has the loss of the oracle, whatever c is. The squared
distance of this pilot to f is c². -/
theorem shifted_pilot (hf : Density f) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (c : ℝ)
    (hB : Closest partitions (fun x => f x + c) X B 0) :
    loss f (hist X B) = oracle f X ∧ loss f (fun x => f x + c) = c^2 := by
  have h := (same_choice hn hX (by rw [unit_eq]; exact OracleCount.GeneralPilot.h1_memLp hf.h1) c 0).mp hB
  have : Nonempty partitions := ⟨⟨B, h.1⟩⟩
  exact ⟨le_antisymm (le_ciInf fun D => by simpa using h.2 D.1 D.2) (best_le f X h.1), by simp [loss]⟩

end Survey
