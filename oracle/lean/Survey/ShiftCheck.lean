import Survey.Shift
import Survey.FlatPieces

/-! `Survey.shifted_pilot` for the uniform density and c = 100, and the axioms. For this density a closest histogram exists
for every sample in [0,1). Run with `lake env lean oracle/lean/Survey/ShiftCheck.lean`. -/

open MeasureTheory Set Survey

example {n : ℕ} (hn : 0 < n) {X : Sample n} (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) :
    ∃ B, Closest partitions (fun x => uniform x + 100) X B 0 ∧ loss uniform (hist X B) = oracle uniform X := by
  have hf : Density uniform := ⟨fun _ _ => zero_le_one, by simp [uniform],
    (LipschitzWith.const (1:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval,
    by simp [show deriv uniform = 0 from funext fun x => deriv_const x 1]⟩
  obtain ⟨B, hB, -⟩ := OracleCount.exists_finest hn hX
  obtain ⟨h1, h2⟩ := (bestPartition_iff (f := uniform)).mpr hB.1
  have h3 := (same_choice hn hX (g := uniform) (B := B) (memLp_const 1) 100 0).mpr ⟨h1, fun D hD => by
    simpa using h2 D hD⟩
  exact ⟨B, h3, (shifted_pilot hf hn hX 100 h3).1⟩

/-- The same for ½ + x, if a closest histogram exists. -/
example {n : ℕ} (hn : 0 < n) {X : Sample n} (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) {B : Bins}
    (hB : Closest partitions (fun x => line x + 100) X B 0) : loss line (hist X B) = oracle line X :=
  (shifted_pilot line_density hn hX 100 hB).1

#print axioms same_choice
#print axioms shifted_pilot
