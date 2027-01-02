import Survey.FlatClass

/-! `Survey.flat_class` for concrete classes, and the axioms. Run with
`lake env lean oracle/lean/Survey/FlatClassCheck.lean`. -/

open MeasureTheory Set Filter
noncomputable section
namespace Survey

/-- One rule for p = 3/4, p = 1 and p = 2, with M = 2 and v = 1. -/
example : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ BestOnClass B (3/4) 2 1 (fun n => (n:ℝ)^(-(2/3):ℝ)) ∧
    BestOnClass B 1 2 1 (fun n => (n:ℝ)^(-(2/3):ℝ)) ∧ BestOnClass B 2 2 1 (fun n => (n:ℝ)^(-(2/3):ℝ)) := by
  obtain ⟨B, h, -, -, H⟩ := flat_class
  have := (H 2 1 one_lt_two one_pos).1
  exact ⟨B, h, this _ (by norm_num), this _ (by norm_num), this _ (by norm_num)⟩

/-- The classes are not empty: each contains a line that is not constant. -/
example {p : ℝ} (hp : 2/3 < p) : ∃ L, 0 < L ∧ RoughClass p 2 1 (slant L) :=
  let ⟨L, h, H, _⟩ := slant_class (by linarith : 0 < p) one_lt_two one_pos
  ⟨L, h, H⟩

/-- The mean loss at a line, where it is a usual integral. -/
example : ∃ L, 0 < L ∧ ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ ∃ A : ℝ, ∀ n : ℕ, 2 ≤ n →
    ∫ X, loss (slant L) (hist X (B n X)) ∂samples (slant L) n ≤ A * (n:ℝ)^(-(2/3):ℝ) := by
  obtain ⟨L, h, H, -⟩ := slant_class (p := 1) one_pos one_lt_two one_pos
  obtain ⟨B, h1, -, -, h4⟩ := flat_tree (lam := 2500) (K := 100) le_rfl le_rfl
  obtain ⟨A, -, hA⟩ := h4.sharp_class (by norm_num) (by norm_num) (p := 1) (by norm_num) two_pos one_pos
  exact ⟨L, h, B, h1, A, fun n hn => hA n hn _ H⟩

#print axioms flat_class
#print axioms FlatBound.sharp_class
#print axioms OracleCount.PrunedTree.Flat.bounded_flat
#print axioms OracleCount.PrunedTree.Flat.lower_order
end Survey
