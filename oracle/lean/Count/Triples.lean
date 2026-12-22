module

public import Count.Bridge

/-! Flatten a sequence of triples of elementary moves into a single path.
The four sums are additive across triples, including the empty path. -/

open Finset
noncomputable section
@[expose] public section
namespace OracleCount

private def tripleAt {α : Type*} (f g h : ℕ → α) (k : ℕ) : α :=
  if k % 3 = 0 then f (k/3) else if k % 3 = 1 then g (k/3) else h (k/3)

private lemma tripleAt_zero {α : Type*} (f g h : ℕ → α) (i : ℕ) :
    tripleAt f g h (3*i) = f i := by
  simp [tripleAt, show 3*i%3 = 0 by omega, show 3*i/3 = i by omega]

private lemma tripleAt_one {α : Type*} (f g h : ℕ → α) (i : ℕ) :
    tripleAt f g h (3*i + 1) = g i := by
  simp [tripleAt, show (3*i+1)%3 = 1 by omega, show (3*i+1)/3 = i by omega]

private lemma tripleAt_two {α : Type*} (f g h : ℕ → α) (i : ℕ) :
    tripleAt f g h (3*i + 2) = h i := by
  simp [tripleAt, show (3*i+2)%3 = 2 by omega, show (3*i+2)/3 = i by omega]

private lemma triple_cases {n : ℕ} (P : ℕ → Prop)
    (h₀ : ∀ i < n, P (3*i)) (h₁ : ∀ i < n, P (3*i+1)) (h₂ : ∀ i < n, P (3*i+2)) :
    ∀ k < 3*n, P k := by
  intro k hk
  let i := k / 3
  have hi : i < n := by unfold i; omega
  rcases (show k = 3*i ∨ k = 3*i+1 ∨ k = 3*i+2 by unfold i; omega) with h|h|h
  · rw [h]; exact h₀ i hi
  · rw [h]; exact h₁ i hi
  · rw [h]; exact h₂ i hi

private lemma sum_triples (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (3*n), f k =
      ∑ i ∈ range n, (f (3*i) + f (3*i+1) + f (3*i+2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3*(n+1) = 3*n+2+1 by omega, sum_range_succ, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    simp only [add_assoc]

/-- Assemble three successive moves per subinterval. The intermediate
states and the next subinterval's starting state are specified explicitly. -/
theorem triples_path (n : ℕ) (m₀ m₁ m₂ : ℕ → Tube.Move)
    (z₀ z₁ z₂ : ℕ → ℝ → ℝ) (X₀ X₁ X₂ : ℕ → ℝ) {ε a : ℝ} (he : 0 < ε) (ha : ε ≤ a)
    (h₀ : ∀ i < n, X₁ i = Tube.advance ε (X₀ i) (m₀ i))
    (h₁ : ∀ i < n, X₂ i = Tube.advance ε (X₁ i) (m₁ i))
    (h₂ : ∀ i < n, X₀ (i+1) = Tube.advance ε (X₂ i) (m₂ i))
    (c₀ : ∀ i < n, Tube.close a ε (X₀ i) (z₀ i) (m₀ i))
    (c₁ : ∀ i < n, Tube.close a ε (X₁ i) (z₁ i) (m₁ i))
    (c₂ : ∀ i < n, Tube.close a ε (X₂ i) (z₂ i) (m₂ i)) :
    ∃ p : Tube.Path ε, p.a = a ∧ p.X 0 = X₀ 0 ∧ p.X p.n = X₀ n ∧
      (∑ i ∈ range p.n, Tube.variation (p.m i)) =
        (∑ i ∈ range n, (Tube.variation (m₀ i) + Tube.variation (m₁ i) +
          Tube.variation (m₂ i))) ∧
      p.total = (∑ i ∈ range n, (Tube.budget ε (m₀ i) + Tube.budget ε (m₁ i) +
          Tube.budget ε (m₂ i))) ∧
      p.integral = (∑ i ∈ range n, (Tube.comp a ε (X₀ i) (m₀ i) +
          Tube.comp a ε (X₁ i) (m₁ i) + Tube.comp a ε (X₂ i) (m₂ i))) ∧
      p.ratio * a = ∑ i ∈ range n, (Tube.mass a ε (z₀ i) (m₀ i) +
          Tube.mass a ε (z₁ i) (m₁ i) + Tube.mass a ε (z₂ i) (m₂ i)) := by
  let m := tripleAt m₀ m₁ m₂
  let z := tripleAt z₀ z₁ z₂
  let X := tripleAt X₀ X₁ X₂
  have hstep : ∀ k < 3*n, X (k+1) = Tube.advance ε (X k) (m k) := by
    apply triple_cases
    · intro i hi
      simpa only [X, m, tripleAt_zero, tripleAt_one] using h₀ i hi
    · intro i hi
      simpa only [X, m, tripleAt_one, tripleAt_two] using h₁ i hi
    · intro i hi
      rw [show 3*i + 2 + 1 = 3*(i+1) by omega]
      simpa only [X, m, tripleAt_zero, tripleAt_two] using h₂ i hi
  have hclose : ∀ k < 3*n, Tube.close a ε (X k) (z k) (m k) := by
    apply triple_cases
    · intro i hi
      simpa only [X, z, m, tripleAt_zero] using c₀ i hi
    · intro i hi
      simpa only [X, z, m, tripleAt_one] using c₁ i hi
    · intro i hi
      simpa only [X, z, m, tripleAt_two] using c₂ i hi
  let p : Tube.Path ε := ⟨a, 3*n, m, X, z, ha, hstep, hclose⟩
  refine ⟨p, rfl, rfl, tripleAt_zero _ _ _ _, ?_, ?_, ?_, ?_⟩
  · simp only [p, sum_triples, m, tripleAt_zero, tripleAt_one, tripleAt_two]
  · simp only [p, Tube.Path.total, sum_triples, m, tripleAt_zero, tripleAt_one, tripleAt_two]
  · simp only [p, Tube.Path.integral, sum_triples, X, m, tripleAt_zero, tripleAt_one, tripleAt_two]
  · simp only [p, Tube.Path.ratio, div_mul_cancel₀ _ (he.trans_le ha).ne', sum_triples,
      z, m, tripleAt_zero, tripleAt_one, tripleAt_two]

end OracleCount
