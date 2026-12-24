import SlopeSeries

/-! Audit of the series slopes. Run with `lake env lean oracle/lean/SlopeSeriesCheck.lean`. -/

open MeasureTheory Set Filter
open OracleCount OracleCount.GeneralPilot OracleCount.FrequencyRule OracleCount.SlopeSeries
open scoped Topology

#print axioms System.tail_small
#print axioms System.slope_lim
#print axioms series_consistent
#print axioms quad_bernstein
#print axioms quad_indep
#print axioms quad_system
#print axioms cos_system
#print axioms exists_quadLevel
#print axioms quad_fit
#print axioms quad_consistent
#print axioms many_consistent
#print axioms quad_budget
#print axioms quad_budget_mean
#print axioms quad_free

/-! The main theorem with the definitions written out. -/

noncomputable section

/-- The basis ψ = `quadBasis`: ψ_i is the residual of the i-th of 1, x, x², √2 cos πx,
√2 cos 2πx, ... on the earlier ψ, divided by its norm. -/
example (i : ℕ) (x : ℝ) : quadBasis i x =
    (quadCos i x - ∑ j ∈ Finset.range i, (∫ t in (0:ℝ)..1, quadCos i t * quadBasis j t) * quadBasis j x) /
      √(∫ y in (0:ℝ)..1, (quadCos i y -
        ∑ j ∈ Finset.range i, (∫ t in (0:ℝ)..1, quadCos i t * quadBasis j t) * quadBasis j y) ^ 2) :=
  congrFun (orthoOf_eq quadCos i) x

example (x : ℝ) (k : ℕ) : quadCos 0 x = 1 ∧ quadCos 1 x = x ∧ quadCos 2 x = x ^ 2 ∧
    quadCos (k+3) x = √2 * Real.cos (Real.pi * (k+1 : ℕ) * x) :=
  ⟨rfl, rfl, rfl, by simp [quadCos, cosB]⟩

/-- **Consistency.** f is a density in H¹[0,1], c > 0, and M minimizes
Σ_{1 ≤ k ≤ M+2} (1/n - Σ_{i ≠ j} ψ_k(X_i) ψ_k(X_j) / (n(n-1))) over M ≤ c n^{1/3}. -/
example {f : ℝ → ℝ} (h : H1Density f) {c : ℝ} (hc : 0 < c) (M : ∀ n : ℕ, (Fin n → ℝ) → ℕ)
    (hM : ∀ n X, M n X ≤ ⌊c * (n:ℝ)^(1/3:ℝ)⌋₊ ∧ ∀ j ≤ ⌊c * (n:ℝ)^(1/3:ℝ)⌋₊,
      ∑ k ∈ Finset.Icc 1 (M n X + 2), (1/(n:ℝ) - (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        quadBasis k (X p.1) * quadBasis k (X p.2)) / ((n:ℝ) * (n-1))) ≤
      ∑ k ∈ Finset.Icc 1 (j + 2), (1/(n:ℝ) - (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        quadBasis k (X p.1) * quadBasis k (X p.2)) / ((n:ℝ) * (n-1))))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => densLaw f).real {X | η < ∫ x in (0:ℝ)..1,
      (∑ k ∈ Finset.Icc 1 (M n X + 2), (∑ i, quadBasis k (X i)) / n * deriv (quadBasis k) x -
        deriv f x) ^ 2}) atTop (𝓝 0) :=
  (quad_consistent h hc (.of_forall fun n => ae_of_all _ fun X => hM n X)).2 η hη
