module

public import Tolerance.WideWindow

/-! # Quiet cells of a small set, with the exponent 11/50

`good_energy` of `GridH1/VisitGood.lean` with the bound `wide_node` for the windows. -/

open MeasureTheory Set Real OracleCount.Dyadic OracleCount.GridH1
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance

/-- Quiet cells of S₀ with a knot, for all curves of energy at most 2 D at once. -/
theorem wide_good {A₀ : ℝ} (hA₀ : 0 ≤ A₀) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (n : ℕ) (T : ℝ) (d J : ℕ), 1 ≤ T → Scales n T d J → ∀ {f g : ℝ → ℝ}, Dens f g →
    ∀ D : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw f) n) →
    ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*T → ∀ m ≤ J, ∀ (S₀ : Finset ℕ) (μ s : ℝ), 0 < μ →
    (S₀.card:ℝ) ≤ μ*2^(d+m) → 1 ≤ s →
    ∃ U : (Fin n → ℝ) → ℝ, Integrable U (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ U X) ∧
      ∫ X, U X ∂iidLaw (densLaw f) n ≤ A*(s*(T*√((2:ℝ)^m)*μ^(11/50:ℝ))) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v : ℝ → ℝ, HasEnergyOn v 0 1 (2*D X) → ∀ S ⊆ S₀,
        (∀ k ∈ S, k < 2^(d+m) ∧ QuietAt s n T (times f X) (d+m) k ∧
          ∃ y ∈ Ioc (left (d+m) k) (right (d+m) k),
            √(n:ℝ)*v y = before (times f X) y - (n:ℝ)*y) → (S.card:ℝ) ≤ U X := by
  obtain ⟨M, hM, hnode⟩ := wide_node
  exact good_energy hA₀ (by norm_num) (by norm_num) hM hnode

end OracleCount.Tolerance
