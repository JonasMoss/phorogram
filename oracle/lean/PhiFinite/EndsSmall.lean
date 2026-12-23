module

public import PhiFinite.EndsRound
public import PhiFinite.RoundSet
public import PhiFinite.BadRound

/-! # The two ends of the interpolation

See `oracle/notes/phi-law-finite.md`, 9.4. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- The ends of [0,1], for a fixed e. θ₀ depends on e. -/
theorem ends_small : ∀ e ε : ℝ, 0 < e → e ≤ 1 → 0 < ε →
    ∃ θ₀ δ₀ L : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1/2 ∧ 0 < δ₀ ∧ 1 ≤ L ∧ ∀ (δ : ℝ) (N m : ℕ), 0 < δ → δ ≤ δ₀ →
      0 < N → Even N → L ≤ δ*(N*m : ℕ) →
        let F := fun T => meanCost δ e (odds N T) (N*m)
        winMean m θ₀ F - F ∅ ≤ ε * √δ * (δ*(N*m : ℕ)) ∧
          F (Finset.range m) - winMean m (1 - θ₀) F ≤ ε * √δ * (δ*(N*m : ℕ)) :=
  ends_small_of (ends_of_round round_set bad_round)

/-- The ends of [0,1] for all small e, with one θ₀ that depends on ε only. -/
theorem ends_small_all : ∀ ε : ℝ, 0 < ε → ∃ θ₀ e₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1/2 ∧ θ₀ ≤ ε ∧
    0 < e₀ ∧ e₀ ≤ 1 ∧ ∃ δ₀ L : ℝ, 0 < δ₀ ∧ 1 ≤ L ∧ ∀ (e δ : ℝ) (N m : ℕ), 0 < e → e ≤ e₀ →
      0 < δ → δ ≤ δ₀ → 0 < N → Even N → L ≤ δ*(N*m : ℕ) →
        let F := fun T => meanCost δ e (odds N T) (N*m)
        winMean m θ₀ F - F ∅ ≤ ε * √δ * (δ*(N*m : ℕ)) ∧
          F (Finset.range m) - winMean m (1 - θ₀) F ≤ ε * √δ * (δ*(N*m : ℕ)) :=
  ends_small_all_of (ends_of_round round_set bad_round)

end OracleCount.PhiFinite
