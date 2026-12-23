module

public import PhiFinite.EndsAll
public import PhiFinite.RoundMove
public import PhiFinite.RoundMass
public import PhiFinite.BadCount

/-! # The ends of [0,1], from the rounding and the bad knots

`ends_core` with the statements on the mass of the knots and on the number of good knots. Its other
two hypotheses are `round_set` and `bad_round`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

theorem ends_of_round
    (round : ∃ K : ℝ, 0 < K ∧ ∀ e : ℝ, 0 < e → e ≤ 1 → ∃ Kₑ : ℝ, 0 < Kₑ ∧
      ∀ (δ : ℝ) (M : ℕ) (S A : Set ℕ) (g : ℕ → ℝ), 0 < δ → δ ≤ 1 → Even M → (∀ k ∈ S, Odd k) →
        (∀ k ∈ A, Odd k) → cost δ e (S ∪ A) M g ≤ cost δ e S M g +
          knotSum (chain δ e S M g) (open scoped Classical in fun i p j =>
            if p ∈ A then K * moveMain δ g i p j + Kₑ * moveRest δ g i p j else 0))
    (bad : ∀ e ζ : ℝ, 0 < e → e ≤ 1 → 0 < ζ →
      ∃ ρ σ U Y δ₀ L : ℝ, 0 < ρ ∧ 0 < σ ∧ 0 < U ∧ 0 < Y ∧ 0 < δ₀ ∧ 1 ≤ L ∧
      ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ), 0 < δ → δ ≤ δ₀ → Even M → L ≤ δ*M → (∀ k ∈ S, Odd k) →
        ∫⁻ g, ENNReal.ofReal (knotSum (chain δ e S M g) (open scoped Classical in fun i p j =>
          if GoodKnot δ ρ σ U Y g i p j then 0 else moveMain δ g i p j)) ∂gaussLaw ≤
            ENNReal.ofReal (ζ * √δ * (δ*M))) :
    EndsCore :=
  ends_core knot_mass move_mass rest_sum round bad good_count

end OracleCount.PhiFinite
