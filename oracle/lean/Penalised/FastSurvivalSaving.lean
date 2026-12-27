module
public import Penalised.FastSurvivalPilot
public import Penalised.FastRefreshPowers
import Mathlib.Tactic

/-! Combine a selection fraction and a prediction miss probability in the exact weighted cost needed by RefreshPowers.Local. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalSaving
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local SurvivalPilot SurvivalDyadic RefreshNormal RefreshPlan RefreshPilot PressureGrid RefreshBatch
open scoped Classical

variable {m : ℕ} {κ δ : Type} [Fintype δ] {q J : ℕ} {M T : ℝ}
  (G : Grid m) (Y : Frame (Axis m) m) (hm : 0 ≤ M)
  (P : Plan m κ) (j : κ) (s : δ → ℕ) (S : Draw m → Finset δ)
  {d p a C k u : ℝ} {E : Set (Draw m)}

/-- The contribution is bounded by the miss probability times the square
root of the maximum selected fraction. Neither needs to be independent
of the observed counts. -/
theorem saving (hb : Budget q J M T) (hc : Covers G Y hm P j s S q J)
    (hd : 0 ≤ d) (hs : ∀ x, ((S x).card:ℝ) ≤ d^2 * Fintype.card δ)
    (hp : 0 < p) (hmiss : (joint (Axis m)).real E * d ≤ p^(-a))
    (hsize : Fintype.card δ * (q:ℝ) ≤ C*k^2) (hu : C * SurvivalPilot.cost T ≤ u) :
    (joint (Axis m)).real E * RefreshRetention.expected P j ≤ k^2 * (u * p^(-a)) := by
  have w := fraction G Y hm P j s S hb hc hd hs
  have ht : 0 ≤ SurvivalPilot.cost T := sqrt_nonneg _
  apply le_trans (mul_le_mul_of_nonneg_left w (measureReal_nonneg (s := E)))
  calc
    _ = ((joint (Axis m)).real E*d) * (Fintype.card δ * (q:ℝ)) * SurvivalPilot.cost T := by ring
    _ ≤ p^(-a) * (C*k^2) * SurvivalPilot.cost T :=
      mul_le_mul_of_nonneg_right (mul_le_mul hmiss hsize (by positivity) (by positivity)) ht
    _ = k^2 * ((C * SurvivalPilot.cost T) * p^(-a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (by positivity))
      (sq_nonneg _)

theorem selected (hb : Budget q J M T) (hc : Covers G Y hm P j s S q J)
    (hp : 0 < p) (hs : ∀ x, ((S x).card:ℝ) ≤ p^(-(2*a)) * Fintype.card δ)
    (hsize : Fintype.card δ * (q:ℝ) ≤ C*k^2) (hu : C * SurvivalPilot.cost T ≤ u) (E : Set (Draw m)) :
    (joint (Axis m)).real E * RefreshRetention.expected P j ≤ k^2 * (u * p^(-a)) := by
  refine saving G Y hm P j s S hb hc (d := p^(-a)) (by positivity) ?_ hp ?_ hsize hu
  · intro x
    rw [← rpow_mul_natCast hp.le,show -a*(↑(2:ℕ):ℝ) = -(2*a) by push_cast; ring]
    exact hs x
  exact mul_le_of_le_one_left (by positivity) measureReal_le_one

theorem predicted (hb : Budget q J M T) (hc : Covers G Y hm P j s S q J)
    (hp : 0 < p) (hmiss : (joint (Axis m)).real E ≤ p^(-a))
    (hsize : Fintype.card δ * (q:ℝ) ≤ C*k^2) (hu : C * SurvivalPilot.cost T ≤ u) :
    (joint (Axis m)).real E * RefreshRetention.expected P j ≤ k^2 * (u * p^(-a)) := by
  refine saving G Y hm P j s S hb hc zero_le_one ?_ hp (by simpa) hsize hu
  intro x
  simpa using Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_univ (S x))

theorem cost_power (ht : 0 ≤ T) :
    SurvivalPilot.cost T = √(10*constant^4) * T ^ ((7:ℝ)/2) := by
  rw [SurvivalPilot.cost, Real.sqrt_mul (by positivity),Real.sqrt_eq_rpow (T^7),← Real.rpow_natCast_mul ht]
  push_cast
  ring_nf

end OracleCount.Penalised.Extreme.Fast.SurvivalSaving
