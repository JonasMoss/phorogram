import EdgePlaces.Short
import EdgePlaces.Share
import Mathlib.Tactic

/-! Audit of the best density of edges, of equal numbers of edges per natural length, and of the
sharing of a limited number of bins. Run with `lake env lean oracle/lean/EdgePlacesCheck.lean`. The
examples use the density 1/2 + x. -/

open MeasureTheory Set Filter
open OracleCount OracleCount.EdgePlaces OracleCount.GridGeneral OracleCount.GeneralPilot
open scoped ENNReal
noncomputable section

#print axioms edges_lower
#print axioms best_edges
#print axioms edgeInt_le_two
#print axioms edgeInt_five
#print axioms best_once
#print axioms equal_not_best
#print axioms kogure_not_best
#print axioms share_lower
#print axioms share_least
#print axioms share_equal

theorem ramp_low : ∀ x ∈ Icc (0:ℝ) 1, 1/2 ≤ density x := fun x hx => by
  unfold density; linarith [hx.1]

theorem ramp_not : ¬ ∀ x ∈ Icc (0:ℝ) 1, density x = 1 := fun h => by
  have := h 0 (by simp); norm_num [density] at this

/-- The density 1/2 + x meets the hypotheses of `best_edges` for every p > 0. -/
example {p l : ℝ} (hp : 0 < p) (hl : 0 < l) :
    Alloc (fun x => edgeW density p x / (edgeInt density p).toReal) ∧
    powerLoss density p l (fun x => edgeW density p x / (edgeInt density p).toReal) =
      ENNReal.ofReal (l^(-p)) * edgeInt density p ^ (1+p) ∧
    ∀ r, Alloc r → powerLoss density p l r = ENNReal.ofReal (l^(-p)) * edgeInt density p ^ (1+p) →
      r =ᵐ[unitVol] fun x => edgeW density p x / (edgeInt density p).toReal :=
  best_edges density_h1 ramp_not hp hl (edgeInt_of_pos density_h1 (by norm_num) ramp_low)

/-- For 1/2 + x no menu with Kogure's edges is the best one. -/
example {l : ℝ} (hl : 0 < l) : ∃ c > 0, ∃ ρ', Placement ρ' c ∧
    ENNReal.ofReal (placedConst density (deriv density) ρ' l) <
      placeRisk density (deriv density) (fun x => theta density x / ∫ y, theta density y ∂unitVol) l :=
  (kogure_not_best density_h1 ramp_not hl (theta_int density_h1 (by norm_num) ramp_low)).2

/-- G(1) for 1/2 + x is attained by a sharing. -/
example : ∃ r, Share density 1 r ∧
    ENNReal.ofReal (Budget.budgetG density 1) = shareLoss density r :=
  (share_least density_h1 one_pos).1
