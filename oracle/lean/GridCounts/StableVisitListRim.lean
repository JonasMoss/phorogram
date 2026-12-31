module
public import GridCounts.StableVisitRimTest
import Mathlib.Tactic

/-! # An exchange bound for optimal counts up to unmatched ends

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the same zero-price side as the reference for either sign of the
comparison. Both lists and group choices are charged as before.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {ι α : Type*} [Fintype ι] [Fintype α] {k j m : ℕ} {u t D K J H κ ε : ℝ}

theorem visit_list_rim {b V p σ : ℝ} {C : ℕ} (S : Set (Fin k)) (T : VisitChoice k j m α → VisitScheme k)
    (U : VisitChoice k j m α → ι → Set (Fin k))
    (hS : ∀ a, (T a).sites ⊆ S) (hd : ∀ a, Pairwise (fun l r => Disjoint (U a l) (U a r)))
    (Q : VisitChoice k j m α → ι → (Fin k → ℝ) → VisitEnds k)
    (hσ : |σ| ≤ 1) (hc : (Fintype.card ι:ℝ)*(2*C)^2 ≤ V)
    {E : VisitChoice k j m α → Set (Fin k → ℝ)} (hu : 0 < u) (hκ : 0 < κ) (hH : 0 < H)
    (hb : 0 < b) (hV : 0 < V)
    (hE : ∀ a, MeasurableSet (E a))
    (hm : ∀ a, ∀ v ∈ E a,
      let X := visitAnchorList u t (ε/21) S j v
      let Y := visitAnchorList u t (ε/21) S m v
      a.1 ∈ X ∧ a.2.1 ∈ Y ∧ (X.card:ℝ) ≤ exp (ε*t) ∧ (Y.card:ℝ) ≤ exp (ε*t))
    (h : ∀ a, ∀ v ∈ E a, (T a).fits u D K J H κ v)
    (hr : ∀ a, ∀ z ∈ E a, visitRimTest u p σ D b C (T a) (U a) (Q a) z) :
    let μ := normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)
    μ.real (⋃ a, E a) ≤ (Fintype.card α:ℝ) *
      exp (4*J*κ*(H+κ) + 2*ε*t - b^2/(2*V)) := by
  refine visit_list_score S T U hS hd
    (fun a i w => visitRimScore u p σ C (Q a i w)) hu hκ hH hb hV hE hm h
    (fun a z he => (hr a z he).gap hσ) ?_
  intro a z _
  refine le_trans ?_ hc
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  exact sq_le_sq.mpr ((visit_rim_gap_bound (T a) D u p hσ C (U a i) (Q a i) z).trans
    (le_abs_self _))

end OracleCount.GridCone
