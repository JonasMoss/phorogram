module
public import GridCounts.StableVisitPartner
public import GridCounts.StableVisitListScore
import Mathlib.Tactic

/-! # Finding a second sample with the same selected anchors

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Within every eligible label event the partner can satisfy all the same
selection conditions, even when these involve the entire sample. The
exponent depends on the number of movable heights, not the mesh size.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {α : Type*} [Fintype α] {k j m : ℕ} {u t D K J H κ ε : ℝ}


theorem visit_partner_bound {b : ℝ} (S : VisitScheme k)
    {E : Set (Fin k → ℝ)} (hu : 0 < u) (hκ : 0 < κ) (hH : 0 < H)
    (hb : 0 < b) (hJ : 0 < J) (hE : MeasurableSet E)
    (h : ∀ v ∈ E, S.fits u D K J H κ v) :
    let μ := normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)
    μ.real (S.noPartner D b E) ≤ exp (4*J*κ*(H+κ) - b^2/(2*J)) *
      μ.real (⋃ f, S.flipAt D f '' S.noPartner D b E) := by
  let T := fun f : Fin k → Bool => S.restrict (visitMask visitSingleton f)
  have hh := visit_image_sum (D:=D) T hu hκ hH (S.noPartner_measurable D b hE)
    (fun _ v hv => (h v hv.1).restrict _) (fun w => S.noPartner_masks w hu hb hJ h)
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at hh
  intro μ
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^k by positivity)
  refine hh.trans_eq ?_
  rw [sub_eq_add_neg,Real.exp_add]
  unfold T VisitScheme.flipAt
  ring

theorem visit_list_partner {b : ℝ} (S : Set (Fin k)) (T : VisitChoice k j m α → VisitScheme k)
    (hS : ∀ a, (T a).sites ⊆ S)
    {E : VisitChoice k j m α → Set (Fin k → ℝ)} (hu : 0 < u) (hκ : 0 < κ) (hH : 0 < H)
    (hb : 0 < b) (hJ : 0 < J)
    (hE : ∀ a, MeasurableSet (E a))
    (hm : ∀ a, ∀ v ∈ E a,
      let X := visitAnchorList u t (ε/21) S j v
      let Y := visitAnchorList u t (ε/21) S m v
      a.1 ∈ X ∧ a.2.1 ∈ Y ∧ (X.card:ℝ) ≤ exp (ε*t) ∧ (Y.card:ℝ) ≤ exp (ε*t))
    (h : ∀ a, ∀ v ∈ E a, (T a).fits u D K J H κ v) :
    let μ := normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)
    μ.real (⋃ a, (T a).noPartner D b (E a)) ≤ (Fintype.card α:ℝ) *
      exp (4*J*κ*(H+κ) + 2*ε*t - b^2/(2*J)) := by
  rw [add_sub_right_comm]
  refine visit_list_transfer (D:=D) S T (fun _ => visitSingleton) hS hu
    (fun a => (T a).noPartner_measurable D b (hE a))
    (fun a v hv => hm a v hv.1) ?_
  exact fun a => visit_partner_bound (T a) hu hκ hH hb hJ (hE a) (h a)

end OracleCount.GridCone
