module
public import GridCounts.StableVisitMarkedPartner
public import GridCounts.StableVisitListPartner
import Mathlib.Tactic

/-! # Exchanging selected knots of two reoptimized samples

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Only the size of the mark set enters the concentration exponent.
The number of candidates in a strip still affects the density cost,
which can be reduced after choosing the strips.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {α : Type*} [Fintype α] {k j m : ℕ} {u t D K J H κ ε : ℝ}

theorem visit_marked_bound {b V : ℝ} (S : VisitScheme k)
    {A : (Fin k → ℝ) → Finset (Fin k) → Prop} (hu : 0 < u) (hκ : 0 < κ) (hH : 0 < H)
    (hb : 0 < b) (hV : 0 < V) (hA : ∀ P, MeasurableSet {v | A v P})
    (hc : ∀ w P, A w P → (P.card:ℝ) ≤ V)
    (h : ∀ v P, A v P → S.fits u D K J H κ v) :
    let μ := normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)
    μ.real (S.unpaired D b A) ≤ exp (4*J*κ*(H+κ) - b^2/(64*V)) *
      μ.real (⋃ f, S.flipAt D f '' S.unpaired D b A) := by
  let T := fun f : Fin k → Bool => S.restrict (visitMask visitSingleton f)
  have hh := visit_image_sum (D:=D) T hu hκ hH (S.unpaired_measurable D b hA)
    (fun _ v hv => (h v hv.choose hv.choose_spec.1).restrict _)
    (fun w => S.unpaired_masks w D hb hV hc)
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at hh
  intro μ
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^k by positivity)
  refine hh.trans_eq ?_
  rw [sub_eq_add_neg,Real.exp_add]
  unfold T VisitScheme.flipAt
  ring

theorem visit_list_marked {b V : ℝ} (S : Set (Fin k)) (T : VisitChoice k j m α → VisitScheme k)
    (hS : ∀ a, (T a).sites ⊆ S)
    {A : VisitChoice k j m α → (Fin k → ℝ) → Finset (Fin k) → Prop}
    (hu : 0 < u) (hκ : 0 < κ) (hH : 0 < H)
    (hb : 0 < b) (hV : 0 < V)
    (hA : ∀ a P, MeasurableSet {v | A a v P})
    (hc : ∀ a w P, A a w P → (P.card:ℝ) ≤ V)
    (hm : ∀ a, ∀ v P, A a v P →
      let X := visitAnchorList u t (ε/21) S j v
      let Y := visitAnchorList u t (ε/21) S m v
      a.1 ∈ X ∧ a.2.1 ∈ Y ∧ (X.card:ℝ) ≤ exp (ε*t) ∧ (Y.card:ℝ) ≤ exp (ε*t))
    (h : ∀ a, ∀ v P, A a v P → (T a).fits u D K J H κ v) :
    let μ := normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)
    μ.real (⋃ a, (T a).unpaired D b (A a)) ≤ (Fintype.card α:ℝ) *
      exp (4*J*κ*(H+κ) + 2*ε*t - b^2/(64*V)) := by
  rw [add_sub_right_comm]
  refine visit_list_transfer (D:=D) S T (fun _ => visitSingleton) hS hu
    (fun a => (T a).unpaired_measurable D b (hA a)) ?_ ?_
  · rintro a v ⟨P,hp,_⟩
    exact hm a v P hp
  exact fun a => visit_marked_bound (T a) hu hκ hH hb hV (hA a) (hc a) (h a)

end OracleCount.GridCone
