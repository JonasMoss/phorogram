module
public import GridCounts.StableVisitListBias
public import GridCounts.StableVisitScoreTail
import Mathlib.Tactic

/-! # Signed score differences with selected anchors

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use squared differences on the source sample to control the price of
recovering a mask at the destination. Pay for both lists at the end.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {ι α : Type*} [Fintype ι] [Fintype α] {k j m : ℕ} {u t D K J H κ ε : ℝ}

theorem visit_list_score {b V : ℝ} (S : Set (Fin k)) (T : VisitChoice k j m α → VisitScheme k)
    (U : VisitChoice k j m α → ι → Set (Fin k))
    (hS : ∀ a, (T a).sites ⊆ S) (hd : ∀ a, Pairwise (fun l r => Disjoint (U a l) (U a r)))
    (g : VisitChoice k j m α → ι → (Fin k → ℝ) → (Fin k → Option ℝ) → ℝ)
    {E : VisitChoice k j m α → Set (Fin k → ℝ)} (hu : 0 < u) (hκ : 0 < κ) (hH : 0 < H)
    (hb : 0 < b) (hV : 0 < V)
    (hE : ∀ a, MeasurableSet (E a))
    (hm : ∀ a, ∀ v ∈ E a,
      let X := visitAnchorList u t (ε/21) S j v
      let Y := visitAnchorList u t (ε/21) S m v
      a.1 ∈ X ∧ a.2.1 ∈ Y ∧ (X.card:ℝ) ≤ exp (ε*t) ∧ (Y.card:ℝ) ≤ exp (ε*t))
    (h : ∀ a, ∀ v ∈ E a, (T a).fits u D K J H κ v)
    (hs : ∀ a, ∀ v ∈ E a, b ≤ ∑ l, (T a).scoreGap D (U a l) (g a l) v)
    (hv : ∀ a, ∀ v ∈ E a, (∑ l, ((T a).scoreGap D (U a l) (g a l) v)^2) ≤ V) :
    let μ := normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)
    μ.real (⋃ a, E a) ≤ (Fintype.card α:ℝ) *
      exp (4*J*κ*(H+κ) + 2*ε*t - b^2/(2*V)) := by
  rw [add_sub_right_comm]
  refine visit_list_transfer (D:=D) S T U hS hu hE hm ?_
  intro a
  exact visit_score_tail (T a) (U a) (fun v l => (T a).scoreGap D (U a l) (g a l) v)
    hu hκ hH hb hV (hE a) (h a)
    (fun v he f l => (h a v he).score_swap (hd a) f l (g a l)) (hs a) (hv a)

/-- A fixed linear gap and a linear square budget leave room for the price
of selection and for the perturbation of the increment law. -/
theorem visit_score_rate {c B : ℝ} (hc : 0 < c) (hB : 0 < B) :
    ∃ ρ > (0:ℝ), ∀ {t A Δ ε : ℝ}, 0 < t → 0 ≤ A → A ≤ exp (ρ*t) →
      Δ ≤ ρ*t → ε ≤ ρ →
      A*exp (Δ+2*ε*t-(c*t)^2/(2*(B*t))) ≤ exp (-(ρ*t)) := by
  let ρ := c^2/(10*B)
  refine ⟨ρ,by unfold ρ; positivity,?_⟩
  intro t A Δ ε ht _ ha hd he
  refine (mul_le_mul_of_nonneg_right ha (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,show (c*t)^2/(2*(B*t)) = 5*ρ*t by unfold ρ; field_simp; ring]
  linarith only [hd,mul_le_mul_of_nonneg_right he ht.le]

end OracleCount.GridCone
