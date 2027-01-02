module
public import GridCounts.StableVisitPartnerData
import Mathlib.Tactic

/-! # Uniform recovery of all marked witnesses

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The rate is chosen from the number of marks and the allowed misses.
Neither the size of a strip nor its number of contacts enters this
choice. Control the density cost after the strips are fixed.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_visit_partners {c C : ℝ} (hc₀ : 0 < c) (hC : 0 < C) :
    ∃ ρ > (0:ℝ), ∀ {α : Type*} [Fintype α] {k j m : ℕ} {u t D K J H κ ε : ℝ}
    (S : Set (Fin k)) (T : VisitChoice k j m α → VisitScheme k)
    (_ : ∀ a, (T a).sites ⊆ S)
    {A : VisitChoice k j m α → (Fin k → ℝ) → Finset (Fin k) → Prop}
    (_ : 0 < u) (_ : 0 < κ) (_ : 0 < H)
    (_ : 0 < t) (_ : ε ≤ ρ) (_ : (Fintype.card α:ℝ) ≤ exp (ρ*t))
    (_ : 4*J*κ*(H+κ) ≤ ρ*t)
    (_ : ∀ a P, MeasurableSet {v | A a v P})
    (_ : ∀ a w P, A a w P → (P.card:ℝ) ≤ C*t)
    (_ : ∀ a, ∀ v P, A a v P →
      let X := visitAnchorList u t (ε/21) S j v
      let Y := visitAnchorList u t (ε/21) S m v
      a.1 ∈ X ∧ a.2.1 ∈ Y ∧ (X.card:ℝ) ≤ exp (ε*t) ∧ (Y.card:ℝ) ≤ exp (ε*t))
    (_ : ∀ a, ∀ v P, A a v P → (T a).fits u D K J H κ v),
    let μ := normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)
    ∃ E : Set (Fin k → ℝ), MeasurableSet E ∧ μ.real E ≤ exp (-(ρ*t)) ∧
      ∀ z ∉ E, ∀ a P, A a z P →
        ∃ w R, A a w R ∧ (T a).partners D (c*t) z w P R := by
  obtain ⟨ρ,hρ,hr⟩ := visit_score_rate hc₀ (show 0 < 32*C by positivity)
  refine ⟨ρ,hρ,?_⟩
  intro α _ k j m u t D K J H κ ε S T hS A hu hκ hH ht he hn hd hA hc hm h μ
  let E := fun a => (T a).unpaired D (c*t) (A a)
  refine ⟨⋃ a, E a,MeasurableSet.iUnion (fun a =>
    (T a).unpaired_measurable _ _ (hA a)),?_,?_⟩
  · refine (visit_list_marked S T hS hu hκ hH (mul_pos hc₀ ht) (mul_pos hC ht)
      hA hc hm h).trans ?_
    rw [show 64*(C*t) = 2*(32*C*t) by ring]
    exact hr ht (Nat.cast_nonneg _) hn hd he
  intro z hz a P hp
  exact VisitScheme.has_partner (S:=T a) (D:=D) (b:=c*t) (fun he =>
    hz (Set.mem_iUnion.mpr ⟨a,he⟩)) hp

end OracleCount.GridCone
