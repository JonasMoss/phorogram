module
public import GridCounts.StableVisitListScore
public import GridCounts.StableVisitRecordGap
import Mathlib.Tactic

/-! # Counting optimal sections after selecting two lists of anchors

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Compute both scores at a single upper price. The only loss in the
gap is the possible reduction on the left when replacing all its
sections by other optimal sections at that price.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {ι α : Type*} [Fintype ι] [Fintype α] {k j m : ℕ} {u t D K J H κ ε : ℝ}

theorem visit_list_counts {b V η w : ℝ} (S : Set (Fin k)) (T : VisitChoice k j m α → VisitScheme k)
    (U : VisitChoice k j m α → ι → Set (Fin k))
    (hS : ∀ a, (T a).sites ⊆ S) (hd : ∀ a, Pairwise (fun l r => Disjoint (U a l) (U a r)))
    (Q : VisitChoice k j m α → ι → (Fin k → ℝ) → VisitEnds k)
    {E : VisitChoice k j m α → Set (Fin k → ℝ)} (hu : 0 < u) (hκ : 0 < κ) (hH : 0 < H)
    (hb : 0 < b) (hV : 0 < V)
    (hE : ∀ a, MeasurableSet (E a))
    (hm : ∀ a, ∀ v ∈ E a,
      let X := visitAnchorList u t (ε/21) S j v
      let Y := visitAnchorList u t (ε/21) S m v
      a.1 ∈ X ∧ a.2.1 ∈ Y ∧ (X.card:ℝ) ≤ exp (ε*t) ∧ (Y.card:ℝ) ≤ exp (ε*t))
    (h : ∀ a, ∀ v ∈ E a, (T a).fits u D K J H κ v)
    (hs : ∀ a, ∀ v ∈ E a, ∃ X Y : ι → ℕ,
      (∀ i, visitSection u w (Q a i ((T a).exterior v))
        (fun n => ((T a).record D (U a i) v n).1) (X i)) ∧
      (∀ i, visitSection u w (Q a i ((T a).exterior v))
        (fun n => ((T a).record D (U a i) v n).2) (Y i)) ∧
      b + η ≤ (∑ i, ((X i:ℝ) - Y i)) ∧ (∑ i, ((X i:ℝ) + Y i)^2) ≤ V ∧
      ∀ Z : ι → ℕ, (∀ i, Z i ∈ visitRecordBins u w (Q a i ((T a).exterior v))
        (fun n => ((T a).record D (U a i) v n).1) ∧ Z i ≤ X i) →
        (∑ i, ((X i:ℝ) - Z i)) ≤ η) :
    let μ := normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)
    μ.real (⋃ a, E a) ≤ (Fintype.card α:ℝ) *
      exp (4*J*κ*(H+κ) + 2*ε*t - b^2/(2*V)) := by
  let g := fun a i => VisitScheme.countScore u w (Q a i)
  have hbnd (a) (v) (he : v ∈ E a) :
      b ≤ ∑ i, (T a).scoreGap D (U a i) (g a i) v ∧
      (∑ i, ((T a).scoreGap D (U a i) (g a i) v)^2) ≤ V := by
    obtain ⟨X,Y,hx,hy,hg,hc,ha⟩ := hs a v he
    exact visit_count_score (Q:=Q a) (U:=U a) hx hy hg hc ha
  exact visit_list_score S T U hS hd g hu hκ hH hb hV hE hm h
    (fun a v he => (hbnd a v he).1) (fun a v he => (hbnd a v he).2)

end OracleCount.GridCone
