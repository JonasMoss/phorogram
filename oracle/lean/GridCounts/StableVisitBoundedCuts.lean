module
public import GridCounts.StableVisitWidthLaw
public import GridCounts.StableVisitReturnCuts
import Mathlib.Tactic

/-! # Bound the count and all widths while removing every return

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Cut at low returns, at periodic knots of both paths and at
the starts of bins outside the prescribed width interval.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {ι : Type} [Fintype ι] {X Y : VisitSections ι} {Z : Finset ℝ} {W W' : ℝ → ℝ}
    {S : Set ℝ} {L b B E G F ζ M σ A η N T : ℝ}
    {Z' : Finset ℝ} {K t ρ d : ℝ} {P : ℕ}


def VisitSections.pieceWidths (X : VisitSections ι) (Z : Finset ℝ)
    (P : ℕ) (t d D : ℝ) : Prop :=
  ∀ i, (X.piece Z i).card ≤ P ∧ ∀ n ∈ X.piece Z i,
    d ≤ markWidth t X.x n ∧ markWidth t X.x n ≤ D

theorem visit_bounded_cuts_after (Z₁ : Finset ℝ)
    (hx : Route S 0 L X.x X.j) (hy : Route S 0 L Y.x Y.j)
    (hj : ∀ i, X.b i < X.j) (hm : ∀ i, Y.b i < Y.j)
    (ht : 0 < t) (hK : 0 < K) (hρ : 0 < ρ) (hd : 0 < d)
    (hP : 0 < P) (hp : K ≤ ρ*P) (hb : ρ*t ≤ b) (hz : (Z.card:ℝ)+Z₁.card ≤ b)
    (h₁ : visitWidthTest t K ρ d X.x X.j) (h₂ : visitWidthTest t K ρ d Y.x Y.j)
    (he : (∑ i, ((visitReturns W B 0 X Y Z i).card:ℝ)) ≤ 5*b) :
    ∃ Z' : Finset ℝ, Z ⊆ Z' ∧ Z₁ ⊆ Z' ∧ (Z'.card:ℝ) ≤ 12*b ∧
      X.pieceWidths Z' P t (d/2) (exp (K/ρ)) ∧ Y.pieceWidths Z' P t (d/2) (exp (K/ρ)) ∧
      ∀ i, visitReturns W B 0 X Y Z' i = ∅ := by
  obtain ⟨R,hR,hr⟩ := visit_return_cuts he
  obtain ⟨C,hC,hc⟩ := X.width_cuts hx hj ht hK hρ hd hP hp h₁.1 h₁.2
  obtain ⟨D,hD,hd'⟩ := Y.width_cuts hy hm ht hK hρ hd hP hp h₂.1 h₂.2
  let Z' := ((Z ∪ Z₁) ∪ R) ∪ (C ∪ D)
  have hZ : Z ⊆ Z' := subset_union_left.trans (subset_union_left.trans subset_union_left)
  refine ⟨Z',hZ,subset_union_right.trans (subset_union_left.trans subset_union_left),?_,hc Z' (subset_union_left.trans subset_union_right),
    hd' Z' (subset_union_right.trans subset_union_right),
    hr Z' hZ (subset_union_right.trans subset_union_left)⟩
  have hs := (Nat.cast_le (α:=ℝ)).mpr ((card_union_le ((Z ∪ Z₁) ∪ R) (C ∪ D)).trans
    (Nat.add_le_add ((card_union_le _ R).trans (Nat.add_le_add (card_union_le Z Z₁) le_rfl)) (card_union_le C D)))
  push_cast at hs
  unfold Z'
  linarith only [hs,hz,hR,hC,hD,hb]

theorem visit_bounded_cuts
    (hx : Route S 0 L X.x X.j) (hy : Route S 0 L Y.x Y.j)
    (hj : ∀ i, X.b i < X.j) (hm : ∀ i, Y.b i < Y.j)
    (ht : 0 < t) (hK : 0 < K) (hρ : 0 < ρ) (hd : 0 < d)
    (hP : 0 < P) (hp : K ≤ ρ*P) (hb : ρ*t ≤ b) (hz : (Z.card:ℝ) ≤ b)
    (h₁ : visitWidthTest t K ρ d X.x X.j) (h₂ : visitWidthTest t K ρ d Y.x Y.j)
    (he : (∑ i, ((visitReturns W B 0 X Y Z i).card:ℝ)) ≤ 5*b) :
    ∃ Z' : Finset ℝ, Z ⊆ Z' ∧ (Z'.card:ℝ) ≤ 12*b ∧
      X.pieceWidths Z' P t (d/2) (exp (K/ρ)) ∧ Y.pieceWidths Z' P t (d/2) (exp (K/ρ)) ∧
      ∀ i, visitReturns W B 0 X Y Z' i = ∅ := by
  obtain ⟨C,hC,_,h⟩ := visit_bounded_cuts_after ∅ hx hy hj hm ht hK hρ hd hP hp hb
    (by simpa using hz) h₁ h₂ he
  exact ⟨C,hC,h⟩

end OracleCount.GridCone
