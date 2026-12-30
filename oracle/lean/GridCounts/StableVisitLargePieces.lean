module
public import GridCounts.StableVisitPieceCard
public import GridCounts.StableVisitPieceMarks
public import GridCounts.StableVisitLargeTerms
import Mathlib.Tactic

/-! # Extracting large count differences on individual pieces

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Charge the absolute cutoff once per nonzero contribution and the
relative cutoff once per surviving vertex. Neither uses the count cap.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {ι : Type} [Fintype ι] {k : ℕ} {S : VisitScheme k} {U : ι → Set (Fin k)}
    {u D K v T b σ N C M η : ℝ} {P R : Finset (Fin k)} {z w : Fin k → ℝ}

def visitPieceWeight (A : VisitSections ι) (B : VisitSections ι) (Z : Finset ℝ)
    (s : ι × VisitRegion Z) : ℝ := ((A.piece Z s).card:ℝ) + (B.piece Z s).card

def VisitWitness.largePieces (X : VisitWitness S U u D D K v T z P)
    (Y : VisitWitness S U u D D K v T w R) (b σ M η N : ℝ) : Prop :=
  ∃ Z₀ : Finset ℝ, (Z₀.card:ℝ) < b ∧ X.agree Y Z₀ ∧
    ∀ Z, X.refines Y Z₀ Z → (Z.card:ℝ) ≤ b →
    ∀ g, X.remainder Y Z g →
      N ≤ ∑ s with M < σ*g s ∧ η * visitPieceWeight X.left Y.right Z s < σ*g s, σ*g s

theorem VisitWitness.remainder_support (X : VisitWitness S U u D D K v T z P)
    (Y : VisitWitness S U u D D K v T w R)
    {Z : Finset ℝ} {g : ι × VisitRegion Z → ℝ} (h : X.remainder Y Z g) :
    (univ.filter (fun i => g i ≠ 0)).card ≤ 2*(Fintype.card ι + Z.card) := by
  let A := univ.filter fun s => (X.left.piece Z s).Nonempty
  let B := univ.filter fun s => (Y.right.piece Z s).Nonempty
  have hs : univ.filter (fun i => g i ≠ 0) ⊆ A ∪ B := by
    intro s hs
    by_contra hn
    have hx : X.left.piece Z s = ∅ := not_nonempty_iff_eq_empty.mp
      (fun hh => hn (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hh⟩)))
    have hy : Y.right.piece Z s = ∅ := not_nonempty_iff_eq_empty.mp
      (fun hh => hn (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hh⟩)))
    apply (mem_filter.mp hs).2
    have hh := (h s).abs_le
    simpa [hx,hy] using hh
  obtain ⟨_,hx⟩ := X.source
  obtain ⟨_,_,hy⟩ := Y.rival
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add
    (X.left.piece_card hx X.markLeft.1 (fun i => (X.markLeft.2 i).2.1) Z)
    (Y.right.piece_card (hy.route rfl rfl) Y.markRight.1 (fun i => (Y.markRight.2 i).2.1) Z)))

theorem VisitWitness.large_pieces (X : VisitWitness S U u D D K v T z P)
    (Y : VisitWitness S U u D D K v T w R)
    (h : X.largeRemainder Y b σ N)
    (hb : (Fintype.card ι:ℝ) ≤ b) (hp : (P.card:ℝ) ≤ C) (hr : (R.card:ℝ) ≤ C)
    (hM : 0 ≤ M) (hη : 0 ≤ η) :
    X.largePieces Y b σ M η (N - 4*b*M - η*(2*C)) := by
  obtain ⟨Z₀,h₀,he,hh⟩ := h
  refine ⟨Z₀,h₀,he,?_⟩
  intro Z hs hz g hg
  have hc : ((univ.filter fun i => g i ≠ 0).card:ℝ) ≤ 4*b := by
    have hh := Nat.cast_le (α:=ℝ) |>.mpr (X.remainder_support Y hg)
    push_cast at hh
    linarith only [hh,hb,hz]
  refine visit_large_relative (w:=visitPieceWeight X.left Y.right Z) hM hη hc
    (fun s => by unfold visitPieceWeight; positivity) ?_ (hh Z hs g hg)
  obtain ⟨_,hx⟩ := X.source
  obtain ⟨_,_,hy⟩ := Y.rival
  unfold visitPieceWeight
  rw [sum_add_distrib,two_mul]
  exact add_le_add ((VisitSections.piece_marks hx X.markLeft Z).trans hp)
    ((VisitSections.piece_marks (hy.route rfl rfl) Y.markRight Z).trans hr)

end OracleCount.GridCone
