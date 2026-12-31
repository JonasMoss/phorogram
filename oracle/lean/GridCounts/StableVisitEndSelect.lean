module
public import GridCounts.StableVisitLongEnds
public import GridCounts.StableVisitEndPair
public import GridCounts.StableVisitBothPieces
import Mathlib.Tactic

/-! # One long end per contributing piece

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose an actual trimming. The two bounds on subfamilies remove the
ends with extreme ratios, uniformly over all allowed subdivisions.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k : ℕ} {A : VisitLayout k} {u D K J H κ v T b β a r W d G t M η σ C : ℝ}
    {p w : Path × Path} {P R : Finset (Fin k)}
    {X : VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u p) P}
    {Y : VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u w) R}

def VisitWitness.longEnds {ι : Type} {k : ℕ} {S : VisitScheme k} {U : ι → Set (Fin k)}
    {u D K v T : ℝ} {P R : Finset (Fin k)} {z w : Fin k → ℝ}
    (X : VisitWitness S U u D D K v T z P) (Y : VisitWitness S U u D D K v T w R)
    (b σ M A η N : ℝ) : Prop :=
  ∃ Z₀ : Finset ℝ, (Z₀.card:ℝ) < b ∧ X.agree Y Z₀ ∧
    ∀ Z, X.refines Y Z₀ Z → (Z.card:ℝ) ≤ b →
      visitLongEnds (linePath Y.p) X.left Y.right Z σ M A η N

theorem VisitWitness.long_of_both {F N : ℝ}
    (hX : X.completeAt (linePrice u β)) (hY : Y.completeAt (linePrice u β))
    (hu : 0 < u) (hσ : |σ| ≤ 1) (hM : 0 ≤ M) (hF : 1 ≤ F) (hη : 0 ≤ η)
    (h : X.bothPieces Y b σ (32*F*(M+1)) η T)
    (hbound : ∀ Z, X.left.endBound Y.right Z F G ∧ Y.right.endBound X.left Z F G)
    (he : 2*(N+8*G) ≤ T) :
    X.longEnds Y b σ M F η N := by
  obtain ⟨Z₀,h₀,ha,hh⟩ := h
  refine ⟨Z₀,h₀,ha,?_⟩
  intro Z hz hc
  obtain ⟨g,hg⟩ := X.remainder_exists Y Z
  have hl := hh Z hz hc g hg
  let I := univ.filter fun s => (X.left.piece Z s).Nonempty ∧ (Y.right.piece Z s).Nonempty ∧
    32*F*(M+1) < σ*g s ∧ η * visitPieceWeight X.left Y.right Z s < σ*g s
  have hx := VisitLayout.inner_lt (X:=X.left) hX.innerLeft (fun i => (X.markLeft.2 i).1)
  have hy := VisitLayout.inner_lt (X:=Y.right) hY.innerRight (fun i => (Y.markRight.2 i).1)
  have ht (s) (hs : s ∈ I) := (hg s).end_choice hX.routeLeft hY.routeRight
    (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2.1
    (fun _ hi => mem_range.mpr ((mem_Icc.mp (mem_filter.mp hi).1).2.trans_lt (hx s.1)))
    (fun _ hi => mem_range.mpr ((mem_Icc.mp (mem_filter.mp hi).1).2.trans_lt (hy s.1)))
    (VisitLayout.piece_capture (X:=X.left) (Y:=Y.right) hX.innerLeft hY.innerRight
      hX.pos hY.routeRight hu Z s)
    (VisitLayout.piece_capture (X:=Y.right) (Y:=X.left) hY.innerRight hX.innerLeft
      hY.pos hX.routeLeft hu Z s) σ
  choose! U V hd using ht
  refine VisitSections.long_ends U V I hF hM hσ (hbound Z).1 (hbound Z).2 ?_ ?_
  · intro s hs
    obtain ⟨_,_,_,hM',hη'⟩ := mem_filter.mp hs
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hd s hs
    refine ⟨h₁,h₂,h₃,hM'.trans_le h₄,?_⟩
    have hw : ((U s).card:ℝ) + (V s).card ≤ visitPieceWeight X.left Y.right Z s :=
      add_le_add (Nat.cast_le.mpr (card_le_card h₁)) (Nat.cast_le.mpr (card_le_card h₂))
    linarith only [hη',h₄,mul_le_mul_of_nonneg_left hw hη]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [mul_sum]
  exact (he.trans hl).trans (sum_le_sum fun i hi => (hd i hi).2.2.2)

end OracleCount.GridCone
