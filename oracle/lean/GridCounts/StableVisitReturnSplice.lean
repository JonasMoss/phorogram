module
public import GridCounts.StableVisitReturnBlock
public import GridCounts.StableVisitReturnShort
public import GridCounts.StableVisitSpliceMany
import Mathlib.Tactic

/-! # One rival for all pieces after the exchange

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A single near minimizer keeps all the returns spanning reference
knots. Its excess uses the number of cuts and the two mark counts,
without any factor from the maximum length of a piece.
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
    {s B F : ℝ} {Z₀ Z : Finset ℝ}


theorem VisitWitness.return_splice
    (hX : X.completeAt β) (hY : Y.completeAt β)
    (ha : X.agree Y Z₀) (hz : Z₀ ⊆ Z) (hs : 0 < s) (hu : 0 < u)
    (hb : (Fintype.card ↥A.blocks:ℝ) ≤ b) (hc : (Z.card:ℝ) ≤ b)
    (hP : (P.card:ℝ) ≤ C) (hR : (R.card:ℝ) ≤ C)
    (hF : 0 ≤ F) (he : Y.right.endBound X.left Z F G)
    (hcost : 2*b*(4*B^2/s) + |β| *(2*C) ≤ d) :
    ∃ z n, turnNear (latticeSites 0 u) 0 (u*k) d (linePath p) z n ∧
    ∃ U : Finset ℝ, (∀ t ∈ U, (∃ i ≤ n, z i = t) ∧
        ∃ a < X.left.j, closeReturn (linePath p) B s (X.left.x a) t (X.left.x (a+1))) ∧
      (∑ i, ((visitReturns (linePath p) B s X.left Y.right Z i).card:ℝ)) ≤
        U.card + (G + F*(4*b)) := by
  let U := visitReturns (linePath p) B s X.left Y.right Z
  let I := univ.filter fun i => visitSpans X.left Y.right (U i)
  let g i := 4*B^2/s + |β| * visitPieceWeight X.left Y.right Z i
  have hsub (i) : U i ⊆ Y.right.piece Z i := filter_subset _ _
  have hm (i) := (Y.markRight.2 i).2.1
  have hi (i) (hi : i ∈ I) : (Y.right.piece Z i).Nonempty := by
    obtain ⟨l,hl,_⟩ := (mem_filter.mp hi).2
    exact ⟨l,hsub i hl⟩
  have hI := Y.right.piece_charge hY.routeRight Y.markRight.1 hm hb hc hi
  have hw : (∑ i ∈ I, visitPieceWeight X.left Y.right Z i) ≤ 2*C := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun i _ _ => ?_)).trans ?_
    · unfold visitPieceWeight
      positivity
    unfold visitPieceWeight
    rw [sum_add_distrib,two_mul]
    exact add_le_add ((X.left.piece_marks hX.routeLeft X.markLeft Z).trans hP)
      ((Y.right.piece_marks hY.routeRight Y.markRight Z).trans hR)
  have hg : (∑ i ∈ I, g i) ≤ d := by
    unfold g
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_right hI (by positivity))
      (mul_le_mul_of_nonneg_left hw (abs_nonneg _))).trans hcost
  have hblk (i) (hi : i ∈ I) := VisitWitness.return_block hX hY ha hz hs i (mem_filter.mp hi).2
  choose! l r hl hr hpiece hrep using hblk
  obtain ⟨z,n,hz',hsites,hval⟩ := visit_splice_many hX.routeLeft (fee (linePath p) id 0)
    I l r (fun i => (U i).image Y.right.x) g (fun i hi => ⟨hl i hi,hr i hi⟩)
    (fun i hi j hj h => (X.left.piece_disjoint X.markLeft.1 Z h).mono
      (hpiece i hi) (hpiece j hj)) hrep
  have ho := X.refBest
  rw [hX.sample] at ho
  refine ⟨z,n,⟨hz',hval.trans (add_le_add (hX.routeLeft.optimum_cost
    (sampleSites_finite _ _ _ hu) ho).le hg)⟩,(I.biUnion U).image Y.right.x,?_,?_⟩
  · intro t ht
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
    obtain ⟨i,hi,hni⟩ := mem_biUnion.mp hn
    obtain ⟨_,a,_,ha,_,_,h⟩ := mem_filter.mp hni
    exact ⟨hsites i hi _ (mem_image_of_mem _ hni),a,
      X.left.piece_le (X.markLeft.2 i.1).2.1 ha,h⟩
  rw [Y.right.return_times hY.routeRight Y.markRight.1 hm U hsub]
  exact VisitSections.return_short (X:=X.left) hY.routeRight Y.markRight.1 hm hb hc he hF U hsub

end OracleCount.GridCone
