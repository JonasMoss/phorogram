module
public import GridCounts.StableVisitHighBudget
import Mathlib.Tactic

/-! # A fixed fraction of high rival vertices on each selected end

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use a second set of subinterval estimates, at a tolerance fixed
before the return allowance. The high fraction is independent of the
height threshold and the requested ratio of low to high sites.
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


def visitHighEnds (W W' : ℝ → ℝ) (X Y : VisitSections ι) (Z : Finset ℝ)
    (σ M A η F ζ B T : ℝ) : Prop :=
  ∃ (I : Finset (ι × VisitRegion Z)) (U V : ι × VisitRegion Z → Finset ℕ),
    (∀ i ∈ I, U i ⊆ X.piece Z i ∧ V i ⊆ Y.piece Z i ∧
      visitLongEnd W' X Y σ M A η (U i) (V i) ∧
      ((U i).card:ℝ) + (V i).card ≤ 4*F*(visitHigh W B X Y (U i) (V i)).card ∧
      ((visitReturns W B 0 X Y Z i).card:ℝ) ≤ ζ*(visitHigh W B X Y (U i) (V i)).card) ∧
    T ≤ ∑ i ∈ I, σ*visitVertexGap (U i) (V i)

theorem visitLongEnds.high
    (h : visitLongEnds W' X Y Z σ M A η N) (hσ : |σ| ≤ 1)
    (hx : Route S 0 L X.x X.j) (hy : Route S 0 L Y.x Y.j)
    (hd : Pairwise (fun i l => Disjoint (Finset.Icc (Y.a i) (Y.b i)) (Finset.Icc (Y.a l) (Y.b l))))
    (hj : ∀ i, X.b i ≤ X.j) (hm : ∀ i, Y.b i ≤ Y.j)
    (hb : (Fintype.card ι:ℝ) ≤ b) (hz : (Z.card:ℝ) ≤ b)
    (hF : 1 ≤ F) (hζ : 0 < ζ) (h₁ : X.endBound Y Z F G) (h₂ : Y.endBound X Z F G)
    (he : (∑ i, ((visitReturns W B 0 X Y Z i).card:ℝ)) ≤ E)
    (hT : T + (2*(3*G+F*(20*b+2*E)) + (4*F/ζ)*E) ≤ N) :
    visitHighEnds W W' X Y Z σ M A η F ζ B T := by
  obtain ⟨I,U,V,hi,hn⟩ := h
  let g i := σ*visitVertexGap (U i) (V i)
  let w i := ((U i).card:ℝ) + (V i).card
  let f i := ((visitHigh W B X Y (U i) (V i)).card:ℝ)
  let l i := ((visitReturns W B 0 X Y Z i).card:ℝ)
  have hl (J : Finset (ι × VisitRegion Z)) : ∑ i ∈ J, l i ≤ E :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun i _ _ => Nat.cast_nonneg _)).trans he
  have hg (i) (_ : i ∈ I) : g i ≤ w i := by
    refine (le_abs_self _).trans ?_
    unfold g visitVertexGap w
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hσ).trans
      ((abs_sub _ _).trans_eq (by rw [abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (Nat.cast_nonneg _)]))
  have hc (J) (hJ : J ⊆ I) :
      ∑ i ∈ J, w i ≤ 3*G+F*(20*b+2*E) + 2*F*∑ i ∈ J, f i := by
    have ht (i) (h : i ∈ J) := hi i (hJ h)
    have hcard : (J.card:ℝ) ≤ 2*b := Y.piece_charge hy hd hm hb hz (by
      intro i h
      obtain ⟨_,_,_,_,c,d,_,hcd,_,hv,_⟩ := (ht i h).2.2.1
      exact ⟨c,(ht i h).2.1 (by rw [hv]; exact mem_Icc.mpr ⟨le_rfl,hcd⟩)⟩)
    have hu := visit_inner_total hF h₁ h₂ J U V (fun i h => (ht i h).1)
      (fun i h => (ht i h).2.1) (fun i h => (ht i h).2.2.1)
    have hv : (∑ i ∈ J, ((visitInnerEnd X Y (U i) (V i)).card:ℝ)) ≤
        ∑ i ∈ J, (f i + l i + 2) := sum_le_sum fun i h =>
      visit_inner_high hx hy (hj i.1) (hm i.1) (ht i h).1 (ht i h).2.1 (ht i h).2.2.1
    rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at hv
    have hf := zero_le_one.trans hF
    refine hu.trans ?_
    linarith only [mul_le_mul_of_nonneg_left hv hf,mul_le_mul_of_nonneg_left hcard hf,
      mul_le_mul_of_nonneg_left (hl J) hf]
  have hv := visit_high_filter (h:=f) (l:=l) hF hζ hg
    (fun i _ => by unfold w; positivity) (fun _ _ => Nat.cast_nonneg _) (hl I) hc (hT.trans hn)
  refine ⟨_,U,V,?_,hv⟩
  intro i h
  obtain ⟨h₀,h₃,h₄⟩ := mem_filter.mp h
  exact ⟨(hi i h₀).1,(hi i h₀).2.1,(hi i h₀).2.2,h₃,h₄⟩

end OracleCount.GridCone
