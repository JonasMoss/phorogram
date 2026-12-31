module
public import GridCounts.StableVisitReturns
public import GridCounts.StableVisitReturnRoute
public import GridCounts.StableVisitEndSelect
import Mathlib.Tactic

/-! # The price of keeping every return in a piece

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At the first and last returns, connect to the rival on the other
sample. Charge only two splits and the price times the marked knots.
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


theorem VisitWitness.return_block
    (hX : X.completeAt β) (hY : Y.completeAt β)
    (ha : X.agree Y Z₀) (hz : Z₀ ⊆ Z) (hs : 0 < s)
    (i : ↥A.blocks × VisitRegion Z)
    (hi : visitSpans X.left Y.right (visitReturns (linePath p) B s X.left Y.right Z i)) :
    ∃ a b : ℕ, a < b ∧ b ≤ X.left.j ∧ Finset.Ico a b ⊆ X.left.piece Z i ∧
      ∃ z n, Route (latticeSites 0 u) (X.left.x a) (X.left.x b) z n ∧
        (∀ t ∈ (visitReturns (linePath p) B s X.left Y.right Z i).image Y.right.x,
          ∃ k ≤ n, z k = t) ∧
        pathCost (fee (linePath p) id 0) z 0 n ≤
          pathCost (fee (linePath p) id 0) X.left.x a b +
            (4*B^2/s + |β| * (((X.left.piece Z i).card:ℝ) + (Y.right.piece Z i).card)) := by
  have hj := (X.markLeft.2 i.1).2.1
  have hm := (Y.markRight.2 i.1).2.1
  obtain ⟨a,b,c,d,hab,hcd,hx,hy,hu,hl,hr⟩ :=
    hi.extremes hX.routeLeft hY.routeRight hj hm
  have hb := X.left.piece_le hj (hx (mem_Icc.mpr ⟨by omega,le_rfl⟩))
  have hd := Y.right.piece_le hm (hy (mem_Icc.mpr ⟨hcd.le,le_rfl⟩))
  obtain ⟨e,f,h⟩ := ha i.1
  rw [hX.sample,hY.sample] at h
  have hx' (n) (hn : a ≤ n) (hn' : n ≤ b+1) :
      linePath w (X.left.x n) = linePath p (X.left.x n) - (e + f*X.left.x n) := by
    obtain ⟨ht,hz',_⟩ := mem_filter.mp (hx (mem_Icc.mpr ⟨hn,hn'⟩))
    exact h.1 n (mem_Icc.mp ht).1 (mem_Icc.mp ht).2 (fun hv => hz' (hz hv))
  have hy' (n) (hn : c ≤ n) (hn' : n ≤ d) :
      linePath w (Y.right.x n) = linePath p (Y.right.x n) - (e + f*Y.right.x n) := by
    obtain ⟨ht,hz',_⟩ := mem_filter.mp (hy (mem_Icc.mpr ⟨hn,hn'⟩))
    exact h.2 n (mem_Icc.mp ht).1 (mem_Icc.mp ht).2 (fun hv => hz' (hz hv))
  obtain ⟨z,n,hr',hv,hc⟩ :=
    visit_return_route hX.routeLeft hY.bestRight hab hb hcd hd hs hl hr hx' hy'
  refine ⟨a,b+1,by omega,hb,Finset.Ico_subset_Icc_self.trans hx,z,n,hr',?_,hc.trans ?_⟩
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact hv i (mem_Icc.mp (hu hi)).1 (mem_Icc.mp (hu hi)).2
  have h₁ := card_le_card hx
  have h₂ := card_le_card hy
  rw [Nat.card_Icc] at h₁ h₂
  refine add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)))
  exact_mod_cast (show b+1-a+(d-c)+2 ≤ (X.left.piece Z i).card + (Y.right.piece Z i).card by omega)

end OracleCount.GridCone
