module
public import GridCounts.StableVisitContents
import Mathlib.Tactic

/-! # The number of sites affected by a full strip exchange

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Count height changes, including contacts away from the optimal knots.
Only these coordinates matter when two exchanges are compared.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {k : ℕ} {u D K J H κ : ℝ} {S : VisitScheme k} {v : Fin k → ℝ}

def visitChanges (v w : Fin k → ℝ) : Finset (Fin k) :=
  univ.filter fun i => visitHeights v i ≠ visitHeights w i

theorem VisitScheme.fits.changes (h : S.fits u D K J H κ v) (hu : 0 < u) :
    ((visitChanges v (S.swap D v)).card:ℝ) ≤ J := by
  obtain ⟨p,b,P,r,x,y,j,m,L,C,rfl,hL,hr,ha⟩ := h
  let z := lineSteps k 0 u p
  let w := visitHeights z
  let I := visitChanges z (S.swap D z)
  let τ := fun n : Fin k => u*(n.val+1:ℕ)
  let V := fun i => I.filter fun n =>
    visitCandidate b P r (linePath p) D x j i (τ n) ∨
    visitCandidate b P r (linePath p) D y m i (τ n)
  have hv (i) (hi : i ∈ L) : ((V i).card:ℝ) ≤ C := by
    obtain ⟨U,hU,_,hc⟩ := (hr i hi).2.1
    refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn τ ?_ ?_)) hU
    · exact fun n hn => hc _ ⟨((n.val+1:ℕ):ℤ),by simp [τ]⟩ (mem_filter.mp hn).2
    intro n _ l _ he
    exact Fin.ext (Nat.add_right_cancel (Nat.cast_injective (mul_left_cancel₀ hu.ne' he)))
  have hs : I ⊆ L.biUnion V := by
    intro n hn
    have hne := (mem_filter.mp hn).2
    change w n ≠ visitHeights (S.swap D z) n at hne
    rw [VisitScheme.swap,visitLift_heights] at hne
    by_cases h₀ : n ∈ S.sites
    · obtain ⟨i,hi,hx,hy⟩ := ha n h₀
      refine mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hn,?_⟩⟩
      have he : w n = linePath p (τ n) - linePath p 0 := visitHeights_steps k u p n
      by_cases h₁ : |w n - S.left w n| ≤ 2*D^2
      · exact .inl (hx.hit (he ▸ h₁))
      by_cases h₂ : |w n - S.right w n| ≤ 2*D^2
      · exact .inr (hy.hit (he ▸ h₂))
      exact (hne (by change w n = visitExchange _ _ _ _ w n
                     simp [visitExchange,visitSwap,h₁,h₂])).elim
    exact (hne (by simp [visitExchange,h₀,w])).elim
  refine le_trans (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum hv).trans ?_
  rwa [sum_const,nsmul_eq_mul]

end OracleCount.GridCone
