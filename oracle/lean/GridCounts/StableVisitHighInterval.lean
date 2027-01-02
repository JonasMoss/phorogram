module
public import GridCounts.StableVisitBoundedEnds
import Mathlib.Tactic

/-! # The high rival knots form an interval

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Every knot between the extreme high knots belongs to the opposing
span. An interior shared start would give a meeting. The absence of
returns therefore keeps all the intervening knots above the threshold.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {ι : Type} {X Y : VisitSections ι} {Z : Finset ℝ} {i : ι × VisitRegion Z}
    {U V : Finset ℕ} {W W' : ℝ → ℝ} {B L : ℝ} {S : Set ℝ}

theorem visit_high_interval (hx : Route S 0 L X.x X.j) (hy : Route S 0 L Y.x Y.j)
    (hj : X.b i.1 ≤ X.j) (hm : Y.b i.1 ≤ Y.j)
    (hu : U ⊆ X.piece Z i) (hv : V ⊆ Y.piece Z i)
    (hfree : visitFreeEnd W' X.x Y.x X.j Y.j U V)
    (hlow : visitReturns W B 0 X Y Z i = ∅) (hn : (visitHigh W B X Y U V).Nonempty) :
    ∃ l r : ℕ, l ≤ r ∧ visitHigh W B X Y U V = Finset.Icc l r := by
  obtain ⟨_,_,a,b,c,d,hab,_,rfl,rfl,hfree⟩ := hfree
  let H := visitHigh W B X Y (Icc a b) (Icc c d)
  let l := H.min' hn
  let r := H.max' hn
  have hl : l ∈ H := min'_mem H hn
  have hr : r ∈ H := max'_mem H hn
  refine ⟨l,r,le_max' H _ hl,Subset.antisymm
    (fun _ h => mem_Icc.mpr ⟨min'_le H _ h,le_max' H _ h⟩) ?_⟩
  intro n h
  obtain ⟨hln,hnr⟩ := mem_Icc.mp h
  rcases hnr.eq_or_lt with rfl | hnr
  · exact hr
  obtain ⟨hl',p,hp,_,hlo,_⟩ := mem_filter.mp hl
  obtain ⟨hr',q,_,hq,_,hhi,_⟩ := mem_filter.mp hr
  have hnd := hnr.trans_le (mem_Icc.mp hr').2
  have hn' : n ∈ Icc c d := mem_Icc.mpr ⟨(mem_Icc.mp hl').1.trans hln,hnd.le⟩
  have hm' := Y.piece_le hm (hv hn')
  have h₁ := hlo.trans_le (hy.mono.monotoneOn (Y.piece_le hm (hv hl')) hm' hln)
  have h₂ := (hy.mono hm' (Y.piece_le hm (hv hr')) hnr).trans hhi
  have hb : Y.x n < X.x b := h₂.trans_le (hx.mono.monotoneOn
    (X.piece_le hj (hu hq)) (X.piece_le hj (hu (mem_Icc.mpr ⟨hab,le_rfl⟩))) (mem_Icc.mp hq).2)
  let A := (Icc a b).filter fun t => X.x t ≤ Y.x n
  have hA : A.Nonempty := ⟨p,mem_filter.mpr ⟨hp,h₁.le⟩⟩
  let t := A.max' hA
  obtain ⟨ht,ht'⟩ := mem_filter.mp (show t ∈ A from max'_mem A hA)
  have htb : t < b := (mem_Icc.mp ht).2.lt_of_ne fun he => by
    rw [he] at ht'
    exact hb.not_ge ht'
  have ht₁ : t+1 ∈ Icc a b := mem_Icc.mpr ⟨(mem_Icc.mp ht).1.trans (Nat.le_succ _),htb⟩
  have hu₀ : X.x t < Y.x n := ht'.lt_of_ne fun he =>
    hfree t (mem_Icc.mp ht).1 htb n (mem_Icc.mp hn').1 hnd (.inl he)
  have hu₁ : Y.x n < X.x (t+1) := lt_of_not_ge fun h =>
    (Nat.lt_succ_self t).not_ge (le_max' A _ (mem_filter.mpr ⟨ht₁,h⟩))
  refine mem_filter.mpr ⟨hn',t,ht,ht₁,hu₀,hu₁,lt_of_not_ge fun hh => ?_⟩
  have hm : n ∈ visitReturns W B 0 X Y Z i := mem_filter.mpr
    ⟨hv hn',t,hu ht,hu ht₁,hu₀,hu₁,sub_nonneg.mpr hu₀.le,sub_nonneg.mpr hu₁.le,hh⟩
  exact notMem_empty n (hlow ▸ hm)

end OracleCount.GridCone
