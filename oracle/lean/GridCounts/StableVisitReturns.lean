module
public import GridCounts.StableVisitEndBound
public import GridCounts.StableVisitRegionLinked
public import GridCounts.StableVisitReturnSites
import Mathlib.Tactic

/-! # Returns to a reference edge inside a piece

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Count rival vertices in the open interior of a reference edge.
Both endpoints must survive in the same piece. If some reference
knot lies between two returns, the extreme returns use different
edges and enclose every other return.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {ι : Type} {X Y : VisitSections ι} {Z : Finset ℝ} {i : ι × VisitRegion Z}
    {W : ℝ → ℝ} {H s L R : ℝ} {S : Set ℝ}


def visitReturns (W : ℝ → ℝ) (H s : ℝ) (X Y : VisitSections ι)
    (Z : Finset ℝ) (i : ι × VisitRegion Z) : Finset ℕ :=
  (Y.piece Z i).filter fun n => ∃ a ∈ X.piece Z i, a+1 ∈ X.piece Z i ∧
    X.x a < Y.x n ∧ Y.x n < X.x (a+1) ∧
    closeReturn W H s (X.x a) (Y.x n) (X.x (a+1))

def visitSpans (X Y : VisitSections ι) (U : Finset ℕ) : Prop :=
  ∃ l ∈ U, ∃ r ∈ U, ∃ n ≤ X.j, Y.x l ≤ X.x n ∧ X.x n ≤ Y.x r

theorem VisitSections.piece_between {a b n : ℕ}
    (hx : Route S L R X.x X.j) (hj : X.b i.1 ≤ X.j)
    (ha : a ∈ X.piece Z i) (hb : b ∈ X.piece Z i) (hl : a ≤ n) (hr : n ≤ b) :
    n ∈ X.piece Z i := by
  obtain ⟨l,r,_,_,_,he⟩ := visitPiece.interval hx hj
    (show (visitPiece Z X.x (X.a i.1) (X.b i.1) i.2).Nonempty from ⟨a,ha⟩)
  change X.piece Z i = Finset.Icc l r at he
  rw [he] at ha hb ⊢
  exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1.trans hl,hr.trans (mem_Icc.mp hb).2⟩

theorem VisitSections.piece_le {a : ℕ}
    (hj : X.b i.1 ≤ X.j) (ha : a ∈ X.piece Z i) : a ≤ X.j :=
  (mem_Icc.mp (mem_filter.mp ha).1).2.trans hj

theorem visitSpans.extremes
    (hx : Route S L R X.x X.j) (hy : Route S L R Y.x Y.j)
    (hj : X.b i.1 ≤ X.j) (hm : Y.b i.1 ≤ Y.j)
    (h : visitSpans X Y (visitReturns W H s X Y Z i)) :
    ∃ a b c d : ℕ, a < b ∧ c < d ∧
      Finset.Icc a (b+1) ⊆ X.piece Z i ∧ Finset.Icc c d ⊆ Y.piece Z i ∧
      visitReturns W H s X Y Z i ⊆ Finset.Icc c d ∧
      closeReturn W H s (X.x a) (Y.x c) (X.x (a+1)) ∧
      closeReturn W H s (X.x b) (Y.x d) (X.x (b+1)) := by
  let U := visitReturns W H s X Y Z i
  obtain ⟨l,hl,r,hr,n,hn,hl',hr'⟩ := h
  have hu : U.Nonempty := ⟨l,hl⟩
  let c := U.min' hu
  let d := U.max' hu
  have hc : c ∈ U := min'_mem U hu
  have hd : d ∈ U := max'_mem U hu
  obtain ⟨hc',a,ha,ha',h₁,h₂,hc''⟩ := mem_filter.mp hc
  obtain ⟨hd',b,hb,hb',h₃,h₄,hd''⟩ := mem_filter.mp hd
  have hm' (v) (hv : v ∈ U) := Y.piece_le hm (mem_filter.mp hv).1
  have hcn := (hy.mono.monotoneOn (hm' c hc) (hm' l hl) (min'_le U _ hl)).trans hl'
  have hnd := hr'.trans (hy.mono.monotoneOn (hm' r hr) (hm' d hd) (le_max' U _ hr))
  have han := (hx.mono.lt_iff_lt (X.piece_le hj ha) hn).mp (h₁.trans_le hcn)
  have hnb := (hx.mono.lt_iff_lt hn (X.piece_le hj hb')).mp (hnd.trans_lt h₄)
  have hab : a < b := by omega
  have hcd := (hy.mono.lt_iff_lt (hm' c hc) (hm' d hd)).mp
    ((h₂.trans_le (hx.mono.monotoneOn (X.piece_le hj ha') (X.piece_le hj hb) hab)).trans h₃)
  exact ⟨a,b,c,d,hab,hcd,
    fun _ hv => X.piece_between hx hj ha hb' (mem_Icc.mp hv).1 (mem_Icc.mp hv).2,
    fun _ hv => Y.piece_between hy hm hc' hd' (mem_Icc.mp hv).1 (mem_Icc.mp hv).2,
    fun _ hv => mem_Icc.mpr ⟨min'_le U _ hv,le_max' U _ hv⟩,hc'',hd''⟩

end OracleCount.GridCone
