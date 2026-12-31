module
public import GridCounts.StableVisitTrim
import Mathlib.Tactic

/-! # The difference between a full count and its two ends

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
If the interior count difference is nonzero, it is the difference
in a comparison with two meetings, with each index strictly advancing.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u B D C H : ℝ} {W V : ℝ → ℝ} {x y : ℕ → ℝ}
  {a b c d j m l h r t : ℕ} {R : ℕ → ℕ → Prop}

def visitGapBins (a b c d : ℕ) : ℝ := ((b-a:ℕ):ℝ)-((d-c:ℕ):ℝ)

def visitMeetAt (V : ℝ → ℝ) (x y : ℕ → ℝ) (i n : ℕ) :=
  visitMeet V (x i) (x (i+1)) (y n) (y (n+1))

/-- A pair of full sections before removing the two ends. -/
def visitLinked (u D B : ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) (R : ℕ → ℕ → Prop)
    (a b c d : ℕ) : Prop :=
  a ≤ b ∧ b ≤ j ∧ c ≤ d ∧ x b - x a ≤ D ∧
  ∃ (V : ℝ → ℝ) (p : ℝ) (y : ℕ → ℝ) (m : ℕ) (e f : ℝ),
    R = visitMeetAt V x y ∧ d ≤ m ∧ y d - y c ≤ D ∧ |p| ≤ B ∧
    BestPath (latticeSites 0 u) (fee V id p) y m ∧
    (∀ i, a ≤ i → i ≤ b → V (x i) = W (x i) - (e + f*x i)) ∧
    (∀ i, c ≤ i → i ≤ d → V (y i) = W (y i) - (e + f*y i))

theorem visitTrim.gap (ht : visitTrim R a b c d l h r t) :
    visitGapBins a b c d - (visitGapBins a l c r + visitGapBins h b t d) =
      visitGapBins l h r t := by
  obtain ⟨ha,hl,hb,hc,hr,hd,_⟩ := ht
  unfold visitGapBins
  rw [Nat.cast_sub (ha.trans (hl.trans hb)),Nat.cast_sub (hc.trans (hr.trans hd)),
    Nat.cast_sub ha,Nat.cast_sub hc,Nat.cast_sub hb,Nat.cast_sub hd,
    Nat.cast_sub hl,Nat.cast_sub hr]
  ring

theorem visitLinked.middle {S : Set ℝ} {L U : ℝ}
    (hi : visitLinked u D B W x j R a b c d) (hx : Route S L U x j)
    (ht : visitTrim R a b c d l h r t) (hn : visitGapBins l h r t ≠ 0) :
    h-1 < j ∧ visitMet u D B W x l (h-1) r (t-1) ∧
      visitGapBins l h r t = visitGapBins l (h-1) r (t-1) := by
  obtain ⟨_,hj,_,hd,V,p,y,m,e,f,rfl,hm,hd',hp,hy,he,hf⟩ := hi
  obtain ⟨ha,hl,hb,hc,hr,hu,_,_,ht⟩ := ht
  rcases ht with ⟨hh,ht,_⟩|⟨h₀,⟨hh,ht⟩|⟨hh,ht,h₁⟩⟩
  · exact (hn (by simp [visitGapBins,hh,ht])).elim
  · exact (hn (by simp [visitGapBins,hh,ht])).elim
  have hy' := hy.route rfl rfl
  refine ⟨by omega,⟨by omega,by omega,?_,V,p,y,m,e,f,by omega,?_,hp,hy,?_,?_,h₀,?_⟩,?_⟩
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ h)]
    exact (sub_le_sub (hx.mono.monotoneOn (hb.trans hj) hj hb)
      (hx.mono.monotoneOn (ha.trans (hl.trans (hb.trans hj))) (hl.trans (hb.trans hj)) ha)).trans hd
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ t)]
    exact (sub_le_sub (hy'.mono.monotoneOn (hu.trans hm) hm hu)
      (hy'.mono.monotoneOn (hc.trans (hr.trans (hu.trans hm))) (hr.trans (hu.trans hm)) hc)).trans hd'
  · exact fun n h₁ h₂ => he n (by omega) (by omega)
  · exact fun n h₁ h₂ => hf n (by omega) (by omega)
  · exact h₁
  unfold visitGapBins
  rw [show h-l = h-1-l+1 by omega,show t-r = t-1-r+1 by omega]
  push_cast
  ring

end OracleCount.GridCone
