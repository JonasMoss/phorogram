module
public import GridCounts.WindowChainFit
import Mathlib.Tactic

/-! # A single exceptional event for all short runs of optimal bins

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). A run has d+1
bins. Its level budget is a sum over the d adjacent pairs. The event
only depends on the counts, even when a minimizing path was selected
using the whole sample.
-/

open MeasureTheory ProbabilityTheory Real Filter Asymptotics Set
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.CLT

namespace ChainBins

variable {α : Type} [Fintype α] {n s d : ℕ} {m S L T G A B D E β β₀ c : ℝ}
  {μ : Measure ℝ} {f q : ℝ → ℝ}

def runEvent (g : ChainBins α μ n L T m S) (c M β : ℝ) (s d : ℕ) : Set Batch :=
  ⋃ a, ⋃ v ∈ (Finset.univ.filter fun v : LevelChain α s d => chainLevel v ≤ s),
    g.realized c M β a v

theorem runEvent_meas (g : ChainBins α μ n L T m S)
    (c M β : ℝ) (s d : ℕ) : MeasurableSet (g.runEvent c M β s d) := by
  unfold runEvent
  apply MeasurableSet.iUnion
  intro a
  refine MeasurableSet.biUnion (Finset.countable_toSet _) ?_
  exact fun v _ => countField_le univ _
    (g.realized_countField (fun _ => subset_univ _) c M β a v)

/-- Every recorded run in an optimal path satisfying the length
cutoffs is included. There is no union over prices or targets. -/
theorem runEvent_of_fit {g : ChainBins α (densLaw f) n (G/T) T m S}
    {w : Batch} {Z : Set ℝ} {x : ℕ → ℝ} {j i : ℕ}
    (hx : BestPath Z (histogramFee (observedMass n w) q (samplePrice n T G β)) x j)
    (hi : i+d+1 ≤ j) (ha : 0 ≤ A) (hb : B ≤ 1) (hl : A ≤ x i) (hu : x (i+d+1) ≤ B)
    (hf : ContinuousOn f (Icc 0 1)) (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t)
    (hE : BoundedSlope A B E f) (hD : BoundedSlope A B D q) (hβ : |β| ≤ β₀)
    (ht : 0 < T) (hg : 0 < G) (hn : T^3 = (n:ℝ))
    (hr : ∀ l : Fin (d+1), ∃ a, g.Records w (x (i+l.val)) (x (i+l.val+1)) a)
    (k : Fin d → ℕ) (hs : ∑ l, k l ≤ s)
    (hcut : ∀ l : Fin d, let t := i+l.val
      max (T*(x (t+1)-x t)) (T*(x (t+2)-x (t+1))) ≤
        c*(2:ℝ)^(k l)*(G/T)^(-(2:ℝ)/5)) :
    w ∈ g.runEvent c (2*D+E) (-β₀) s d := by
  choose y hy using hr
  have hk (l : Fin d) : k l ≤ s :=
    le_trans (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)) hs
  let v : LevelChain α s d := fun l => (⟨k l,Nat.lt_succ_of_le (hk l)⟩,y l.succ)
  have he : chainState (y 0) v = y := by
    funext t
    cases t using Fin.cases <;> simp [chainState,v]
  refine mem_iUnion.mpr ⟨y 0,mem_iUnion₂.mpr ⟨v,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hs⟩,(hy 0).2.2.2,?_⟩⟩
  intro l
  rw [he]
  refine ⟨?_,(hy l.succ).2.2.2⟩
  have hy' := hy l.succ
  simp only [Fin.val_succ,← Nat.add_assoc] at hy'
  exact allowed_of_fit hx (by omega : i+l.val+2 ≤ j) ha hb
    (hl.trans (hx.ordered (Nat.le_add_right _ _) (by omega)))
    ((hx.ordered (by omega) hi).trans hu) hf hp hE hD hβ ht hg hn
    (hy l.castSucc) hy' (hcut l)

end ChainBins
end OracleCount.GridCone
