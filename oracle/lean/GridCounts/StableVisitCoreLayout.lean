module
public import GridCounts.StableVisitCoreInner
public import GridCounts.StableVisitCoreGap
import Mathlib.Tactic

/-! # Building the exchange from the extreme starts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use two positive lattice times per path and block. The block filters
recover all four extreme times and exclude guards from the interior.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {x y : ℕ → ℝ} {j m N r i : ℕ} {b L D : ℝ} {I : Finset ℕ}

theorem visit_core_layout {k : ℕ} [NeZero k] {u : ℝ}
    (hu : 0 < u) (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (hy : Route (latticeSites 0 u) 0 (u*k) y m)
    (hc : ∀ i ∈ I, (visitCore b N r x j y m i).Nonempty ∧ (visitCore b N r y m x j i).Nonempty)
    (h₀ : ∀ i ∈ I, visitBlock b N r 0 ≠ i) :
    ∃ X Y : Finset (Fin k), X.card ≤ 2*I.card ∧ Y.card ≤ 2*I.card ∧
      (∀ n ∈ X ∪ Y, visitBlock b N r (visitTime u n) ∈ I) ∧
      ∃ (hX : ∀ i ∈ I, (visitBlockGuard u b N r X i).Nonempty)
        (hY : ∀ i ∈ I, (visitBlockGuard u b N r Y i).Nonempty),
        let A := VisitLayout.of_guards u b N r I X Y hX hY
        A.clear u ∧ A.extreme u x j y m := by
  obtain ⟨X,hX,hf,hx'⟩ := hx.visit_core_anchors hu (fun i hi => (hc i hi).1) h₀
  obtain ⟨Y,hY,hg,hy'⟩ := hy.visit_core_anchors hu (fun i hi => (hc i hi).2) h₀
  have hn (i) (hi : i ∈ I) : (visitBlockGuard u b N r X i).Nonempty := by
    obtain ⟨a,c,he,_⟩ := hx' i hi
    simp [he]
  have hm (i) (hi : i ∈ I) : (visitBlockGuard u b N r Y i).Nonempty := by
    obtain ⟨a,c,he,_⟩ := hy' i hi
    simp [he]
  refine ⟨X,Y,hX,hY,fun n h => (mem_union.mp h).elim (hf n) (hg n),hn,hm,?_,?_⟩
  · refine VisitLayout.of_guards_clear hn hm ?_
    intro i hi
    obtain ⟨a,c,ha,ha',_⟩ := hx' i hi
    obtain ⟨d,e,hd,hd',_⟩ := hy' i hi
    exact ⟨a,c,d,e,ha,hd,ha',hd'⟩
  intro i hi
  obtain ⟨a,c,ha,ha',hl,hr⟩ := hx' i hi
  obtain ⟨d,e,hd,hd',hl',hr'⟩ := hy' i hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := VisitLayout.of_guards_pair hn hm hi ha hd ha' hd'
  rw [h₁,h₂,h₃,h₄]
  exact ⟨hl,hr,hl',hr'⟩

end OracleCount.GridCone
