module
public import GridCounts.StableVisitCoreAnchors
import Mathlib.Tactic

/-! # Identifying the exchange groups with the cores

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
When both pairs of anchors are extreme starts, the open overlap used
by the layout selects precisely the core on each path.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k j m : ℕ} {S : Set ℝ} {u L : ℝ} {x y : ℕ → ℝ} {A : VisitLayout k}

def VisitLayout.extreme (A : VisitLayout k) (u : ℝ) (x : ℕ → ℝ) (j : ℕ)
    (y : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ i ∈ A.blocks,
    x (visitFirst A.b A.N A.r x j i) = visitTime u (A.a i) ∧
    x (visitLast A.b A.N A.r x j i) = visitTime u (A.c i) ∧
    y (visitFirst A.b A.N A.r y m i) = visitTime u (A.d i) ∧
    y (visitLast A.b A.N A.r y m i) = visitTime u (A.e i)

theorem VisitLayout.extreme.inner (he : A.extreme u x j y m) (i : ↥A.blocks) :
    visitInner A u x j i = visitCore A.b A.N A.r x j y m i ∧
    visitInner A u y m i = visitCore A.b A.N A.r y m x j i := by
  obtain ⟨ha,hc,hd,hh⟩ := he i i.property
  have ho : A.overlap u i =
      visitOuter A.b A.N A.r x j i ∩ visitOuter A.b A.N A.r y m i := by
    rw [overlap,visitOuter,visitOuter,ha,hc,hd,hh]
  constructor
  · simp only [visitInner,visitCore,visitStarts,filter_filter,ho]
  simp only [visitInner,visitCore,visitStarts,filter_filter,ho.trans (Set.inter_comm _ _)]

theorem VisitLayout.extreme.spans (he : A.extreme u x j y m)
    (hx : Route S 0 L x j) (hy : Route S 0 L y m)
    (hc : ∀ i ∈ A.blocks, (visitCore A.b A.N A.r x j y m i).Nonempty ∧
      (visitCore A.b A.N A.r y m x j i).Nonempty) :
    A.spans u A.a A.c x j ∧ A.spans u A.d A.e y m := by
  constructor
  · intro i hi
    exact ⟨_,_,hx.visit_core_span (hc i hi).1,(he i hi).1,(he i hi).2.1⟩
  intro i hi
  exact ⟨_,_,hy.visit_core_span (hc i hi).2,(he i hi).2.2⟩

end OracleCount.GridCone
