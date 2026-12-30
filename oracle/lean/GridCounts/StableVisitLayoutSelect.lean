module
public import GridCounts.StableVisitLayoutInner
import Mathlib.Tactic

/-! # Selecting the marked section of each open overlap

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A nonempty run of interior starts contributes one fewer edge than
vertices. This correction will cancel between the two paths.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k j m : ℕ} {A : VisitLayout k} {u D K J H κ v L : ℝ} {x y : ℕ → ℝ}
    {p : Path × Path} {a c : ℕ → Fin k}

theorem VisitLayout.select
    (hu : 0 < u) (hb : 0 < A.b) (hN : 0 < A.N) (hD : A.N*A.b ≤ D)
    (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (ox : BestPath (latticeSites 0 u) (fee (linePath p) id v) x j)
    (hc : A.clear u) (hs : A.spans u a c x j)
    (ha : ∀ i, A.overlap u i ⊆ Set.Ioo (visitTime u (a i)) (visitTime u (c i)))
    (hv : K*|v| ≤ D^3) (hk : ∀ i ∈ A.blocks, visitLoad A.b A.N A.r x j i ≤ K)
    {P : Finset (Fin k)} (hm : visitRouteMarks u x j ⊆ P)
    (hne : ∀ i, (visitInner A u x j i).Nonempty) :
    ∃ l h : ↥A.blocks → ℕ, let X : VisitSections ↥A.blocks := ⟨x,j,l,h⟩
      X.marked u D D K (A.group u) P (A.center u a c (visitHeights (lineSteps k 0 u p)))
        (lineSteps k 0 u p) ∧
      (∀ i, visitInner A u x j i = Finset.Icc (l i) (h i)) ∧
      X.total + Fintype.card ↥A.blocks = ∑ i : ↥A.blocks, ((visitInner A u x j i).card:ℝ) := by
  choose l h ht using fun i => hx.visit_inner_interval hb i (hne i)
  refine ⟨l,h,?_,fun i => (ht i).2.2,?_⟩
  · constructor
    · intro i i' hi
      simpa only [(ht i).2.2,(ht i').2.2] using visitInner_disjoint A u x j hi
    intro i
    obtain ⟨hl,hj,he⟩ := ht i
    have hh (n : ℕ) (hl' : l i ≤ n) (hh' : n ≤ h i) : n ∈ visitInner A u x j i := by
      rw [he]
      exact mem_Icc.mpr ⟨hl',hh'⟩
    refine ⟨hl,hj.le,?_,?_,fun n hn hn' =>
      inner_hit hu hb hN hD hx ox hc hs ha hv hk hm (hh n hn hn')⟩
    · rcases hl.eq_or_lt with he'|hl'
      · change x (h i) - x (l i) ≤ D
        rw [he',sub_self]
        exact le_trans (by positivity) hD
      exact (hx.visit_span hb hN ⟨hl',hj,(mem_filter.mp (hh _ le_rfl hl)).2.1,
        (mem_filter.mp (hh _ hl le_rfl)).2.1⟩).1.trans hD
    · apply le_trans _ (hk i i.property)
      rcases hl.eq_or_lt with he'|hl'
      · change ((h i-l i:ℕ):ℝ) ≤ _
        rw [he',tsub_self,Nat.cast_zero]
        unfold visitLoad
        positivity
      exact (hx.visit_span hb hN ⟨hl',hj,(mem_filter.mp (hh _ le_rfl hl)).2.1,
        (mem_filter.mp (hh _ hl le_rfl)).2.1⟩).2
  change (∑ i, ((h i-l i:ℕ):ℝ)) + _ = _
  rw [show (Fintype.card ↥A.blocks:ℝ) = ∑ _ : ↥A.blocks, (1:ℝ) by simp,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨hl,_,he⟩ := ht i
  rw [he,Nat.card_Icc,← Nat.cast_add_one]
  congr 1
  omega

end OracleCount.GridCone
