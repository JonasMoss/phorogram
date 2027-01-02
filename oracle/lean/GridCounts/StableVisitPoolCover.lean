module
public import GridCounts.StableVisitFault
public import GridCounts.StableVisitApart
public import GridCounts.StableVisitTubeClose
import Mathlib.Tactic

/-! # The visit pool covers the lattice sites in the candidate tube

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A candidate coinciding with a knot is already in the pool. Every other
candidate lies in the strip of the bin that contains it.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem Route.visit_pool_mem {u D b K v L : ℝ} {hu : 0 < u} {W : ℝ → ℝ}
    {x : ℕ → ℝ} {P r i j a c : ℕ} {z : ℝ}
    (hx : Route (latticeSites 0 u) 0 L x j)
    (ox : BestPath (latticeSites 0 u) (fee W id v) x j)
    (hb : 0 < b) (hP : 0 < P) (hD : P*b ≤ D) (hv : K*|v| ≤ D^3)
    (hk : visitLoad b P r x j i ≤ K) (hs : visitSpan b P r i x j a c)
    (hz : z ∈ latticeSites 0 u) (hm : (z,W z) ∈ visitTube W D (x a) (x c)) :
    z ∈ visitPool hu D (4*D^2) b P r W x j i := by
  obtain ⟨n,han,hnc,h₁,h₂,hi⟩ := hx.visit_inside_block hb hs (p:=z) hm.1.1 hm.1.2
  have hnj := hnc.trans hs.2.1
  have hn' : n+1 < j := lt_of_le_of_lt hnc hs.2.1
  have hnext := hx.visit_inside hb hs (n:=n+1) (by omega) hnc
  rcases h₁.eq_or_lt with h|h₁
  · exact mem_biUnion.mpr ⟨n,mem_filter.mpr ⟨mem_range.mpr hnj,hi⟩,mem_insert.mpr (.inl h.symm)⟩
  rcases h₂.eq_or_lt with h|h₂
  · exact mem_biUnion.mpr ⟨n+1,mem_filter.mpr ⟨mem_range.mpr hn',hnext⟩,mem_insert.mpr (.inl h)⟩
  have hwidth : x (n+1)-x n ≤ D :=
    (hx.visit_span hb hP (show visitSpan b P r i x j n (n+1) from
      ⟨Nat.lt_succ_self n,hn',hi,hnext⟩)).1.trans hD
  have hl := lattice_sep 0 hu _ (hx.site hnj.le).1 _ hz h₁
  have hr := lattice_sep 0 hu _ hz _ (hx.site hn'.le).1 h₂
  have hnear := (hx.visit_tube_close ox hb hP hD hv hk hs hm).2
  rw [hx.rampHeight_chord W hnj h₁.le h₂.le] at hnear
  refine mem_biUnion.mpr ⟨n,mem_filter.mpr ⟨mem_range.mpr hnj,hi⟩,?_⟩
  rw [visitPieces,ite_eq_left hwidth]
  refine mem_insert_of_mem (mem_filter.mpr ⟨?_,hnear⟩)
  refine mem_filter.mpr ⟨?_,.inl (by linarith only [hwidth,h₂])⟩
  exact (sampleSites_finite _ _ _ hu).mem_toFinset.mpr
    ⟨hz,by linarith only [hl],by linarith only [hr]⟩

end OracleCount.GridCone
