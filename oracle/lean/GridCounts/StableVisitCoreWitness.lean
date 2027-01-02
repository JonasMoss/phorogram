module
public import GridCounts.StableVisitCoreLayout
import Mathlib.Tactic

/-! # Witnesses for the signed difference on the common interiors

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Recover the shared layout from the two sets of extreme times, then
apply the section construction. The terminal time need not be marked twice.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {x y : ℕ → ℝ} {j m N r i : ℕ} {b L D : ℝ} {I : Finset ℕ}

theorem visit_guards_witness_exact {k : ℕ} [NeZero k] {u v β T K J H κ : ℝ} {p : Path × Path}
    (hu : 0 < u) (hD : 0 < D)
    (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (hy : Route (latticeSites 0 u) 0 (u*k) y m)
    (ox : BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j)
    (oy : BestPath (latticeSites 0 u) (fee (linePath p) id β) y m)
    (hg : visitMeetBound u D v K T (linePath p) x j)
    (hv : |β| ≤ v) (hk : K*|β| ≤ D^3)
    (hc : ∀ i ∈ I, (visitCore D 1 0 x j y m i).Nonempty ∧ (visitCore D 1 0 y m x j i).Nonempty)
    (hr : ∀ i ∈ I, visitReady u D 1 0 (linePath p) D K J H κ x j y m i)
    {X Y : Finset (Fin k)}
    {hn : ∀ i ∈ I, (visitBlockGuard u D 1 0 X i).Nonempty}
    {hm : ∀ i ∈ I, (visitBlockGuard u D 1 0 Y i).Nonempty}
    (hcl : (VisitLayout.of_guards u D 1 0 I X Y hn hm).clear u)
    (he : (VisitLayout.of_guards u D 1 0 I X Y hn hm).extreme u x j y m) :
    let P := visitRouteMarks (k:=k) u x j ∪ visitRouteMarks u y m
    let z := lineSteps k 0 u p
    let A := VisitLayout.of_guards u D 1 0 I X Y hn hm
    P.card ≤ j+m ∧ (A.scheme u).fits u D K (I.card*J) H κ z ∧
    ∃ W : VisitWitness (A.scheme u) (A.group u) u D D K v T z P,
      W.completeAt β ∧ W.right.x = y ∧ W.right.j = m ∧
      W.left.total - W.right.total = visitCoreGap D 1 0 x j y m I := by
  intro P z A
  obtain ⟨hs,hs'⟩ := he.spans hx hy hc
  have hl (i : ↥A.blocks) : (visitInner A u x j i).Nonempty := by
    rw [(he.inner i).1]
    exact (hc i i.property).1
  have hy' (i : ↥A.blocks) : (visitInner A u y m i).Nonempty := by
    rw [(he.inner i).2]
    exact (hc i i.property).2
  have hwidth : (A.N:ℝ)*A.b ≤ D := by change (↑(1:ℕ):ℝ)*D ≤ D; simp
  obtain ⟨hp,hf,W,hw',hy₁,hy₂,hw⟩ := VisitLayout.witness_exact (A:=A) hu hD one_pos hwidth hx hy ox oy
    hg hv hk hcl hs hs' hl hy' hr
  refine ⟨hp,hf,W,hw',hy₁,hy₂,hw.trans ?_⟩
  let f (i : ℕ) := ((visitCore D 1 0 x j y m i).card:ℝ) - (visitCore D 1 0 y m x j i).card
  refine Eq.trans (b:=∑ i : ↥A.blocks, f i) (sum_congr rfl ?_) ?_
  · intro i _
    rw [(he.inner i).1,(he.inner i).2]
    rfl
  have h := sum_attach I f
  rw [attach_eq_univ] at h
  exact h

theorem visit_guards_witness {k : ℕ} [NeZero k] {u v β T K J H κ : ℝ} {p : Path × Path}
    (hu : 0 < u) (hD : 0 < D)
    (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (hy : Route (latticeSites 0 u) 0 (u*k) y m)
    (ox : BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j)
    (oy : BestPath (latticeSites 0 u) (fee (linePath p) id β) y m)
    (hg : visitMeetBound u D v K T (linePath p) x j)
    (hv : |β| ≤ v) (hk : K*|β| ≤ D^3)
    (hc : ∀ i ∈ I, (visitCore D 1 0 x j y m i).Nonempty ∧ (visitCore D 1 0 y m x j i).Nonempty)
    (hr : ∀ i ∈ I, visitReady u D 1 0 (linePath p) D K J H κ x j y m i)
    {X Y : Finset (Fin k)}
    {hn : ∀ i ∈ I, (visitBlockGuard u D 1 0 X i).Nonempty}
    {hm : ∀ i ∈ I, (visitBlockGuard u D 1 0 Y i).Nonempty}
    (hcl : (VisitLayout.of_guards u D 1 0 I X Y hn hm).clear u)
    (he : (VisitLayout.of_guards u D 1 0 I X Y hn hm).extreme u x j y m) :
    let P := visitRouteMarks (k:=k) u x j ∪ visitRouteMarks u y m
    let z := lineSteps k 0 u p
    let A := VisitLayout.of_guards u D 1 0 I X Y hn hm
    P.card ≤ j+m ∧ (A.scheme u).fits u D K (I.card*J) H κ z ∧
    ∃ W : VisitWitness (A.scheme u) (A.group u) u D D K v T z P,
      W.completeAt β ∧ W.left.total - W.right.total = visitCoreGap D 1 0 x j y m I := by
  obtain ⟨hp,hf,W,hw,_,_,heq⟩ := visit_guards_witness_exact
    hu hD hx hy ox oy hg hv hk hc hr hcl he
  exact ⟨hp,hf,W,hw,heq⟩

theorem visit_core_witness {k : ℕ} [NeZero k] {u v β T K J H κ : ℝ} {p : Path × Path}
    (hu : 0 < u) (hD : 0 < D)
    (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (hy : Route (latticeSites 0 u) 0 (u*k) y m)
    (ox : BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j)
    (oy : BestPath (latticeSites 0 u) (fee (linePath p) id β) y m)
    (hg : visitMeetBound u D v K T (linePath p) x j)
    (hv : |β| ≤ v) (hk : K*|β| ≤ D^3)
    (hc : ∀ i ∈ I, (visitCore D 1 0 x j y m i).Nonempty ∧ (visitCore D 1 0 y m x j i).Nonempty)
    (h₀ : ∀ i ∈ I, visitBlock D 1 0 0 ≠ i)
    (hr : ∀ i ∈ I, visitReady u D 1 0 (linePath p) D K J H κ x j y m i) :
    let P := visitRouteMarks (k:=k) u x j ∪ visitRouteMarks u y m
    let z := lineSteps k 0 u p
    P.card ≤ j+m ∧ ∃ X Y : Finset (Fin k), X.card ≤ 2*I.card ∧ Y.card ≤ 2*I.card ∧
      (∀ n ∈ X ∪ Y, visitBlock D 1 0 (visitTime u n) ∈ I) ∧
      ∃ (hX : ∀ i ∈ I, (visitBlockGuard u D 1 0 X i).Nonempty)
        (hY : ∀ i ∈ I, (visitBlockGuard u D 1 0 Y i).Nonempty),
        let A := VisitLayout.of_guards u D 1 0 I X Y hX hY
        A.clear u ∧ A.extreme u x j y m ∧ (A.scheme u).fits u D K (I.card*J) H κ z ∧
        ∃ W : VisitWitness (A.scheme u) (A.group u) u D D K v T z P,
          W.left.total - W.right.total = visitCoreGap D 1 0 x j y m I := by
  intro P z
  obtain ⟨X,Y,hX,hY,hb,hn,hm,hcl,he⟩ := visit_core_layout hu hx hy hc h₀
  obtain ⟨hp,hf,W,_,hw⟩ := visit_guards_witness hu hD hx hy ox oy hg hv hk hc hr hcl he
  exact ⟨hp,X,Y,hX,hY,hb,hn,hm,hcl,he,hf,W,hw⟩

end OracleCount.GridCone
