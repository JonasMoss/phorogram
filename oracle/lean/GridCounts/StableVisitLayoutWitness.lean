module
public import GridCounts.StableVisitLayoutSelect
import Mathlib.Tactic

/-! # Exact signed counts in a common anchor layout

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The correction for passing from starts to edges cancels block by block.
The scheme, candidate bound and groups use just the layout.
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

theorem VisitLayout.witness {β T : ℝ}
    (hu : 0 < u) (hb : 0 < A.b) (hN : 0 < A.N) (hD : A.N*A.b ≤ D)
    (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (hy : Route (latticeSites 0 u) 0 (u*k) y m)
    (ox : BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j)
    (oy : BestPath (latticeSites 0 u) (fee (linePath p) id β) y m)
    (hg : visitMeetBound u D v K T (linePath p) x j)
    (hv : |β| ≤ v) (hk : K*|β| ≤ D^3)
    (hc : A.clear u) (xs : A.spans u A.a A.c x j) (ys : A.spans u A.d A.e y m)
    (xn : ∀ i, (visitInner A u x j i).Nonempty) (yn : ∀ i, (visitInner A u y m i).Nonempty)
    (hr : ∀ i ∈ A.blocks, visitReady u A.b A.N A.r (linePath p) D K J H κ x j y m i) :
    let P := visitRouteMarks (k:=k) u x j ∪ visitRouteMarks u y m
    let z := lineSteps k 0 u p
    P.card ≤ j+m ∧ (A.scheme u).fits u D K (A.blocks.card*J) H κ z ∧
    ∃ W : VisitWitness (A.scheme u) (A.group u) u D D K v T z P,
      W.left.total - W.right.total =
        ∑ i : ↥A.blocks, (((visitInner A u x j i).card:ℝ) - (visitInner A u y m i).card) := by
  intro P z
  refine ⟨(card_union_le _ _).trans (Nat.add_le_add (hx.visit_marks hu).1 (hy.visit_marks hu).1),
    fits xs ys hr,?_⟩
  have hw (i) (hi : i ∈ A.blocks) :
      visitLoad A.b A.N A.r x j i + visitLoad A.b A.N A.r y m i ≤ K := (hr i hi).1.1
  have hd : 0 ≤ D := le_trans (by positivity) hD
  obtain ⟨a,b,hl,hl'⟩ := select hu hb hN hD hx ox hc xs (fun _ _ h => h.1)
    (by rw [abs_zero,mul_zero]; positivity)
    (fun i hi => (le_add_of_nonneg_right (by unfold visitLoad; positivity)).trans (hw i hi))
    (P:=P) (subset_union_left) xn
  obtain ⟨c,d,hr,hr'⟩ := select hu hb hN hD hy oy hc ys (fun _ _ h => h.2) hk
    (fun i hi => (le_add_of_nonneg_left (by unfold visitLoad; positivity)).trans (hw i hi))
    (P:=P) (subset_union_right) yn
  refine ⟨⟨p,⟨x,j,a,b⟩,⟨y,m,c,d⟩,rfl,A.affine u _,⟨_,hx⟩,ox,hg,⟨β,hv,oy⟩,hl,hr⟩,?_⟩
  rw [sum_sub_distrib,← hl',← hr']
  exact (add_sub_add_right_eq_sub _ _ _).symm

end OracleCount.GridCone
