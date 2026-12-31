module
public import GridCounts.StableVisitLayoutFit
public import GridCounts.StableVisitTubeClose
import Mathlib.Tactic

/-! # The interpolated height at a site of an exchange

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The interpolant between anchors stays inside their strip. Any height
recorded in that strip is within twice the radius of the interpolant.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k j : ℕ} {A : VisitLayout k} {u D K v : ℝ} {x : ℕ → ℝ}
    {p : Path × Path} {a c : ℕ → Fin k} {n : Fin k}

theorem VisitLayout.ramp_center_sharp
    (hb : 0 < A.b) (hN : 0 < A.N) (hD : A.N*A.b ≤ D)
    (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (ox : BestPath (latticeSites 0 u) (fee (linePath p) id v) x j)
    (hs : A.spans u a c x j)
    (ha : ∀ i, A.overlap u i ⊆ Set.Ioo (visitTime u (a i)) (visitTime u (c i)))
    (hv : K*|v| ≤ D^3) (hk : ∀ i ∈ A.blocks, visitLoad A.b A.N A.r x j i ≤ K)
    (hn : n ∈ A.sites u) :
    |rampHeight (linePath p) x j (visitTime u n) - linePath p 0 -
      A.center u a c (visitHeights (lineSteps k 0 u p)) n| ≤ D^2 := by
  obtain ⟨s,t,ht,hl,hr⟩ := hs _ hn.1
  obtain ⟨h₁,h₂⟩ := hx.visit_span hb hN ht
  obtain ⟨l,hs',ht',hl',hr',_⟩ := hx.visit_inside_block hb ht
    (hl.trans_le (ha _ hn.2.2).1.le) ((ha _ hn.2.2).2.le.trans_eq hr.symm)
  have h := hx.tube_chord_sharp ht.1 ht.2.1.le hs' ht' (h₁.trans hD)
    ((mul_le_mul_of_nonneg_right (h₂.trans (hk _ hn.1)) (abs_nonneg _)).trans hv)
    (ox.visit_direct ht.1 ht.2.1.le) hl' hr'
  rw [hx.rampHeight_chord _ (ht'.trans ht.2.1) hl' hr',center,ite_eq_left hn]
  rw [hl,hr] at h
  refine le_trans ?_ h
  rw [visitAnchorChord,visitHeights_steps,visitHeights_steps,splitChord,splitChord]
  unfold visitTime
  exact le_of_eq (congrArg abs (by ring))

theorem VisitLayout.ramp_center
    (hb : 0 < A.b) (hN : 0 < A.N) (hD : A.N*A.b ≤ D)
    (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (ox : BestPath (latticeSites 0 u) (fee (linePath p) id v) x j)
    (hs : A.spans u a c x j)
    (ha : ∀ i, A.overlap u i ⊆ Set.Ioo (visitTime u (a i)) (visitTime u (c i)))
    (hv : K*|v| ≤ D^3) (hk : ∀ i ∈ A.blocks, visitLoad A.b A.N A.r x j i ≤ K)
    (hn : n ∈ A.sites u) :
    |rampHeight (linePath p) x j (visitTime u n) - linePath p 0 -
      A.center u a c (visitHeights (lineSteps k 0 u p)) n| ≤ 2*D^2 :=
  (ramp_center_sharp hb hN hD hx ox hs ha hv hk hn).trans (by linarith [sq_nonneg D])

theorem VisitLayout.ramp_hit
    (hb : 0 < A.b) (hN : 0 < A.N) (hD : A.N*A.b ≤ D)
    (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (ox : BestPath (latticeSites 0 u) (fee (linePath p) id v) x j)
    (hs : A.spans u a c x j)
    (ha : ∀ i, A.overlap u i ⊆ Set.Ioo (visitTime u (a i)) (visitTime u (c i)))
    (hv : K*|v| ≤ D^3) (hk : ∀ i ∈ A.blocks, visitLoad A.b A.N A.r x j i ≤ K)
    (hn : n ∈ A.sites u)
    (hh : |visitHeights (lineSteps k 0 u p) n -
      A.center u a c (visitHeights (lineSteps k 0 u p)) n| ≤ 2*D^2) :
    |rampHeight (linePath p) x j (visitTime u n) - linePath p (visitTime u n)| ≤ 4*D^2 := by
  have h := ramp_center hb hN hD hx ox hs ha hv hk hn
  rw [visitHeights_steps] at hh
  rw [← sub_sub_sub_cancel_right _ _ (linePath p 0)]
  rw [abs_sub_comm] at hh
  exact (abs_sub_le _ _ _).trans ((add_le_add h hh).trans_eq (by ring))

end OracleCount.GridCone
