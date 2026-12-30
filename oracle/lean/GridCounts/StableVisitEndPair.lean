module
public import GridCounts.StableVisitPartnerRamp
public import GridCounts.StableVisitEndBound
public import GridCounts.StableVisitPairOpt
public import GridCounts.StableVisitPieceCapture
import Mathlib.Tactic

/-! # Comparing arbitrary residual stretches on two samples

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
All the source vertices lie in the right strips for the prediction
estimate. Pay one clipping loss in each direction.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k : ℕ} {A : VisitLayout k} {u D K J H κ v T b β a r W d G t M η σ C : ℝ}
    {p w : Path × Path} {P R : Finset (Fin k)}
    {X : VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u p) P}
    {Y : VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u w) R}

theorem VisitWitness.end_pair
    (hX : X.completeAt (linePrice u β)) (hY : Y.completeAt (linePrice u β))
    (hu : 0 < u) (hκ : 0 < κ) (hβ : |β| ≤ a) (hr : 0 < r) (hd : 0 < d)
    (hW : 4*D^2+2*κ*√u ≤ W)
    (hp : (A.scheme u).partners D b (lineSteps k 0 u p) (lineSteps k 0 u w) P R)
    (hf : (A.scheme u).fits u D K J H κ (lineSteps k 0 u p))
    (hg : (A.scheme u).fits u D K J H κ (lineSteps k 0 u w))
    (h₁ : visitPairOpt k u β a r (2*κ*√u) W t d G p w)
    (h₂ : visitPairOpt k u β a r (2*κ*√u) W t d G w p)
    (Z : Finset ℝ) :
    X.left.endBound Y.right Z ((1+2*(3*r)*t^2/d)*2) (G+G/2) ∧
    Y.right.endBound X.left Z ((1+2*(3*r)*t^2/d)*2) (G+G/2) := by
  have hx := X.refBest
  rw [hX.sample] at hx
  have hx₀ : BestPath (latticeSites 0 u) (fee (linePath p) id (linePrice u 0)) X.left.x X.left.j := by
    simpa only [show linePrice u 0 = 0 by simp [linePrice]] using hx
  obtain ⟨hc,hf₁⟩ := h₁ (γ:=0) (by simpa using (abs_nonneg β).trans hβ)
    hX.routeLeft hx₀
  obtain ⟨hc',hf₂⟩ := h₂ hβ hY.routeRight hY.bestRight
  have hL := VisitLayout.inner_lt (X:=X.left) hX.innerLeft (fun i => (X.markLeft.2 i).1)
  have hR := VisitLayout.inner_lt (X:=Y.right) hY.innerRight (fun i => (Y.markRight.2 i).1)
  constructor
  · refine VisitSections.end_bound hX.routeLeft X.markLeft.1 hL Z ?_ (by positivity) hd t hc
    intro I hi hs hfar
    refine hf₁ (hp.shift hf hu hκ) (.inr rfl) hY.routeRight hY.bestRight I hi hfar ?_
    intro i h
    obtain ⟨s,hs⟩ := hs i h
    obtain ⟨hl,hr⟩ := mem_Icc.mp (mem_filter.mp hs).1
    obtain ⟨n,_,hn,he,hh⟩ := (X.markLeft.2 s.1).2.2.2.2 i hl hr
    rw [he]
    exact (VisitLayout.partner_ramp_left hp hf hκ hn.1 hh (hY.centerRight n hn.1)).trans hW
  refine VisitSections.end_bound hY.routeRight Y.markRight.1 hR Z ?_ (by positivity) hd t hc'
  intro I hi hs hfar
  refine hf₂ (hp.symm.shift hg hu hκ) (.inl rfl) hX.routeLeft hx I hi hfar ?_
  intro i h
  obtain ⟨s,hs⟩ := hs i h
  obtain ⟨hl,hr⟩ := mem_Icc.mp (mem_filter.mp hs).1
  obtain ⟨n,_,hn,he,hh⟩ := (Y.markRight.2 s.1).2.2.2.2 i hl hr
  rw [he]
  exact (VisitLayout.partner_ramp_right hp.symm hg hκ hn.1 hh (hX.centerLeft n hn.1)).trans hW

end OracleCount.GridCone
