module
public import GridCounts.StableVisitPartnerRamp
public import GridCounts.StableVisitOneSide
public import GridCounts.StableVisitPairOpt
public import GridCounts.StableVisitPieceCapture
import Mathlib.Tactic

/-! # All one-sided pieces of a paired comparison

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each marked knot predicts the other polygon at its time, including
missed sites. The far starts cost G and the near starts are charged
to just two extremes per nonempty piece.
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

def visitOneLoss (G r t d b : ℝ) : ℝ :=
  G + (G/2 + (1+2*(3*r)*t^2/d)*(4*(b+b)))

theorem VisitWitness.one_pair
    (hX : X.completeAt (linePrice u β)) (hY : Y.completeAt (linePrice u β))
    (hu : 0 < u) (hκ : 0 < κ) (hβ : |β| ≤ a) (hr : 0 < r) (hd : 0 < d)
    (hW : 4*D^2+2*κ*√u ≤ W) (hb : (Fintype.card ↥A.blocks:ℝ) ≤ b)
    (hp : (A.scheme u).partners D b (lineSteps k 0 u p) (lineSteps k 0 u w) P R)
    (hf : (A.scheme u).fits u D K J H κ (lineSteps k 0 u p))
    (hg : (A.scheme u).fits u D K J H κ (lineSteps k 0 u w))
    (h₁ : visitPairOpt k u β a r (2*κ*√u) W t d G p w)
    (h₂ : visitPairOpt k u β a r (2*κ*√u) W t d G w p)
    {Z : Finset ℝ} (hz : (Z.card:ℝ) ≤ b) :
    (∑ s with Y.right.piece Z s = ∅, ((X.left.piece Z s).card:ℝ)) ≤ visitOneLoss G r t d b ∧
    (∑ s with X.left.piece Z s = ∅, ((Y.right.piece Z s).card:ℝ)) ≤ visitOneLoss G r t d b := by
  have hx := X.refBest
  rw [hX.sample] at hx
  have hx₀ : BestPath (latticeSites 0 u) (fee (linePath p) id (linePrice u 0)) X.left.x X.left.j := by
    simpa only [show linePrice u 0 = 0 by simp [linePrice]] using hx
  obtain ⟨hc,hf₁⟩ := h₁ (γ:=0) (by simpa using (abs_nonneg β).trans hβ)
    hX.routeLeft hx₀
  obtain ⟨hc',hf₂⟩ := h₂ hβ hY.routeRight hY.bestRight
  have hm := mul_le_mul_of_nonneg_left (add_le_add hb hz) (by norm_num : (0:ℝ) ≤ 4)
  have he := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1+2*(3*r)*t^2/d)
  have hL := VisitLayout.inner_lt (X:=X.left) hX.innerLeft (fun i => (X.markLeft.2 i).1)
  have hR := VisitLayout.inner_lt (X:=Y.right) hY.innerRight (fun i => (Y.markRight.2 i).1)
  constructor
  · refine (VisitSections.one_side hX.routeLeft X.markLeft.1 hL
      (VisitLayout.piece_capture (X:=X.left) (Y:=Y.right) hX.innerLeft hY.innerRight
        hX.pos hY.routeRight hu Z) ?_ (by positivity : 0 < 3*r) hd t).trans
      (add_le_add (le_refl G) (add_le_add hc he))
    intro I hi hs hfar
    refine hf₁ (hp.shift hf hu hκ) (.inr rfl) hY.routeRight hY.bestRight I hi hfar ?_
    intro i h
    obtain ⟨s,hs⟩ := hs i h
    obtain ⟨hl,hr⟩ := mem_Icc.mp (mem_filter.mp hs).1
    obtain ⟨n,_,hn,he,hh⟩ := (X.markLeft.2 s.1).2.2.2.2 i hl hr
    rw [he]
    exact (VisitLayout.partner_ramp_left hp hf hκ hn.1 hh (hY.centerRight n hn.1)).trans hW
  refine (VisitSections.one_side hY.routeRight Y.markRight.1 hR
    (VisitLayout.piece_capture (X:=Y.right) (Y:=X.left) hY.innerRight hX.innerLeft
      hY.pos hX.routeLeft hu Z) ?_ (by positivity : 0 < 3*r) hd t).trans
    (add_le_add (le_refl G) (add_le_add hc' he))
  intro I hi hs hfar
  refine hf₂ (hp.symm.shift hg hu hκ) (.inl rfl) hX.routeLeft hx I hi hfar ?_
  intro i h
  obtain ⟨s,hs⟩ := hs i h
  obtain ⟨hl,hr⟩ := mem_Icc.mp (mem_filter.mp hs).1
  obtain ⟨n,_,hn,he,hh⟩ := (Y.markRight.2 s.1).2.2.2.2 i hl hr
  rw [he]
  exact (VisitLayout.partner_ramp_right hp.symm hg hκ hn.1 hh (hX.centerLeft n hn.1)).trans hW

end OracleCount.GridCone
