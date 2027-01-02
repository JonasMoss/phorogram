module
public import GridCounts.StableVisitDisjointComparison
public import GridCounts.StableVisitChordSection
public import GridCounts.StableVisitExtraCopies
import Mathlib.Tactic

/-! # Testing all subsegments after the cuts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A contributing high vertex forces the exchange radius to cover the
required chord strips. This avoids a second choice of the exchange width.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {ι : Type} {X Y : VisitSections ι} {Z : Finset ℝ} {W W' : ℝ → ℝ}
    {S : Set ℝ} {L b B E G F ζ M σ A η N T : ℝ}
    {Z' : Finset ℝ} {K t ρ d : ℝ} {P : ℕ}

/-- Local optimality on the reference sample, with the same signed price. -/
def VisitSections.chordBest (Y : VisitSections ι) (Z : Finset ℝ)
    (S : Set ℝ) (W : ℝ → ℝ) (v D : ℝ) : Prop :=
  ∀ i, ∀ a ∈ Y.piece Z i, ∀ b ∈ Y.piece Z i, a < b →
    BestPath (visitChordSites S W D (Y.x a) (Y.x b)) (fee W id v)
      (fun j => Y.x (a+j)) (b-a)

theorem VisitSections.copies.chordBest {V : ℝ → ℝ} {v u D s : ℝ}
    (h : Y.copies u W V Z (D/t^2) s)
    (hy : Route (latticeSites 0 u) 0 L Y.x Y.j) (oy : BestPath (latticeSites 0 u) (fee V id v) Y.x Y.j)
    (hj : ∀ i, Y.b i ≤ Y.j) (hw : Y.pieceWidths Z P t d D)
    (ht : 0 < t) (hD : 0 < D) (hs : 2*(P*D/t^2)^2 ≤ s)
    (hv : P*|v| ≤ (P*D/t^2)^3) :
    Y.chordBest Z (latticeSites 0 u) W v (P*D/t^2) := by
  intro i a ha b hb hab
  obtain ⟨e,f,he,hc⟩ := h i
  have hm {n : ℕ} (hl : a ≤ n) (hr : n ≤ b) := Y.piece_between hy (hj i.1) ha hb hl hr
  have hn : (↑(b-a):ℝ) ≤ P := by
    have hsub : Finset.Ico a b ⊆ Y.piece Z i :=
      fun _ h => hm (mem_Ico.mp h).1 (mem_Ico.mp h).2.le
    simpa using (Nat.cast_le (α:=ℝ)).mpr ((card_le_card hsub).trans (hw i).1)
  refine oy.visit_chord_section (e:=e) (f:=f) hab (Y.piece_le (hj i.1) hb)
    (hw.span ht hD hy (hj i.1) ha hb) ((mul_le_mul_of_nonneg_right hn (abs_nonneg v)).trans hv)
    (fun j hl hr => he j (hm hl hr)) ?_
  intro j hl hr z hz h₁ h₂ hh
  have hj' := hm hl hr.le
  exact hc j hj' (hm (hl.trans (Nat.le_succ j)) hr)
    ((le_div_iff₀ (by positivity : 0 < t^2)).mpr ((hw i).2 j hj').2) z hz h₁ h₂ (hh.trans hs)

theorem visitDisjointEnds.height {D : ℝ}
    (h : visitDisjointEnds W W' X Y Z σ M F η B D T) (hT : 0 < T)
    (hx : Route S 0 L X.x X.j) (hj : ∀ i, X.b i ≤ X.j) {Q : ℝ}
    (hc : ∀ i, ∀ j ∈ Y.piece Z i, |W (Y.x j) - rampHeight W X.x X.j (Y.x j)| ≤ 4*Q^2) :
    B < 4*Q^2 := by
  obtain ⟨I,U,V,hi,hs⟩ := h
  have hn : I.Nonempty := by
    by_contra! he
    rw [he,sum_empty] at hs
    linarith
  obtain ⟨i,hi'⟩ := hn
  obtain ⟨hu,hv,_,⟨l,r,hl,he⟩,_⟩ := hi i hi'
  have hm : l ∈ visitHigh W B X Y (U i) (V i) := by
    change visitHigh W B X Y (U i) (V i) = Finset.Icc l r at he
    rw [he]
    exact mem_Icc.mpr ⟨le_rfl,hl.le⟩
  obtain ⟨hm,j,_,hj',hp,hq,hg⟩ := mem_filter.mp hm
  have hh := hc i l (hv hm)
  rw [hx.rampHeight_chord W (X.piece_le (hj i.1) (hu hj')) hp.le hq.le] at hh
  exact hg.trans_le hh

end OracleCount.GridCone
