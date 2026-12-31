module
public import GridCounts.StableVisitResetCopy
import Mathlib.Tactic

/-! # One common family of cuts with reference optimality

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Reserve room for the contact and zero-price cuts before subdivision.
The high-vertex estimate then suffices at the prescribed radius.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k l r n₀ : ℕ} [NeZero k] {a : VisitFlag k l r}
    {u D K v T β s δ J H κ b τ B : ℝ} {p w : Path × Path} {P R : Finset (Fin k)}
    {X : VisitWitness ((visitFlagLayout u D a).scheme u) ((visitFlagLayout u D a).group u)
      u D D K v T (lineSteps k 0 u p) P}
    {Y : VisitWitness ((visitFlagLayout u D a).scheme u) ((visitFlagLayout u D a).group u)
      u D D K v T (lineSteps k 0 u w) R}
    {σ M F η E t d G M₀ F' η₀ G' K₀ ρ : ℝ} {n : ℕ}

def VisitWitness.chordEnds {A : VisitLayout k}
    (X : VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u p) P)
    (Y : VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u w) R)
    (σ M F η B E t d H : ℝ) (n : ℕ) (β : ℝ) : Prop :=
  ∃ Z : Finset ℝ, X.disjointAt Y σ M F η B E t d H n Z ∧
    Y.right.chordBest Z (latticeSites 0 u) (linePath p) β (n*H/t^2) ∧
    Y.right.zeroBest Z (latticeSites 0 u) (linePath p)

theorem VisitWitness.chord_ends (hu : 0 < u)
    (hX : X.completeAt β) (hY : Y.completeAt β)
    (hex : Y.extra hu a s (exp (K₀/ρ)/t^2) τ n₀)
    (hr : ((visitFlagLayout u D a).scheme u).partners D δ
      (lineSteps k 0 u p) (lineSteps k 0 u w) P R)
    (hp' : ((visitFlagLayout u D a).scheme u).fits u D K J H κ (lineSteps k 0 u p))
    (hw : ((visitFlagLayout u D a).scheme u).fits u D K J H κ (lineSteps k 0 u w))
    (h : X.sparseEnds Y δ σ M₀ F' η₀ (T/4) G' B (5*E))
    (hf : ∀ Z, X.left.endBound Y.right Z F G ∧ Y.right.endBound X.left Z F G)
    (hb : (Fintype.card ↥(visitFlagLayout u D a).blocks:ℝ) ≤ δ)
    (hb' : 3*δ + τ ≤ E/2) (hE : ρ*t ≤ E)
    (hF : 1 ≤ F) (hσ : |σ| ≤ 1) (hM : 4*F ≤ M) (hη : 0 ≤ η)
    (ht : 0 < t) (hK : 0 < K₀) (hρ : 0 < ρ) (hd : 0 < d) (hn : 0 < n) (hp : K₀ ≤ ρ*n)
    (h₁ : visitWidthTest t K₀ ρ d X.left.x X.left.j)
    (h₂ : visitWidthTest t K₀ ρ d Y.right.x Y.right.j)
    (ha : T/8 + 8*G + 2*(13*E)*(16*F*(M+1)) + η/2*(2*(K₀*t)) + 12*E ≤ T/4)
    (he : T/16 + 2*(3*G+F*(20*(12*E))) ≤ T/8)
    (hT : 0 < T) (hB : 8*(n*exp (K₀/ρ)/t^2)^2 ≤ B)
    (hs : 2*(n*exp (K₀/ρ)/t^2)^2 ≤ s) (hv : n*|β| ≤ (n*exp (K₀/ρ)/t^2)^3)
    (hreset : ∃ C : Finset ℝ, (C.card:ℝ) ≤ E/2 ∧ visitReset (latticeSites 0 u) (linePath w)
      Y.right.x Y.right.j C) :
    X.chordEnds Y σ M F η B E t (d/2) (exp (K₀/ρ)) n β := by
  obtain ⟨Z₁,h₀,hcopy⟩ := VisitWitness.extra_copies hu hX hY hex hr hp' hw
  obtain ⟨C,hC,hreset⟩ := hreset
  have hδ : δ + ((Z₁ ∪ C).card:ℝ) ≤ E := by
    have hu' := (Nat.cast_le (α:=ℝ)).mpr (card_union_le Z₁ C)
    rw [Nat.cast_add] at hu'
    linarith only [hu',hb',h₀,hC]
  obtain ⟨Z,hZ,hb⟩ := VisitWitness.bounded_ends_after (Z₁ ∪ C) hX hY h hf hb hδ hE hF hσ
    (by linarith only [hM,hF]) hη ht hK hρ hd hn hp h₁ h₂ ha he
  have h' := VisitWitness.disjoint_at hX hY hb ht (exp_pos _) hF hM hσ hB
  obtain ⟨hc,hheight⟩ := hcopy Z (subset_union_left.trans hZ)
  have hgap := h'.2.2.2.2.2.height hT hX.routeLeft (fun i => (X.markLeft.2 i).2.1) hheight
  have hh : 2*(n*exp (K₀/ρ)/t^2)^2 ≤ min s (D^2) :=
    le_min hs (by linarith only [hB,hgap])
  exact ⟨Z,h',hc.chordBest hY.routeRight hY.bestRight (fun i => (Y.markRight.2 i).2.1)
    h'.2.2.2.1 ht (exp_pos _) hh hv,
    hc.zeroBest hY.routeRight (fun i => (Y.markRight.2 i).2.1) h'.2.2.2.1 ht (exp_pos _) hh
      hreset (subset_union_right.trans hZ)⟩

end OracleCount.GridCone
