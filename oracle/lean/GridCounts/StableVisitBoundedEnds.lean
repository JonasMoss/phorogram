module
public import GridCounts.StableVisitBoundedBudget
public import GridCounts.StableVisitHighEnds
public import GridCounts.StableVisitReturnCuts
public import GridCounts.StableVisitSubdivide
import Mathlib.Tactic

/-! # Long differences on bounded pieces without low returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Start with the original missed times. Cut again and use the
subinterval estimates on this new family. This requires neither
preserving the original trimmings nor budgeting the extra cuts
in the exchange itself.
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
    {s B F : ℝ} {Z₀ Z : Finset ℝ}
    {N N' F' G' E ζ : ℝ}
    {ρ K₀ η₀ M₀ : ℝ} {n : ℕ}


def VisitWitness.boundedAt
    (X : VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u p) P)
    (Y : VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u w) R)
    (σ M F η B E t d H : ℝ) (n : ℕ) (Z : Finset ℝ) : Prop :=
  (Z.card:ℝ) ≤ 12*E ∧ X.agree Y Z ∧
    X.left.pieceWidths Z n t d H ∧ Y.right.pieceWidths Z n t d H ∧
    (∀ i, visitReturns (linePath p) B 0 X.left Y.right Z i = ∅) ∧
    ((Fintype.card ↥A.blocks:ℝ) ≤ E ∧ ∃ G : ℝ,
      Y.right.endBound X.left Z F G ∧ T/16 + 2*(3*G+F*(20*(12*E))) ≤ T/8) ∧
    visitHighEnds (linePath p) (linePath w) X.left Y.right Z σ M F η F 1 B (T/16)

def VisitWitness.boundedEnds
    (X : VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u p) P)
    (Y : VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u w) R)
    (σ M F η B E t d H : ℝ) (n : ℕ) : Prop :=
  ∃ Z : Finset ℝ, X.boundedAt Y σ M F η B E t d H n Z

theorem VisitWitness.bounded_ends_after (Z₁ : Finset ℝ)
    (hX : X.completeAt β) (hY : Y.completeAt β)
    (h : X.sparseEnds Y b σ M₀ F' η₀ (T/4) G' B (5*E))
    (hf : ∀ Z, X.left.endBound Y.right Z F G ∧ Y.right.endBound X.left Z F G)
    (hb : (Fintype.card ↥A.blocks:ℝ) ≤ b) (hb' : b + Z₁.card ≤ E) (hE : ρ*t ≤ E)
    (hF : 1 ≤ F) (hσ : |σ| ≤ 1) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (ht : 0 < t) (hK : 0 < K₀) (hρ : 0 < ρ) (hd : 0 < d) (hn : 0 < n) (hp : K₀ ≤ ρ*n)
    (h₁ : visitWidthTest t K₀ ρ d X.left.x X.left.j)
    (h₂ : visitWidthTest t K₀ ρ d Y.right.x Y.right.j)
    (ha : T/8 + 8*G + 2*(13*E)*(16*F*(M+1)) + η/2*(2*(K₀*t)) + 12*E ≤ T/4)
    (he : T/16 + 2*(3*G+F*(20*(12*E))) ≤ T/8) :
    ∃ Z ⊇ Z₁, X.boundedAt Y σ M F η B E t (d/2) (exp (K₀/ρ)) n Z := by
  obtain ⟨_,Z₀,hz,hag,hh⟩ := h
  obtain ⟨hl,hr⟩ := hh Z₀ ⟨Subset.rfl,fun _ _ ht => ht,fun _ _ ht => ht⟩ hz.le
  rw [hY.sample] at hl
  have hj := VisitLayout.inner_lt (X:=X.left) hX.innerLeft (fun i => (X.markLeft.2 i).1)
  have hm := VisitLayout.inner_lt (X:=Y.right) hY.innerRight (fun i => (Y.markRight.2 i).1)
  obtain ⟨Z,hZ,hZ₁,hc,hw,hw',hret⟩ :=
    visit_bounded_cuts_after Z₁ hX.routeLeft hY.routeRight hj hm ht hK hρ hd hn hp
      hE ((add_le_add hz.le le_rfl).trans hb') h₁ h₂ hr
  have hi := hb.trans ((le_add_of_nonneg_right (Nat.cast_nonneg Z₁.card)).trans hb')
  have hc' := (add_le_add hi hc).trans_eq (show E+12*E = 13*E by ring)
  have hx := (markBudget_ge ht hX.routeLeft.inc).trans h₁.1
  have hy := (markBudget_ge ht hY.routeRight.inc).trans h₂.1
  have hs := hl.subdivide hZ hX.routeLeft hY.routeRight X.markLeft.1 Y.markRight.1
    hj hm hc' hF hM hσ hη (hf Z).1 (hf Z).2 (T:=T/8)
    ((add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((add_le_add hx hy).trans_eq (two_mul _).symm) (by positivity))) hc).trans ha)
  refine ⟨Z,hZ₁,hc,?_,hw,hw',hret,⟨hi,G,(hf Z).2,he⟩,?_⟩
  · intro i
    obtain ⟨e,f,hx',hy'⟩ := hag i
    exact ⟨e,f,fun j h₁ h₂ hn => hx' j h₁ h₂ (fun h => hn (hZ h)),
      fun j h₁ h₂ hn => hy' j h₁ h₂ (fun h => hn (hZ h))⟩
  have hE' := (mul_pos hρ ht).le.trans hE
  refine hs.high hσ hX.routeLeft hY.routeRight Y.markRight.1
    (fun i => (hj i).le) (fun i => (hm i).le) (hi.trans (by linarith)) hc hF
    one_pos (hf Z).1 (hf Z).2 (E:=0) ?_ ?_
  · simp [hret]
  simpa only [mul_zero,add_zero] using he

theorem VisitWitness.bounded_ends
    (hX : X.completeAt β) (hY : Y.completeAt β)
    (h : X.sparseEnds Y b σ M₀ F' η₀ (T/4) G' B (5*E))
    (hf : ∀ Z, X.left.endBound Y.right Z F G ∧ Y.right.endBound X.left Z F G)
    (hb : (Fintype.card ↥A.blocks:ℝ) ≤ b) (hb' : b ≤ E) (hE : ρ*t ≤ E)
    (hF : 1 ≤ F) (hσ : |σ| ≤ 1) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (ht : 0 < t) (hK : 0 < K₀) (hρ : 0 < ρ) (hd : 0 < d) (hn : 0 < n) (hp : K₀ ≤ ρ*n)
    (h₁ : visitWidthTest t K₀ ρ d X.left.x X.left.j)
    (h₂ : visitWidthTest t K₀ ρ d Y.right.x Y.right.j)
    (ha : T/8 + 8*G + 2*(13*E)*(16*F*(M+1)) + η/2*(2*(K₀*t)) + 12*E ≤ T/4)
    (he : T/16 + 2*(3*G+F*(20*(12*E))) ≤ T/8) :
    X.boundedEnds Y σ M F η B E t (d/2) (exp (K₀/ρ)) n := by
  obtain ⟨Z,_,hz⟩ := VisitWitness.bounded_ends_after ∅ hX hY h hf hb
    (by simpa using hb') hE hF hσ hM hη ht hK hρ hd hn hp h₁ h₂ ha he
  exact ⟨Z,hz⟩

end OracleCount.GridCone
