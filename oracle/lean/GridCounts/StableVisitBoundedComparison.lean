module
public import GridCounts.StableVisitBoundedEnds
import Mathlib.Tactic

/-! # One comparison with all exceptional starts removed

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Either choice of reference path has the required width bounds
on the same event. In the chosen direction use the entire gap
before cutting again, so the original minimum length may be zero.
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


theorem VisitWitness.width_tests {a₀ : ℝ}
    (hX : X.completeAt (linePrice u β)) (hβ : |β| ≤ a₀)
    (h : visitWidthLaw k u t K₀ ρ d a₀ p) :
    visitWidthTest t K₀ ρ d X.left.x X.left.j ∧ visitWidthTest t K₀ ρ d X.right.x X.right.j := by
  have h₀ : |(0:ℝ)| ≤ a₀ := by rw [abs_zero]; exact (abs_nonneg _).trans hβ
  have ho := X.refBest
  rw [hX.sample] at ho
  exact ⟨h h₀ hX.routeLeft (by simpa [linePrice] using ho),h hβ hX.routeRight hX.bestRight⟩

def visitBoundedComparison (k : ℕ) [NeZero k] (u D K J H κ v T C b σ M η β F B E t d D' : ℝ) (n : ℕ)
    (p w : Path × Path) : Prop :=
  ∃ (l r : ℕ) (a : VisitFlag k l r) (U V : Finset (Fin k)),
    let A := visitFlagLayout u D a
    let z := lineSteps k 0 u p
    let z' := lineSteps k 0 u w
    (A.blocks.card:ℝ) ≤ b ∧ (U.card:ℝ) ≤ C ∧ (V.card:ℝ) ≤ C ∧
    (A.scheme u).fits u D K J H κ z ∧ (A.scheme u).fits u D K J H κ z' ∧
    (A.scheme u).partners D b z z' U V ∧
    ∃ (X : VisitWitness (A.scheme u) (A.group u) u D D K v T z U)
      (Y : VisitWitness (A.scheme u) (A.group u) u D D K v T z' V),
      X.completeAt (linePrice u β) ∧ Y.completeAt (linePrice u β) ∧
      (X.boundedEnds Y σ M F η B E t d D' n ∨ Y.boundedEnds X σ M F η B E t d D' n)

theorem visitSparseComparison.bounded_ends [NeZero k] {a₀ d₀ : ℝ}
    (h : visitSparseComparison k u D K J H κ v T C b σ M₀ η₀ β F' (T/4) G' B (5*E) p w)
    (hu : 0 < u) (hκ : 0 < κ) (hβ : |β| ≤ a) (hr : 0 < r) (hd : 0 < d)
    (hW : 4*D^2+2*κ*√u ≤ W) (hσ : |σ| ≤ 1) (hM : 0 ≤ M) (hη : 0 ≤ η) (hF : 1 ≤ F)
    (h₁ : visitPairOpt k u β a r (2*κ*√u) W t d G p w)
    (h₂ : visitPairOpt k u β a r (2*κ*√u) W t d G w p)
    (hf' : F = (1+2*(3*r)*t^2/d)*2)
    (hb₀ : b ≤ E) (hE : ρ*t ≤ E) (hβ' : |β| ≤ a₀)
    (ht : 0 < t) (hK : 0 < K₀) (hρ : 0 < ρ) (hd₀ : 0 < d₀) (hn : 0 < n) (hc : K₀ ≤ ρ*n)
    (hw₁ : visitWidthLaw k u t K₀ ρ d₀ a₀ p) (hw₂ : visitWidthLaw k u t K₀ ρ d₀ a₀ w)
    (ha : T/8 + 8*(G+G/2) + 2*(13*E)*(16*F*(M+1)) + η/2*(2*(K₀*t)) + 12*E ≤ T/4)
    (he : T/16 + 2*(3*(G+G/2)+F*(20*(12*E))) ≤ T/8) :
    visitBoundedComparison k u D K J H κ v T C b σ M η β F B E t (d₀/2) (exp (K₀/ρ)) n p w := by
  obtain ⟨l,r',f,P,R,hb,hP,hR,hf,hg,hp,X,Y,hX,hY,hw⟩ := h
  have hb' : (Fintype.card ↥(visitFlagLayout u D f).blocks:ℝ) ≤ b := by simpa using hb
  obtain ⟨hx,hx'⟩ := VisitWitness.width_tests hX hβ' hw₁
  obtain ⟨hy,hy'⟩ := VisitWitness.width_tests hY hβ' hw₂
  refine ⟨l,r',f,P,R,hb,hP,hR,hf,hg,hp,X,Y,hX,hY,?_⟩
  subst F
  rcases hw with h|h
  · exact .inl (VisitWitness.bounded_ends hX hY h
      (VisitWitness.end_pair hX hY hu hκ hβ hr hd hW hp hf hg h₁ h₂)
      hb' hb₀ hE hF hσ hM hη ht hK hρ hd₀ hn hc hx hy' ha he)
  exact .inr (VisitWitness.bounded_ends hY hX h
    (VisitWitness.end_pair hY hX hu hκ hβ hr hd hW hp.symm hg hf h₂ h₁)
    hb' hb₀ hE hF hσ hM hη ht hK hρ hd₀ hn hc hy hx' ha he)

end OracleCount.GridCone
