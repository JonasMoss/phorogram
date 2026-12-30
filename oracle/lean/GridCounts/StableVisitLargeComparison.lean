module
public import GridCounts.StableVisitRateRemainder
public import GridCounts.StableVisitLargePieces
import Mathlib.Tactic

/-! # Large discrepancies relative to the number of vertices

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Fix the absolute threshold before the count cap. The relative
threshold uses only the mark budget and the desired tolerance.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {ι : Type} [Fintype ι] {k : ℕ} {S : VisitScheme k} {U : ι → Set (Fin k)}
    {u D K v T b σ N C M η : ℝ} {P R : Finset (Fin k)} {z w : Fin k → ℝ}

def visitLargeComparison (k : ℕ) [NeZero k] (u D K J H κ v T C b σ M η : ℝ)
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
      X.largePieces Y b σ M η T ∨ Y.largePieces X b σ M η T

theorem visitCompared.large_pieces [NeZero k] {J H κ β : ℝ} {p p' : Path × Path}
    (h : visitCompared k u D K J H κ v T C b σ (3*T) β p p')
    (hM : 0 ≤ M) (hη : 0 ≤ η) (he : b + 4*b*M + η*(2*C) ≤ T) :
    visitLargeComparison k u D K J H κ v T C b σ M η p p' := by
  obtain ⟨l,r,a,P,R,hb,hp,hr,hf,hg,hs,X,Y,_,_,_,_,hw⟩ := h
  have h₁ : (Fintype.card ↥(visitFlagLayout u D a).blocks:ℝ) ≤ b := by simpa using hb
  have h₂ : T ≤ 3*T-(T+b)-4*b*M-η*(2*C) := by linarith only [he]
  refine ⟨l,r,a,P,R,hb,hp,hr,hf,hg,hs,X,Y,?_⟩
  rcases hw with h|h
  · obtain ⟨Z,hz,ha,hl⟩ := X.large_pieces Y h h₁ hp hr hM hη
    exact .inl ⟨Z,hz,ha,fun U hU hc g hg => h₂.trans (hl U hU hc g hg)⟩
  obtain ⟨Z,hz,ha,hl⟩ := Y.large_pieces X h h₁ hr hp hM hη
  exact .inr ⟨Z,hz,ha,fun U hU hc g hg => h₂.trans (hl U hU hc g hg)⟩

theorem visit_large_budget {ε : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) :
    ∃ c > (0:ℝ), ∀ C > (0:ℝ), ∃ η > (0:ℝ), ∀ L ≥ (1:ℝ), ∀ t > (0:ℝ),
      c*t + 4*(c*t)*M + η*(2*(C*t)) ≤ ε*L*t := by
  let c := ε/2/(1+4*M)
  refine ⟨c,by unfold c; positivity,?_⟩
  intro C hC
  let η := ε/2/(2*C)
  refine ⟨η,by unfold η; positivity,?_⟩
  intro L hL t ht
  have h₁ : c*(1+4*M) = ε/2 := div_mul_cancel₀ _ (by positivity)
  have h₂ : η*(2*C) = ε/2 := div_mul_cancel₀ _ (by positivity)
  linarith only [congrArg (· * t) h₁,congrArg (· * t) h₂,
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hε.le hL) ht.le]

end OracleCount.GridCone
