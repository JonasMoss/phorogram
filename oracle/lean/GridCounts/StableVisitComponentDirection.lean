module
public import GridCounts.StableVisitComponentGap
import Mathlib.Tactic

/-! # A signed remainder independent of the section count cap

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose a direction and remove fewer than δ times. Every later
subdivision between knots still leaves the same signed lower bound.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {ι : Type} [Fintype ι] {k : ℕ} {S : VisitScheme k} {U : ι → Set (Fin k)}
    {u D B C v T K J H κ δ σ N : ℝ} {P R : Finset (Fin k)} {z w : Fin k → ℝ}

def VisitWitness.largeRemainder (A : VisitWitness S U u D B C v T z P)
    (F : VisitWitness S U u D B C v T w R) (δ σ N : ℝ) : Prop :=
  ∃ Z₀ : Finset ℝ, (Z₀.card:ℝ) < δ ∧ A.agree F Z₀ ∧ ∀ Z, A.refines F Z₀ Z →
    ∀ g, A.remainder F Z g → N ≤ σ * ∑ s, g s

theorem VisitWitness.large_remainder (A : VisitWitness S U u D B C v T z P)
    (F : VisitWitness S U u D B C v T w R)
    (hz : S.partners D δ z w P R) (hp : S.fits u D K J H κ z)
    (hC : 0 ≤ C) (hσ : |σ| ≤ 1) (h : N ≤ σ*(A.left.total - F.right.total)) :
    A.largeRemainder F δ σ (N - (T + δ)) := by
  obtain ⟨Z₀,h₀,he,hg⟩ := A.component_gap F hz hp hC
  refine ⟨Z₀,h₀,he,?_⟩
  intro Z hs g hr
  have hm (x y : ℝ) : σ*(x-y) ≤ |x-y| := (le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hσ)
  linarith only [h,h₀,(hm _ _).trans (hg Z hs g hr)]

theorem VisitWitness.component_direction (A : VisitWitness S U u D B C v T z P)
    (F : VisitWitness S U u D B C v T w R)
    (hz : S.partners D δ z w P R) (hp : S.fits u D K J H κ z) (hq : S.fits u D K J H κ w)
    (hC : 0 ≤ C) (hσ : |σ| ≤ 1) (ha : N ≤ σ*(A.left.total - A.right.total))
    (hf : N ≤ σ*(F.left.total - F.right.total)) :
    A.largeRemainder F δ σ (N - (T + δ)) ∨ F.largeRemainder A δ σ (N - (T + δ)) := by
  by_cases h : N ≤ σ*(A.left.total - F.right.total)
  · exact Or.inl (A.large_remainder F hz hp hC hσ h)
  exact Or.inr (F.large_remainder A hz.symm hq hC hσ (by linarith only [h,ha,hf]))

end OracleCount.GridCone
