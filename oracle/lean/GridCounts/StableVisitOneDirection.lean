module
public import GridCounts.StableVisitWitness
import Mathlib.Tactic

/-! # Pairing preserves the signed surplus in at least one direction

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The sum of the differences is unchanged when the competing paths
are interchanged. It suffices to pay for one set of unmatched ends.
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

/-- In the indicated direction every trimming leaves a large signed
difference on the ends alone. -/
def VisitWitness.largeEnds (A : VisitWitness S U u D B C v T z P)
    (F : VisitWitness S U u D B C v T w R) (σ N : ℝ) : Prop :=
  let X := A.left
  let Y := F.right
  ∀ l h r t : ι → ℕ, (∀ i, visitTrim (visitMeetAt (linePath F.p) X.x Y.x)
    (X.a i) (X.b i) (Y.a i) (Y.b i) (l i) (h i) (r i) (t i)) →
    N ≤ σ * ∑ i, (visitGapBins (X.a i) (l i) (Y.a i) (r i) +
      visitGapBins (h i) (X.b i) (t i) (Y.b i))

omit [Fintype ι] in
theorem VisitWitness.trims (A : VisitWitness S U u D B C v T z P)
    (F : VisitWitness S U u D B C v T w R) :
    ∃ l h r t : ι → ℕ, ∀ i, visitTrim (visitMeetAt (linePath F.p) A.left.x F.right.x)
      (A.left.a i) (A.left.b i) (F.right.a i) (F.right.b i) (l i) (h i) (r i) (t i) := by
  choose l h r t ht using fun i => visit_trim (visitMeetAt (linePath F.p) A.left.x F.right.x)
    (A.markLeft.2 i).1 (F.markRight.2 i).1
  exact ⟨l,h,r,t,ht⟩

theorem VisitWitness.ends (A : VisitWitness S U u D B C v T z P)
    (F : VisitWitness S U u D B C v T w R)
    (hz : S.partners D δ z w P R) (hp : S.fits u D K J H κ z)
    (hC : 0 ≤ C) (hσ : |σ| ≤ 1) (h : N ≤ σ*(A.left.total - F.right.total)) :
    A.largeEnds F σ (N - (T + 2*C*δ)) := by
  intro l h' r t ht
  obtain ⟨L,hx⟩ := A.source
  obtain ⟨β,hw,hy⟩ := F.rival
  have hz' := hz
  rw [← A.steps,← F.steps] at hz'
  have hp' := hp
  rw [← A.steps] at hp'
  have hh := hz'.ends hp' hx A.bound hw hy A.markLeft.1 F.markRight.1
    (A.covered F hz hp) ht hC
      (fun i => ⟨(A.markLeft.2 i).2.2.2.1,(F.markRight.2 i).2.2.2.1⟩)
  have he : A.left.total - F.right.total = ∑ i, visitGapBins
      (A.left.a i) (A.left.b i) (F.right.a i) (F.right.b i) := by
    rw [VisitSections.total,VisitSections.total,← sum_sub_distrib]
    rfl
  rw [← he] at hh
  have hm (x y : ℝ) : σ*(x-y) ≤ |x-y| := (le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hσ)
  linarith only [h,(hm _ _).trans hh]

theorem VisitWitness.one_direction (A : VisitWitness S U u D B C v T z P)
    (F : VisitWitness S U u D B C v T w R)
    (hz : S.partners D δ z w P R) (hp : S.fits u D K J H κ z) (hq : S.fits u D K J H κ w)
    (hC : 0 ≤ C) (hσ : |σ| ≤ 1) (ha : N ≤ σ*(A.left.total - A.right.total))
    (hf : N ≤ σ*(F.left.total - F.right.total)) :
    A.largeEnds F σ (N - (T + 2*C*δ)) ∨ F.largeEnds A σ (N - (T + 2*C*δ)) := by
  by_cases h : N ≤ σ*(A.left.total - F.right.total)
  · exact Or.inl (A.ends F hz hp hC hσ h)
  exact Or.inr (F.ends A hz.symm hq hC hσ (by linarith only [h,ha,hf]))

end OracleCount.GridCone
