module
public import GridCounts.StableVisitRegionLinked
import Mathlib.Tactic

/-! # Charge one unit per missed time in the signed comparison

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Both vertex losses are between zero and the number of misses. The
absolute difference of these losses obeys that very same bound,
independently of the count cap.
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

def VisitWitness.remainder (A : VisitWitness S U u D B C v T z P)
    (F : VisitWitness S U u D B C v T w R)
    (Z : Finset ℝ) (g : ι × VisitRegion Z → ℝ) : Prop :=
  ∀ s, visitResidual (visitMeetAt (linePath F.p) A.left.x F.right.x)
    (A.left.piece Z s) (F.right.piece Z s) (g s)

def VisitWitness.refines (A : VisitWitness S U u D B C v T z P)
    (F : VisitWitness S U u D B C v T w R) (Z₀ Z : Finset ℝ) : Prop :=
  Z₀ ⊆ Z ∧ (∀ n ≤ A.left.j, A.left.x n ∈ Z → A.left.x n ∈ Z₀) ∧
    (∀ n ≤ F.right.j, F.right.x n ∈ Z → F.right.x n ∈ Z₀)

omit [Fintype ι] in
theorem VisitWitness.remainder_exists (A : VisitWitness S U u D B C v T z P)
    (F : VisitWitness S U u D B C v T w R) (Z : Finset ℝ) :
    ∃ g, A.remainder F Z g := by
  obtain ⟨L,hx⟩ := A.source
  obtain ⟨_,_,hy⟩ := F.rival
  have h (s : ι × VisitRegion Z) :
      ∃ z, visitResidual (visitMeetAt (linePath F.p) A.left.x F.right.x)
        (A.left.piece Z s) (F.right.piece Z s) z :=
    visit_residual_exists hx (hy.route rfl rfl) (A.markLeft.2 s.1).2.1 (F.markRight.2 s.1).2.1 _
  choose g hg using h
  exact ⟨g,hg⟩

theorem VisitWitness.component_gap (A : VisitWitness S U u D B C v T z P)
    (F : VisitWitness S U u D B C v T w R)
    (hz : S.partners D δ z w P R) (hp : S.fits u D K J H κ z) (hC : 0 ≤ C) :
    ∃ Z₀ : Finset ℝ, (Z₀.card:ℝ) < δ ∧ A.agree F Z₀ ∧ ∀ Z, A.refines F Z₀ Z →
      ∀ g, A.remainder F Z g →
      |(A.left.total - F.right.total) - ∑ s, g s| ≤ T + Z₀.card := by
  obtain ⟨L,hx⟩ := A.source
  obtain ⟨_,_,hy⟩ := F.rival
  obtain ⟨Z₀,h₀,he,hl⟩ := A.piece_linked F hz hp
  refine ⟨Z₀,h₀,he,?_⟩
  rintro Z ⟨hs,h₁,h₂⟩ g hg
  have h := visitMeetBound.residual (Y:=F.right.piece Z) (z:=g)
    (R:=visitMeetAt (linePath F.p) A.left.x F.right.x) A.bound hC hx (VisitSections.piece_disjoint A.markLeft.1 Z) (hl Z hs) hg
  have hm := VisitSections.piece_loss hx (fun i => (A.markLeft.2 i).1)
    (fun i => (A.markLeft.2 i).2.1) A.markLeft.1 Z h₁
  have hn := VisitSections.piece_loss (hy.route rfl rfl) (fun i => (F.markRight.2 i).1)
    (fun i => (F.markRight.2 i).2.1) F.markRight.1 Z h₂
  rw [abs_le] at h ⊢
  simp only [visitVertexGap,sum_sub_distrib] at h
  dsimp only at hm hn
  constructor <;> linarith only [h.1,h.2,hm.1,hm.2,hn.1,hn.2]

end OracleCount.GridCone
