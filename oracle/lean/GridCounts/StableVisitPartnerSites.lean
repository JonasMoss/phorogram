module
public import GridCounts.StableVisitPartnerRate
import Mathlib.Tactic

/-! # Reading affine changes on all the exchanged knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The correspondence works on the union of the marked sites. At a
site only one of the two strip tests is needed. On any subset where
the centers differ by an affine function, so do the sampled heights.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {k : ℕ} {S : VisitScheme k} {u D K J H κ b : ℝ} {P R : Finset (Fin k)}
    {p q : Path × Path}

def VisitScheme.carried (S : VisitScheme k) (u D : ℝ) (v w : Fin k → ℝ)
    (M : Finset (Fin k)) (e f z : ℝ) : Prop :=
  ∃ n ∈ M, n ∈ S.sites ∧ z = u*(n.val+1:ℕ) ∧
    S.left (visitHeights v) n - S.right (visitHeights w) n = e + f*z ∧
    (|visitHeights v n - S.left (visitHeights v) n| ≤ 2*D^2 ∨
      |visitHeights w n - S.right (visitHeights w) n| ≤ 2*D^2)

theorem VisitScheme.partners.sites
    (h : S.partners D b (lineSteps k 0 u p) (lineSteps k 0 u q) P R)
    (hp : S.fits u D K J H κ (lineSteps k 0 u p)) :
    ∃ Z : Finset (Fin k), (Z.card:ℝ) < b ∧ ∀ ⦃e f z : ℝ⦄,
      S.carried u D (lineSteps k 0 u p) (lineSteps k 0 u q) ((P ∪ R) \ Z) e f z →
      linePath q z = linePath p z - ((e + linePath p 0 - linePath q 0) + f*z) := by
  obtain ⟨Z,hZ,he⟩ := (h.data hp).2
  refine ⟨Z,hZ,?_⟩
  rintro e f _ ⟨n,hn,hs,rfl,hc,ht⟩
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hn
  have hh := congrArg Prod.snd (he n hm hn Set.univ)
  simp only [record,hs,Set.mem_inter_iff,Set.mem_univ,and_self,ite_true,Prod.snd_swap] at hh
  have hl : visitHeights (lineSteps k 0 u p) n -
      S.left (visitHeights (lineSteps k 0 u p)) n =
      visitHeights (lineSteps k 0 u q) n - S.right (visitHeights (lineSteps k 0 u q)) n := by
    rcases ht with ht|ht
    · exact (visitPayload_recover hh.symm ht).1
    exact (visitPayload_recover hh ht).1.symm
  rw [visitHeights_steps,visitHeights_steps] at hl
  linarith only [hc,hl]

end OracleCount.GridCone
