module
public import GridCounts.StableVisitResidual
import Mathlib.Tactic

/-! # Summing the gaps over all components

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
On a component with vertices on only one path the whole signed
contribution stays in the remainder. Use the meeting bound only on
components with knots of both paths.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {ι : Type} [Fintype ι] {R : ℕ → ℕ → Prop}
    {x : ℕ → ℝ} {u D B C H : ℝ} {W : ℝ → ℝ} {j : ℕ} {S : Set ℝ} {L U : ℝ}

theorem visitMeetBound.residual (hg : visitMeetBound u D B C H W x j) (hC : 0 ≤ C)
    (hx : Route S L U x j) {X Y : ι → Finset ℕ} {z : ι → ℝ}
    (hd : Pairwise (fun i k => Disjoint (X i) (X k)))
    (he : ∀ i, ∀ a b c d, a ≤ b → c ≤ d → X i = Finset.Icc a b → Y i = Finset.Icc c d →
      visitLinked u D B W x j R a b c d ∧ ((b-a:ℕ):ℝ) ≤ C ∧ ((d-c:ℕ):ℝ) ≤ C)
    (ht : ∀ i, visitResidual R (X i) (Y i) (z i)) :
    |(∑ i, visitVertexGap (X i) (Y i)) - ∑ i, z i| ≤ H := by
  let P (i : ι) := (X i).Nonempty ∧ (Y i).Nonempty
  choose a b c d l h r t hm using fun i : Subtype P => (ht i).both i.property
  have hs (i : Subtype P) : a i ≤ b i ∧ c i ≤ d i := by
    obtain ⟨ha,hl,hb,hc,hr,hd,_⟩ := (hm i).2.2.1
    exact ⟨ha.trans (hl.trans hb),hc.trans (hr.trans hd)⟩
  have hh (i : Subtype P) := he i (a i) (b i) (c i) (d i) (hs i).1 (hs i).2
    (hm i).1 (hm i).2.1
  have h₁ (i : Subtype P) : Ico (a i) (b i) ⊆ X i := by
    rw [(hm i).1]
    exact Ico_subset_Icc_self
  have h₂ (i : Subtype P) := visitVertexGap_eq (hs i).1 (hs i).2 (hm i).1 (hm i).2.1
  have h₃ (i : Subtype P) := (hm i).2.2.2
  have h₄ (i : {i // ¬ P i}) := (ht i).single i.property
  rw [← Fintype.sum_subtype_add_sum_subtype P,← Fintype.sum_subtype_add_sum_subtype P z]
  simp_rw [h₄,add_sub_add_right_eq_sub,h₂,h₃]
  refine visit_trim_sum (C:=C) (fun i => (hm i).2.2.1.cap (hh i).2.1 (hh i).2.2) ?_
  exact hg.trim (R:=fun _ => R) hC hx
    (fun i k hik => (hd (fun h => hik (Subtype.ext h))).mono (h₁ i) (h₁ k))
    (fun i => (hh i).1) (fun i => (hm i).2.2.1)

end OracleCount.GridCone
