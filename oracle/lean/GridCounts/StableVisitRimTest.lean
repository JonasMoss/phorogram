module
public import GridCounts.StableVisitRimScore
public import GridCounts.StableVisitListScore
import Mathlib.Tactic

/-! # Comparing signed counts with unmatched ends

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Groups can be discarded after looking at the data. Charge their
maximum score, the losses at the ends of the remaining groups, and
the section budget once for the entire reference path.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {ι : Type*} [Fintype ι] {k C : ℕ} {T : VisitScheme k} {U : ι → Set (Fin k)}
    {u p σ D b : ℝ} {Q : ι → (Fin k → ℝ) → VisitEnds k} {z : Fin k → ℝ}

def visitRimTest (u p σ D b : ℝ) (C : ℕ) (T : VisitScheme k) (U : ι → Set (Fin k))
    (Q : ι → (Fin k → ℝ) → VisitEnds k) (z : Fin k → ℝ) : Prop :=
  ∃ (I : Finset ι) (G x : ℕ → ℝ) (j : ℕ) (w : ℝ) (A B Y : I → ℕ) (H : I → ℝ)
    (W : ℝ → ℝ) (L : ℝ),
    Route (latticeSites 0 u) 0 L x j ∧
    visitSectionBudget (latticeSites 0 u) W D x j w G ∧ 0 < w ∧ |p| ≤ w ∧
    Pairwise (fun i h => Disjoint (Ico (A i) (B i)) (Ico (A h) (B h))) ∧
    (∀ i : I, A i < B i ∧ B i ≤ j ∧ B i - A i ≤ C ∧ Y i ≤ C ∧ 0 ≤ H i ∧
      VisitRimControl u p σ D (H i) (Q i (T.exterior z))
        (fun n => (T.record D (U i) z n).1) W x (A i) (B i) ∧
      Y i ∈ visitRecordBins u p (Q i (T.exterior z)) (fun n => (T.record D (U i) z n).2)) ∧
    b + 2*C*(Iᶜ.card:ℝ) + G j + (∑ i : I, H i) ≤
      ∑ i : I, σ*((↑(B i - A i):ℝ) - Y i)

def visitRimGap (T : VisitScheme k) (D u p σ : ℝ) (C : ℕ) (U : Set (Fin k))
    (Q : (Fin k → ℝ) → VisitEnds k) (z : Fin k → ℝ) :=
  T.scoreGap D U (fun w => visitRimScore u p σ C (Q w)) z

theorem visit_rim_gap_bound (T : VisitScheme k) (D u p : ℝ) (hσ : |σ| ≤ 1) (C : ℕ)
    (U : Set (Fin k)) (Q : (Fin k → ℝ) → VisitEnds k) (z : Fin k → ℝ) :
    |visitRimGap T D u p σ C U Q z| ≤ 2*C := by
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (visit_rim_cap u p hσ C _ _) (visit_rim_cap u p hσ C _ _))

theorem visitRimTest.gap (h : visitRimTest u p σ D b C T U Q z) (hσ : |σ| ≤ 1) :
    b ≤ ∑ i, visitRimGap T D u p σ C (U i) (Q i) z := by
  obtain ⟨I,G,x,j,w,A,B,Y,H,W,L,hx,hg,hw,hp,hd,hh,hb⟩ := h
  let F := fun i => visitRimGap T D u p σ C (U i) (Q i) z
  have hg' := hg.sum (A:=A) (B:=B) (fun i => (hh i).1.le) (fun i => (hh i).2.1) hd
  have hs : (∑ i : I, σ*((↑(B i - A i):ℝ) - Y i)) ≤
      ∑ i : I, (F i + H i + (G (B i) - G (A i))) := by
    refine sum_le_sum fun i _ => ?_
    obtain ⟨ha,hb,hc,hy,hH,hctrl,hm⟩ := hh i
    have hl := hctrl.score hg hw hx ha hb hp hσ hc hH
    have hr := visit_rim_le hm hy σ
    dsimp only [F,visitRimGap,VisitScheme.scoreGap]
    linarith only [hl,hr]
  have hf : -2*C*(Iᶜ.card:ℝ) ≤ ∑ i ∈ Iᶜ, F i := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i _ => ?_
    rw [neg_mul]
    exact (abs_le.mp (visit_rim_gap_bound T D u p hσ C (U i) (Q i) z)).1
  rw [sum_add_distrib,sum_add_distrib] at hs
  have hi : ∑ i : I, F i = ∑ i ∈ I, F i := by
    simpa only [attach_eq_univ] using sum_attach I F
  change b ≤ ∑ i, F i
  rw [← sum_add_sum_compl I]
  linarith only [hs,hb,hg',hf,hi]

end OracleCount.GridCone
