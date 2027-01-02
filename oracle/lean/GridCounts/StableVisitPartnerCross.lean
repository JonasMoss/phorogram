module
public import GridCounts.StableVisitPartnerSites
public import GridCounts.StableVisitCrossSamples
public import GridCounts.StableVisitSectionSum
import Mathlib.Tactic

/-! # Comparing the counts on reoptimized partner samples

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the sections and the two cuts for each section after seeing
both samples. A common set of exceptional marks and the original
section budget work for every choice. The paths need no common knot.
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

def visitCutFee (W : ℝ → ℝ) (p : ℝ) (x y : ℕ → ℝ) (a c : ℕ) :=
  visitCrossFee (fee W id p) (x a) (x (a+1)) (y c) (y (c+1))

theorem VisitScheme.partners.cross
    (h : S.partners D b (lineSteps k 0 u p) (lineSteps k 0 u q) P R)
    (hp : S.fits u D K J H κ (lineSteps k 0 u p)) :
    ∃ Z : Finset (Fin k), (Z.card:ℝ) < b ∧
    ∀ {ι : Type} [Fintype ι] {x y : ℕ → ℝ} {j m : ℕ} {G : ℕ → ℝ} {L v B w : ℝ}
      {a d c r : ι → ℕ},
    visitSectionBudget (latticeSites 0 u) (linePath p) B x j v G →
    Route (latticeSites 0 u) 0 L x j → |w| ≤ v →
    BestPath (latticeSites 0 u) (fee (linePath q) id w) y m →
    Pairwise (fun i l => Disjoint (Ico (a i) (d i+1)) (Ico (a l) (d l+1))) →
    (∀ i, a i < d i ∧ d i < j ∧ c i < r i ∧ r i < m ∧ x (d i+1) - x (a i) ≤ B ∧
      x (a i) < y (c i+1) ∧ y (c i) < x (a i+1) ∧
      x (d i) < y (r i+1) ∧ y (r i) < x (d i+1) ∧
      ∃ e f : ℝ,
        let T := S.carried u D (lineSteps k 0 u p) (lineSteps k 0 u q) ((P ∪ R) \ Z) e f
        (∀ n, a i ≤ n → n ≤ d i+1 → T (x n)) ∧
        (∀ n, c i ≤ n → n ≤ r i+1 → T (y n))) →
    v*((∑ i, |((d i-a i:ℕ):ℝ)-((r i-c i:ℕ):ℝ)|) - G j) ≤
      ∑ i, (visitCutFee (linePath q) w x y (a i) (c i) +
        visitCutFee (linePath q) w x y (d i) (r i)) := by
  obtain ⟨Z,hZ,he⟩ := h.sites hp
  refine ⟨Z,hZ,?_⟩
  intro ι _ x y j m G L v B w a d c r hg hx hw hy hd ht
  have hm := hg.sum (A:=a) (B:=fun i => d i+1)
    (fun i => (ht i).1.le.trans (Nat.le_succ _)) (fun i => (ht i).2.1) hd
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hm _)
    ((abs_nonneg _).trans hw)) ?_
  rw [← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨ha,hd,hc,hr,hB,h₁,h₂,h₃,h₄,e,f,hl,hu⟩ := ht i
  exact hg.cross_samples hx ha hd hB hw hy hc hr
    (fun n hn hn' => he (hl n hn hn')) (fun n hn hn' => he (hu n hn hn'))
    h₁ h₂ h₃ h₄

end OracleCount.GridCone
