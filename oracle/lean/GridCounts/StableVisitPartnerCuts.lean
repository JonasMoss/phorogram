module
public import GridCounts.StableVisitCutCount
public import GridCounts.StableVisitPartnerCross
import Mathlib.Tactic

/-! # One count bound between crossings of partner paths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Both optima and the disjoint sections can be chosen after seeing
the partner. The bound is independent of the number of sections.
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

theorem VisitScheme.partners.cuts
    (h : S.partners D b (lineSteps k 0 u p) (lineSteps k 0 u q) P R)
    (hp : S.fits u D K J H κ (lineSteps k 0 u p)) :
    ∃ Z : Finset (Fin k), (Z.card:ℝ) < b ∧
    ∀ {ι : Type} [Fintype ι] {x y : ℕ → ℝ} {j m : ℕ} {G : ℕ → ℝ} {L v B w : ℝ}
      {a d c r : ι → ℕ},
    visitSectionBudget (latticeSites 0 u) (linePath p) B x j v G →
    Route (latticeSites 0 u) 0 L x j → 0 < v → |w| ≤ v →
    BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j →
    BestPath (latticeSites 0 u) (fee (linePath q) id w) y m →
    Pairwise (fun i l => Disjoint (Ico (a i) (d i+1)) (Ico (a l) (d l+1))) →
    (∀ i, a i < d i ∧ d i < j ∧ c i < r i ∧ r i < m ∧ x (d i+1) - x (a i) ≤ B ∧
      visitCut (linePath q) w v (x (a i)) (x (a i+1)) (y (c i)) (y (c i+1)) ∧
      visitCut (linePath q) w v (x (d i)) (x (d i+1)) (y (r i)) (y (r i+1)) ∧
      ∃ e f : ℝ,
        let T := S.carried u D (lineSteps k 0 u p) (lineSteps k 0 u q) ((P ∪ R) \ Z) e f
        (∀ n, a i ≤ n → n ≤ d i+1 → T (x n)) ∧
        (∀ n, c i ≤ n → n ≤ r i+1 → T (y n))) →
    (∑ i, |((d i-a i:ℕ):ℝ)-((r i-c i:ℕ):ℝ)|) ≤ 2*G j := by
  obtain ⟨Z,hZ,he⟩ := h.sites hp
  refine ⟨Z,hZ,?_⟩
  intro ι _ x y j m G L v B w a d c r hg hx hv hw ho hy hd ht
  have hm := hg.sum (A:=a) (B:=fun i => d i+1)
    (fun i => (ht i).1.le.trans (Nat.le_succ _)) (fun i => (ht i).2.1) hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨ha,hd,hc,hr,hB,h₁,h₂,e,f,hl,hu⟩ := ht i
  exact hg.cuts hx ha hd hB hv hw ho hy hc hr
    (fun n hn hn' => he (hl n hn hn')) (fun n hn hn' => he (hu n hn hn')) h₁ h₂

end OracleCount.GridCone
