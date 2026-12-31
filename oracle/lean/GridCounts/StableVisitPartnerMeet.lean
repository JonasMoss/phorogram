module
public import GridCounts.StableVisitPartnerCuts
public import GridCounts.StableVisitMeetWindow
import Mathlib.Tactic

/-! # Partner comparisons without any overlap cutoff

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Bound the total capped gap using just the source bound and the
marked exchange. There is no separation assumption on the crossings.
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

theorem VisitScheme.partners.meet
    (h : S.partners D b (lineSteps k 0 u p) (lineSteps k 0 u q) P R)
    (hp : S.fits u D K J H κ (lineSteps k 0 u p)) :
    ∃ Z : Finset (Fin k), (Z.card:ℝ) < b ∧
    ∀ {ι : Type} [Fintype ι] {x y : ℕ → ℝ} {j m : ℕ} {v B w C T : ℝ}
      {a d c r : ι → ℕ},
    visitMeetBound u B v C T (linePath p) x j → |w| ≤ v →
    BestPath (latticeSites 0 u) (fee (linePath q) id w) y m →
    Pairwise (fun i l => Disjoint (Ico (a i) (d i+1)) (Ico (a l) (d l+1))) →
    (∀ i, a i < d i ∧ d i < j ∧ c i < r i ∧ r i < m ∧ x (d i+1) - x (a i) ≤ B ∧
      y (r i+1) - y (c i) ≤ B ∧
      visitMeet (linePath q) (x (a i)) (x (a i+1)) (y (c i)) (y (c i+1)) ∧
      visitMeet (linePath q) (x (d i)) (x (d i+1)) (y (r i)) (y (r i+1)) ∧
      ∃ e f : ℝ,
        let T := S.carried u D (lineSteps k 0 u p) (lineSteps k 0 u q) ((P ∪ R) \ Z) e f
        (∀ n, a i ≤ n → n ≤ d i+1 → T (x n)) ∧
        (∀ n, c i ≤ n → n ≤ r i+1 → T (y n))) →
    (∑ i, min C |((d i-a i:ℕ):ℝ)-((r i-c i:ℕ):ℝ)|) ≤ T := by
  obtain ⟨Z,hZ,he⟩ := h.sites hp
  refine ⟨Z,hZ,?_⟩
  intro ι _ x y j m v B w C T a d c r hg hw hy hd ht
  refine hg (c:=c) (d:=r) hd fun i => ?_
  obtain ⟨ha,hd,hc,hr,hB,hY,h₁,h₂,e,f,hl,hu⟩ := ht i
  exact ⟨hd,ha,hc,hB,linePath q,w,y,m,_,f,hr,hY,hw,hy,
    fun n hn hn' => he (hl n hn hn'),fun n hn hn' => he (hu n hn hn'),h₁,h₂⟩

end OracleCount.GridCone
