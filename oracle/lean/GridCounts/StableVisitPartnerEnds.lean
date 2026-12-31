module
public import GridCounts.StableVisitLinked
public import GridCounts.StableVisitTrimGap
public import GridCounts.StableVisitLostSites
public import GridCounts.StableVisitLostSum
import Mathlib.Tactic

/-! # Counting only the ends without meetings

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Count all paired sections, including those with a missed mark.
One missed time costs at most one section on each path. The two
end differences keep their original signs.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k : ℕ} {S : VisitScheme k} {u D K J H κ δ : ℝ} {P R : Finset (Fin k)}
    {p q : Path × Path}
variable {x y : ℕ → ℝ} {j m : ℕ} {v B w C T : ℝ}
variable {ι : Type} [Fintype ι] {a b c d l h r t : ι → ℕ} {L : ℝ}

theorem VisitScheme.partners.ends
    (hz : S.partners D δ (lineSteps k 0 u p) (lineSteps k 0 u q) P R)
    (hp : S.fits u D K J H κ (lineSteps k 0 u p))
    (hx : Route (latticeSites 0 u) 0 L x j)
    (hg : visitMeetBound u B v C T (linePath p) x j)
    (hw : |w| ≤ v) (hy : BestPath (latticeSites 0 u) (fee (linePath q) id w) y m)
    (hd : Pairwise (fun i k => Disjoint (Finset.Icc (a i) (b i)) (Finset.Icc (a k) (b k))))
    (hd' : Pairwise (fun i k => Disjoint (Finset.Icc (c i) (d i)) (Finset.Icc (c k) (d k))))
    (he : ∀ i, S.covered u D B p q (P ∪ R) x y j m (a i) (b i) (c i) (d i))
    (ht : ∀ i, visitTrim (visitMeetAt (linePath q) x y) (a i) (b i) (c i) (d i)
      (l i) (h i) (r i) (t i))
    (hC : 0 ≤ C) (hc : ∀ i, ((b i-a i:ℕ):ℝ) ≤ C ∧ ((d i-c i:ℕ):ℝ) ≤ C) :
    |(∑ i, visitGapBins (a i) (b i) (c i) (d i)) -
      ∑ i, (visitGapBins (a i) (l i) (c i) (r i) + visitGapBins (h i) (b i) (t i) (d i))| ≤
      T + 2*C*δ := by
  obtain ⟨Z,hZ,hl⟩ := hz.linked hp hw hy
  let A := univ.filter fun i => ∃ n, a i ≤ n ∧ n ≤ b i ∧ x n ∈ Z
  let Y := univ.filter fun i => ∃ n, c i ≤ n ∧ n ≤ d i ∧ y n ∈ Z
  have hA : (A.card:ℝ) ≤ δ := (Nat.cast_le.mpr
    (visit_lost_sites hx (fun i => (he i).2.1) hd Z)).trans hZ.le
  have hY : (Y.card:ℝ) ≤ δ := (Nat.cast_le.mpr
    (visit_lost_sites (hy.route rfl rfl) (fun i => (he i).2.2.2.1) hd' Z)).trans hZ.le
  refine visit_trim_sum (C:=C) (fun i => (ht i).cap (hc i).1 (hc i).2) ?_
  refine le_trans (visit_lost_sum (H:=T) hC A Y ?_) ?_
  · let I := {i // i ∉ A ∪ Y}
    refine hg.trim (ι:=I) (R:=fun _ => visitMeetAt (linePath q) x y)
      (a:=fun i => a i) (b:=fun i => b i) (c:=fun i => c i) (d:=fun i => d i)
      (l:=fun i => l i) (h:=fun i => h i) (r:=fun i => r i) (t:=fun i => t i)
      hC hx ?_ ?_ (fun i => ht i)
    · intro i k hik
      exact (hd (fun he => hik (Subtype.ext he))).mono Ico_subset_Icc_self Ico_subset_Icc_self
    intro i
    refine hl (he i) ?_ ?_
    · exact fun n h₁ h₂ hn => i.property (mem_union_left _ (mem_filter.mpr
        ⟨mem_univ _,n,h₁,h₂,hn⟩))
    exact fun n h₁ h₂ hn => i.property (mem_union_right _ (mem_filter.mpr
      ⟨mem_univ _,n,h₁,h₂,hn⟩))
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hA hY) hC]

end OracleCount.GridCone
