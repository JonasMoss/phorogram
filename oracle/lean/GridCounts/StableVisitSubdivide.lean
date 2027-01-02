module
public import GridCounts.StableVisitSelectRefined
public import GridCounts.StableVisitRefineMass
public import GridCounts.StableVisitRefineEnd
import Mathlib.Tactic

/-! # A signed count gap persists after cutting at knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Retain only the old ends in each new piece. A removed time can
cost one vertex per path, and at most one in the signed difference.
Then repeat the selection on the new pieces.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {ι : Type} [Fintype ι] {X Y : VisitSections ι} {Z : Finset ℝ} {W W' : ℝ → ℝ}
    {S : Set ℝ} {L b B E G F ζ M σ A η N T : ℝ}
    {Z' : Finset ℝ} {K t ρ d : ℝ} {P : ℕ}


private theorem visit_refine_loss {x y x' y' z : ℝ}
    (hσ : |σ| ≤ 1) (hx : x' ≤ x ∧ x ≤ x'+z) (hy : y' ≤ y ∧ y ≤ y'+z) :
    σ*(x-y) ≤ σ*(x'-y')+z := by
  rw [← sub_le_iff_le_add',← mul_sub]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hσ).trans (abs_le.mpr
      ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩))

theorem visitLongEnds.subdivide {M₀ η₀ : ℝ}
    (h : visitLongEnds W X Y Z σ M₀ A η₀ N) (hz : Z ⊆ Z')
    (hx : Route S 0 L X.x X.j) (hy : Route S 0 L Y.x Y.j)
    (hd : Pairwise (fun i l => Disjoint (Finset.Icc (X.a i) (X.b i)) (Finset.Icc (X.a l) (X.b l))))
    (he : Pairwise (fun i l => Disjoint (Finset.Icc (Y.a i) (Y.b i)) (Finset.Icc (Y.a l) (Y.b l))))
    (hj : ∀ i, X.b i < X.j) (hm : ∀ i, Y.b i < Y.j)
    (hb : (Fintype.card ι:ℝ) + Z'.card ≤ b)
    (hF : 1 ≤ F) (hM : 0 ≤ M) (hσ : |σ| ≤ 1) (hη : 0 ≤ η)
    (h₁ : X.endBound Y Z' F G) (h₂ : Y.endBound X Z' F G)
    (hn : T + 8*G + 2*b*(16*F*(M+1)) + η/2*((X.j:ℝ)+Y.j) + Z'.card ≤ N) :
    visitLongEnds W X Y Z' σ M F η T := by
  obtain ⟨I,U,V,hi,hl⟩ := h
  let u i := if i ∈ I then U i else ∅
  let v i := if i ∈ I then V i else ∅
  have hu (i) : u i ⊆ X.piece Z i := by
    by_cases h : i ∈ I
    · simpa [u,h] using (hi i h).1
    simp [u,h]
  have hv (i) : v i ⊆ Y.piece Z i := by
    by_cases h : i ∈ I
    · simpa [v,h] using (hi i h).2.1
    simp [v,h]
  have hf (i) : (u i = ∅ ∧ v i = ∅) ∨ visitFreeEnd W X.x Y.x X.j Y.j (u i) (v i) := by
    by_cases h : i ∈ I
    · exact .inr (by simpa [u,v,h] using (hi i h).2.2.1)
    simp [u,v,h]
  let u' (j : ι × VisitRegion Z') := X.piece Z' j ∩ univ.biUnion u
  let v' (j : ι × VisitRegion Z') := Y.piece Z' j ∩ univ.biUnion v
  have hj' (i) := (hj i).le
  have hm' (i) := (hm i).le
  refine VisitSections.select_refined hx hy hd he hj hm hb hF hM hσ hη h₁ h₂
    (U:=u') (V:=v') (fun _ => inter_subset_left) (fun _ => inter_subset_left)
    (visit_refine_end hx hy hj' hm' hd he hz hu hv hf) ?_
  have hs : (∑ i ∈ I, σ*visitVertexGap (U i) (V i)) =
      ∑ i, σ*visitVertexGap (u i) (v i) := by
    rw [← sum_filter_of_ne (s:=univ) (p:=fun i => i ∈ I) (f:=fun i => σ*visitVertexGap (u i) (v i))
      (by intro i _ h; by_contra hn; simp [u,v,hn,visitVertexGap] at h)]
    rw [filter_mem_eq_inter,univ_inter]
    exact sum_congr rfl (fun i h => by simp [u,v,h])
  rw [hs,← mul_sum] at hl
  unfold visitVertexGap at hl ⊢
  rw [sum_sub_distrib] at hl ⊢
  exact le_of_add_le_add_right ((hn.trans hl).trans (visit_refine_loss hσ
    (X.refine_mass hx hj' hd hz u hu) (Y.refine_mass hy hm' he hz v hv)))

end OracleCount.GridCone
