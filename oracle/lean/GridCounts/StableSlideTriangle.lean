module
public import GridCounts.StableSplice
import Mathlib.Tactic

/-! # The triangle inequality for optimal segment costs

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Sum nonnegative reduced costs along an optimal suffix, including the
case of an empty suffix when the specified site is the right endpoint.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem segmentValue_triangle {S : Set ℝ} {l r b : ℝ} (hs : (S ∩ Icc l r).Finite)
    (hl : l ∈ S) (hr : r ∈ S) (hb : b ∈ S ∩ Icc l r) (F : ℝ → ℝ → ℝ) :
    segmentValue S l r F ≤ segmentValue S l b F + segmentValue S b r F := by
  have hsub : S ∩ Icc b r ⊆ S ∩ Icc l r :=
    inter_subset_inter_right _ (Icc_subset_Icc hb.2.1 le_rfl)
  obtain ⟨y,m,hy,_,he⟩ := mem_routeCosts.mp
    (segment_min (hs.subset hsub) hb.1 hr hb.2.2 F).1
  have hn : 0 ≤ ∑ n ∈ Finset.Ico 0 m, edgeExcess S l F (y n) (y (n+1)) := by
    refine Finset.sum_nonneg fun n hn => ?_
    have h := (Finset.mem_Ico.mp hn).2
    exact edgeExcess_nonneg hs hl (hsub (hy.site h.le)) (hsub (hy.site h)) (hy.inc n h) F
  rw [edgeExcess_segment S l F y (Nat.zero_le m),he,hy.right,hy.left] at hn
  linarith only [hn]

end OracleCount.GridCone
