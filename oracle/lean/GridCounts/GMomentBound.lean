module
public import GridCounts.GMomentGrid
public import GridCounts.GaussBinMoment
import Mathlib.Tactic

/-! # A deterministic bound on exceptional samples

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3). A grid of
k cells has at most k bins. This estimate is only used where the
strong approximation or the density bound fails.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {l r T Λ x R : ℝ} {t : Fin (k+1) → Icc l r}

theorem WindowGrid.length_bound (h : WindowGrid T Λ x R t) (hk : 0 < k) :
    l < r ∧ T*(r-l) ≤ 2*R := by
  have hp : 0 < T*(r-l) := h.width.symm ▸ div_pos (Nat.cast_pos.mpr hk) h.mesh
  rw [h.width]
  exact ⟨sub_pos.mp (pos_of_mul_pos_right hp h.time.le),(div_le_iff₀ h.mesh).mpr h.size⟩

theorem WindowGrid.bin_bound (h : WindowGrid T Λ x R t) (hk : 0 < k) (hΛ : 1 ≤ Λ)
    (s p : ℝ) (z : Fin (k+1) → ℝ) : gaussBins Λ s p z ≤ k := by
  obtain ⟨ha,hb,hab,hs⟩ := grid_sites hk h.mesh
  let S := latticeSites 0 (1/Λ) ∩ Icc 0 ((k:ℝ)/Λ)
  have hsub : S ⊆ range (fun i => T*((t i).val-l)) := by
    rintro u ⟨hu,hb⟩
    rw [← h.width] at hb
    exact h.surj hu hb
  have hcard : S.ncard ≤ k+1 := by
    rw [← image_univ] at hsub
    exact (ncard_le_ncard hsub (toFinite _)).trans ((ncard_image_le (toFinite _)).trans (by simp))
  unfold gaussBins
  refine (div_le_self (Nat.cast_nonneg _) (one_le_rpow hΛ (by norm_num))).trans
    (Nat.cast_le.mpr ?_)
  unfold leastBins
  obtain ⟨y,n,hy,hy',hbest,he⟩ :=
    (optimalCounts_attained (fee (readGrid Λ z) (fun u => s*u) p) ha hb hab hs).1
  rw [← he]
  exact Nat.sub_le_iff_le_add.mpr ((ncard_le_ncard (hbest.knots_subset hy hy') hs).trans hcard)

end OracleCount.GridCone
