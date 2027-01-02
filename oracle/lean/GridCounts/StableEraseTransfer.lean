module
public import GridCounts.StableErasePack
public import GridCounts.StableEraseMeas
public import GridCounts.StableTransfer
import Mathlib.Tactic

/-! # A sum over shifts at one unused site

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
An upward move by any multiple of 3H takes a near contact out
of the same event. Charge just the shifts that make every optimum
use the site to the probability of selection on the unshifted grid.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem eraseFail_sum {u H B D : ℝ} {n : ℕ} (k : ℕ) (hu : 0 < u) (hH : 0 < H)
    (hB : 0 < B) (hD : 0 < D) (hn : n*(3*H) ≤ D) (hsmall : 10*D*B + 20*D^2 ≤ u)
    (z : ℝ) :
    let S := latticeSites 0 u
    (∑ a : Fin n, lineLaw.real {p |
      eraseFail S 0 (u*k) z H ((a.val+1:ℕ)*(3*H)) (linePath p)}) ≤
      exp 1 * lineLaw.real {p | splitUsed S 0 (u*k) z (linePath p)} + n*(32*u^2/B^4) := by
  intro S
  have hs := sampleSites_finite 0 0 (u*k) hu
  by_cases hz : z ∈ S ∩ Ioo 0 (u*k)
  · obtain ⟨i,j,hij,hshift⟩ := jump_shift hu hz
    let W := fun v : Fin k → ℝ => readGrid (1/u) (gridPath v)
    have hm : ∀ a ∈ S ∩ Icc 0 (u*k), Measurable (fun v => W v a) :=
      fun a _ => (by unfold W readGrid; fun_prop)
    have he := measurableSet_stripNearSite hs hm z H
    have hf := measurableSet_splitUsed hs hm z
    let μ := normalProduct 0 (fun _ : Fin k => u.toNNReal)
    let E := {v | stripNearSite S 0 (u*k) z H (W v)}
    let F := {v | splitUsed S 0 (u*k) z (W v)}
    have hc (d : ℝ) : lineLaw.real {p | eraseFail S 0 (u*k) z H d (linePath p)} =
        μ.real {v | v ∈ E ∧ v + stableShift i j d ∈ F} := by
      rw [stable_read hu _ (measurableSet_eraseFail hs hm z H d) (fun h => eraseFail_congr h)]
      congr 1
      ext v
      refine and_congr Iff.rfl (splitUsed_congr (c:=0) ?_)
      intro a ha
      rw [add_zero]
      exact hshift v d a ha
    simp_rw [hc]
    rw [stable_read hu _ hf (fun h => splitUsed_congr h)]
    refine stable_pack_sum hu hD hB hij he hf (d:=3*H)
      (by rwa [abs_of_pos (by positivity : 0 < 3*H)]) ?_ hsmall
    intro v hv a ha _
    have hd := le_mul_of_one_le_left (by positivity : 0 ≤ 3*H)
      (show (1:ℝ) ≤ a by exact_mod_cast ha)
    exact stripNearSite.disjoint hs ⟨0,by simp⟩ ⟨k,by simp⟩ hv (V:=W (v + stableShift i j (a*(3*H))))
      (hshift v (a*(3*H))) (by linarith only [hd,hH])
  · have h (d : ℝ) : {p | eraseFail S 0 (u*k) z H d (linePath p)} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hp => hz hp.1.1
    simp only [h,measureReal_empty,Finset.sum_const_zero]
    positivity

end OracleCount.GridCone
