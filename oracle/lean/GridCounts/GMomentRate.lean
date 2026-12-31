module
public import GridCounts.ConeSampleExample
import Mathlib.Tactic

/-! # Accumulated error on the Gaussian box

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3).
The number of cells times the logarithmic box error is bounded
by a constant times G (log n)² / T², which tends to zero.
-/

open Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem moment_box_rate {G : ℕ → ℝ} {a : ℝ} (hg : SampleRegime cubeTime G)
    (ha : a < 7/11) (hG : ∀ᶠ n : ℕ in atTop, G n ≤ (n:ℝ)^a)
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ 4 * Real.log (n:ℝ) ∧ C/cubeTime n ≤ 1/2 ∧
      ∀ k : ℕ, (k:ℝ) ≤ 2*R*(G n/cubeTime n) →
        (k:ℝ) * (10*(C/cubeTime n)*(4*Real.log (n:ℝ))^2) ≤ 1 := by
  let d := (2/3 - a)/2
  have hd : 0 < d := by unfold d; linarith
  have hc := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht : Tendsto cubeTime atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp hc
  have hl := (isLittleO_log_rpow_atTop hd).tendsto_div_nhds_zero.comp hc
  have hm := (hl.pow 2).const_mul (320*R*C)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hm
  filter_upwards [hg.root,hG,hc.eventually_gt_atTop 0,(tendsto_log_atTop.comp hc).eventually_ge_atTop 1,
    (ht.const_div_atTop C).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hm.eventually (gt_mem_nhds zero_lt_one)] with n hT hg' hn hlog hsmall hbound
  change 1 ≤ log (n:ℝ) at hlog
  refine ⟨by linarith,le_of_lt hsmall,?_⟩
  intro k hk
  have he : cubeTime n ^ 2 = (n:ℝ)^a * ((n:ℝ)^d)^2 := by
    rw [cubeTime,← Real.rpow_mul_natCast hn.le,← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn]
    congr 1
    unfold d
    push_cast
    ring
  calc
    _ ≤ 2*R*((n:ℝ)^a/cubeTime n) * (10*(C/cubeTime n)*(4*Real.log (n:ℝ))^2) := by
      apply mul_le_mul_of_nonneg_right (hk.trans ?_) (by positivity)
      gcongr
    _ = 320*R*C*(log (n:ℝ)/(n:ℝ)^d)^2 := by
      have hn' : 0 < (n:ℝ)^a := by positivity
      have hd' : 0 < (n:ℝ)^d := by positivity
      field_simp
      rw [he]
      ring
    _ ≤ 1 := le_of_lt hbound

end OracleCount.GridCone
