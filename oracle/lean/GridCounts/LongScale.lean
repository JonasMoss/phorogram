module
public import GridCounts.ConeSampleNatural
public import GridCounts.ConeSampleUnits
import Mathlib.Tactic

/-! # Scales in the long-bin estimate

For oracle/notes/ratio-one-general.md, §2. The testing length log(n)/T
eventually exceeds a grid spacing and tends to zero. A reference
interval of length 2 log²(n)/T has room for both end buffers.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem SampleRegime.long_width {T G : ℕ → ℝ} (h : SampleRegime T G) {ρ : ℝ}
    (hρ : 0 < ρ) : ∀ᶠ n in atTop, 0 < 1/G n ∧ 1/G n ≤ log (n:ℝ)/T n ∧
      log (n:ℝ)/T n ≤ ρ ∧ 16*(log (n:ℝ)/T n) ≤ 2*log (n:ℝ)^2/T n := by
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.root,h.size,hlog.eventually_ge_atTop 8,
    sample_thresholds h.cube h.root h.size h.fine h.many zero_lt_one zero_lt_one
      (one_div_pos.mpr hρ)] with n ht hg hl hcut
  change 8 ≤ log (n:ℝ) at hl
  obtain ⟨_,hmesh,hsize⟩ := hcut
  rw [mul_one,one_mul] at hmesh
  rw [one_div,inv_mul_le_iff₀ hρ,mul_one_div,div_le_iff₀ ht] at hsize
  refine ⟨by positivity,hmesh.trans (div_le_div_of_nonneg_right (by linarith) ht.le),?_,?_⟩
  · rw [div_le_iff₀ ht]
    nlinarith only [hsize,hl]
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith only [hl]) ht.le

end OracleCount.GridCone
