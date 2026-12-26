module

public import PseudoRegular.PhaseNet
import Mathlib.Tactic

open Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

/-- The two-net union bound fits inside any fixed positive probability budget. -/
theorem phase_budget {B b : ℝ} (hb : 1 ≤ B) (hb' : 0 < b) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ 30*log L ∧ L^2 ≤ phaseNetSize B L ∧
      (phaseNetSize B L)^2 * exp (-(30*log L)) ≤ b := by
  let c := 100*B*(110*B)^4
  have hc : 1 ≤ c := by
    unfold c
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hb)
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) hb))
  filter_upwards [eventually_ge_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (c^2/b)] with L hl hlog hC
  have hL := zero_lt_one.trans_le hl
  rw [show phaseNetSize B L = c*L^5 by unfold phaseNetSize c; ring]
  refine ⟨by linarith,?_,?_⟩
  · exact (pow_le_pow_right₀ hl (by decide : 2 ≤ 5)).trans
      (le_mul_of_one_le_left (by positivity) hc)
  have he : exp (30*log L) = L^30 := by
    simpa [Real.exp_log hL] using Real.exp_natCast_mul 30 (log L)
  rw [exp_neg,he,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  calc
    _ = c^2*L^10 := by ring
    _ ≤ L*b*L^10 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hb').mp hC) (by positivity)
    _ = b*L^11 := by ring
    _ ≤ _ := by gcongr; norm_num

theorem phase_freq_bound {A : ℝ} (ha : 0 < A) :
    ∀ᶠ L : ℝ in atTop, ∀ δ : ℝ, 0 < δ → ∀ m j : ℕ, ∀ r : ScanRun m j,
      r.nearBand δ L A → r.freq δ ≤ 1+2*binRate := by
  have ht := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.sqrt).const_mul (2*A/binRate)
  rw [sqrt_zero,mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < min A (1/4) by positivity)),
    eventually_gt_atTop 0] with L hL hl
  intro δ hd m j r hr
  have hw : (r.ratio δ-1)^2 ≤ 1/4 :=
    (r.near_width hd hl hr.1 hr.2.2).trans ((le_of_lt hL).trans (min_le_right _ _))
  have hh : 1/2 ≤ r.ratio δ := by nlinarith
  have hf : 0 ≤ r.freq δ := by unfold ScanRun.freq; positivity
  nlinarith [r.freq_ratio hd]

end OracleCount.PseudoRegular
