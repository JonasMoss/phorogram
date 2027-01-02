module
public import GridCounts.ConeSampleNatural
import Mathlib.Tactic

/-! # The probability budget on intervals of length at least log(n)/T

For oracle/notes/ratio-one-general.md, §2, Long bins. Take the
Poisson tail parameter 4 log(n). The union over pairs of sites and
conditioning on the sample size still leave a vanishing probability.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem long_grid_probability {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^2 * (C*√n*(2*exp (-(4*log (n:ℝ))))) ≤ η := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (8*C/η)] with n hn1 hc
  have hn0 := zero_lt_one.trans hn1
  have hs : √(n:ℝ) ≤ n := Real.sqrt_le_iff.mpr ⟨hn0.le,by nlinarith⟩
  have hh : (n:ℝ)+1 ≤ 2*n := by linarith
  have hexp : exp (4 * log (n:ℝ)) = (n:ℝ)^4 := by
    rw [show (4:ℝ) = ↑(4:ℕ) by norm_num, Real.exp_natCast_mul, exp_log hn0]
  rw [exp_neg,hexp]
  calc
    _ ≤ (2*(n:ℝ))^2 * (C*n*(2*((n:ℝ)^4)⁻¹)) := by gcongr
    _ = 8*C/n := by field_simp; ring
    _ ≤ η := (div_le_iff₀ hn0).mpr (by linarith [(div_le_iff₀ hη).mp hc])

theorem long_noise_parameters {T G : ℕ → ℝ} (h : SampleRegime T G)
    {M C ε η : ℝ} (hM : 1 ≤ M) (hC : 0 ≤ C) (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, 0 < log (n:ℝ) ∧ G n ≤ (n:ℝ) ∧
      ((n:ℝ)+1)^2 * (C*√n*(2*exp (-(4*log (n:ℝ))))) ≤ η ∧
      ∀ w : ℝ, log (n:ℝ)/T n ≤ w →
        4*log (n:ℝ) ≤ M*((n:ℝ)*w) ∧
        4*M*(4*log (n:ℝ)) ≤ (ε*(log (n:ℝ)/T n))^2*((n:ℝ)*w) := by
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.root,h.size,h.cube,h.many.eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 8,
    long_grid_probability hC hη,
    hlog.eventually_ge_atTop (4*√M/ε)] with n ht hg hn hmany hn8 hc hl
  have hn1 : 1 < (n:ℝ) := by linarith
  have hn0 := zero_lt_one.trans hn1
  have hl0 := log_pos hn1
  have hm := zero_lt_one.trans_le hM
  have ht2 : 2 ≤ T n := le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) ht.le
    (by rw [hn]; norm_num; exact_mod_cast hn8)
  refine ⟨hl0,(one_le_div hg).mp hmany,hc,?_⟩
  intro w hw
  have hb : T n ^ 2 * log (n:ℝ) ≤ (n:ℝ)*w := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hw hn0.le)
    rw [← hn]
    field_simp
  constructor
  · refine le_trans ?_ (le_mul_of_one_le_left ((by positivity : 0 ≤ T n^2*log (n:ℝ)).trans hb) hM)
    exact le_trans (mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ T n ^ 2 by nlinarith) hl0.le) hb
  · change 4*√M/ε ≤ log (n:ℝ) at hl
    have hs := pow_le_pow_left₀ (by positivity) ((div_le_iff₀ he).mp hl) 2
    rw [mul_pow,Real.sq_sqrt hm.le] at hs
    calc
      _ = (4^2*M)*log (n:ℝ) := by ring
      _ ≤ (log (n:ℝ)*ε)^2*log (n:ℝ) := mul_le_mul_of_nonneg_right hs hl0.le
      _ = (ε*(log (n:ℝ)/T n))^2*(T n^2*log (n:ℝ)) := by field_simp
      _ ≤ _ := by gcongr

end OracleCount.GridCone
