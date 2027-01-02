module

public import PseudoRegular.WindowNear
import Mathlib.Tactic

open Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

/-- The energy coefficient v/3 and entropy exponent 3/4 combine into
the sharp window threshold. The linear tail term is uniformly lower order. -/
theorem phase_threshold {a : ℝ} (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ L : ℝ in atTop, ∀ l : ℝ, L ≤ l → l ≤ 2*L →
      2*√(((binRate/3+ε)*l)*((3/4+2*ε)*log L)) + 2*5*((3/4+2*ε)*log L) ≤
      √(binRate*l*log (1+l)) + a*√(L*log L) := by
  have hv := binRate_pos
  have hlim : Tendsto (fun ε : ℝ => 2*√((binRate/3+ε)*(3/4+2*ε))) (𝓝[>] 0)
      (𝓝 (√binRate)) := by
    have hc : Continuous (fun ε : ℝ => 2*√((binRate/3+ε)*(3/4+2*ε))) := by fun_prop
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [show 2*√((binRate/3+(0:ℝ))*(3/4+2*0)) = √binRate by
      rw [show (binRate/3+(0:ℝ))*(3/4+2*0) = binRate/4 by ring,sqrt_div hv.le]
      norm_num
      ring] at ht
    exact ht
  obtain ⟨ε,he,hc⟩ := (eventually_mem_nhdsWithin.and
    (hlim.eventually_lt_const (show √binRate < √binRate+a/4 by linarith))).exists
  change 0 < ε at he
  refine ⟨ε,he,?_⟩
  have ht := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.sqrt).const_mul (2*5*(3/4+2*ε))
  rw [sqrt_zero,mul_zero] at ht
  filter_upwards [ht.eventually_lt_const (show 0 < a/2 by positivity),
    eventually_gt_atTop (1:ℝ)] with L hl hL
  intro l h1 h2
  have hL0 : 0 < L := by linarith
  have hl0 := hL0.trans_le h1
  have hlog := log_pos hL
  have hsmall : 2*5*((3/4+2*ε)*log L) ≤ a/2*√(L*log L) := by
    have heq : √(log L/L) * √(L*log L) = log L := by
      rw [← sqrt_mul (by positivity),show log L/L*(L*log L) = (log L)^2 by field_simp,
        sqrt_sq hlog.le]
    have hx := mul_le_mul_of_nonneg_right hl.le (sqrt_nonneg (L*log L))
    change 2*5*(3/4+2*ε)*√(log L/L)*√(L*log L) ≤ _ at hx
    rw [mul_assoc,heq] at hx
    linarith
  have hu : √(l*log L) ≤ 2*√(L*log L) := by
    apply sqrt_le_iff.mpr
    rw [mul_pow,sq_sqrt (by positivity)]
    exact ⟨by positivity, by nlinarith⟩
  have hb : √binRate * √(l*log L) ≤ √(binRate*l*log (1+l)) := by
    rw [← sqrt_mul hv.le,← mul_assoc]
    gcongr
    linarith
  rw [show (binRate/3+ε)*l*((3/4+2*ε)*log L) =
    ((binRate/3+ε)*(3/4+2*ε))*(l*log L) by ring,sqrt_mul (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hc.le (sqrt_nonneg (l*log L)),
    mul_le_mul_of_nonneg_left hu ha.le]

end OracleCount.PseudoRegular
