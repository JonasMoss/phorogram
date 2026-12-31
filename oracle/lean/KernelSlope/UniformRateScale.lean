module
public import KernelSlope.UniformScale
import Mathlib.Tactic

/-! # Shrinking the slope tolerance with the sample size

For oracle/notes/ratio-one-general.md, §1. Choose the tilt u so
that n u² / V = 2 log n. The mesh costs at most 2u, leaving a
further 2u for the error at the nearest mesh point.
-/

open MeasureTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open Real

theorem score_rate_scale {b : ℕ → ℝ} {C D : ℝ} (hC : 1 ≤ C) (hD : 0 < D)
    (hb : Tendsto b atTop (𝓝[>] 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/log (n:ℝ)) atTop atTop) :
    ∀ᶠ n : ℕ in atTop,
      let u := √(2*C) * √(log (n:ℝ)/((n:ℝ)*b n^3))
      0 < n ∧ 0 < b n ∧ b n ≤ 1 ∧ 1 ≤ C/b n^3 ∧ 0 < u ∧ u ≤ 1 ∧
      D/b n^3*(1/(n:ℝ)) ≤ 2*u ∧
      (n+1:ℝ)*(2*exp (-(u*(2*u-u))*n/(C/b n^3))) ≤ 4/(n:ℝ) := by
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,hb.eventually self_mem_nhdsWithin,
    hb.mono_right nhdsWithin_le_nhds |>.eventually (gt_mem_nhds zero_lt_one),
    hlog.eventually_ge_atTop D,hnb.eventually_ge_atTop (2*C)] with n hn hp hb' hl hr
  change 0 < b n at hp
  change b n < 1 at hb'
  change D ≤ log (n:ℝ) at hl
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by positivity
  have hc := zero_lt_one.trans_le hC
  have hh : 0 < log (n:ℝ) := by linarith
  let u := √(2*C) * √(log (n:ℝ)/((n:ℝ)*b n^3))
  have hu : 0 < u := by unfold u; positivity
  have hu2 : u^2 = 2*C*log (n:ℝ)/((n:ℝ)*b n^3) := by
    unfold u
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),mul_div_assoc]
  have hu' : u ≤ 1 := by
    have h : u^2 ≤ 1 := by
      rw [hu2,div_le_iff₀ (by positivity),one_mul]
      exact (le_div_iff₀ hh).mp hr
    nlinarith
  refine ⟨hn,hp,hb'.le,(one_le_div (by positivity)).mpr
    ((pow_le_one₀ hp.le hb'.le).trans hC),hu,hu',?_,?_⟩
  · refine le_trans (b := u^2) ?_ (by nlinarith)
    rw [hu2]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hC hh.le]
  · have heq : -(u*(2*u-u))*n/(C/b n^3) = -(2*log (n:ℝ)) := by
      rw [show u*(2*u-u) = u^2 by ring,hu2]
      field_simp
    change (n+1:ℝ)*(2*exp (-(u*(2*u-u))*n/(C/b n^3))) ≤ _
    rw [heq]
    calc
      _ ≤ (2*n:ℝ)*(2*exp (-(2*log (n:ℝ)))) := by
        gcongr
        linarith
      _ = _ := by
        rw [exp_neg,two_mul (log _),exp_add,exp_log hn0]
        field_simp
        ring

theorem slope_rate_scale {b : ℕ → ℝ} {C : ℝ} (hC : 1 ≤ C)
    (hb : Tendsto b atTop (𝓝[>] 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/log (n:ℝ)) atTop atTop) :
    ∀ᶠ n : ℕ in atTop,
      let u := √(2*C) * √(log (n:ℝ)/((n:ℝ)*b n^3))
      0 < n ∧ 0 < b n ∧ b n ≤ 1 ∧ 1 ≤ C/b n^3 ∧ 0 < u ∧ u ≤ 1 ∧
      128/b n^3*(1/(n:ℝ)) ≤ 2*u ∧
      (n+1:ℝ)*(2*exp (-(u*(2*u-u))*n/(C/b n^3))) ≤ 4/(n:ℝ) := by
  exact score_rate_scale hC (by norm_num : (0:ℝ) < 128) hb hnb

end OracleCount.KernelSlope
