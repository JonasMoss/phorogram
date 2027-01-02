module
public import KernelSlope.UniformMesh
import Mathlib.Tactic

/-! # Bandwidth and spatial mesh

For oracle/notes/ratio-one-general.md, §1. With n b³ / log n
tending to infinity, a fixed error costs at most 2/n² at each
mesh point and the oscillation within a mesh cell tends to zero.
-/

open MeasureTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open Real

theorem slope_mesh_scale {b : ℕ → ℝ} {C c D ε : ℝ}
    (hb : Tendsto b atTop (𝓝[>] 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/log (n:ℝ)) atTop atTop)
    (hC : 1 ≤ C) (hc : 0 < c) (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ n in atTop, 0 < n ∧ 0 < b n ∧ b n ≤ 1 ∧ 1 ≤ C/b n^3 ∧
      D/b n^3*(1/(n:ℝ)) ≤ ε/2 ∧
      (n+1:ℝ)*(2*exp (-c*n/(C/b n^3))) ≤ 4/(n:ℝ) := by
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,hb.eventually self_mem_nhdsWithin,
    hb.mono_right nhdsWithin_le_nhds |>.eventually (gt_mem_nhds zero_lt_one),
    hlog.eventually_ge_atTop 1,hnb.eventually_ge_atTop (2*C/c),
    hnb.eventually_ge_atTop (2*D/ε)] with n hn hp hb' hl hr hs
  change 0 < b n at hp
  change b n < 1 at hb'
  change 1 ≤ log (n:ℝ) at hl
  have hh := zero_lt_one.trans_le hl
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := zero_lt_one.trans_le hn'
  have hc' := zero_lt_one.trans_le hC
  refine ⟨hn,hp,hb'.le,(one_le_div (by positivity)).mpr
    ((pow_le_one₀ hp.le hb'.le).trans hC),?_,?_⟩
  · have h := (le_div_iff₀ hh).mp hs
    have h' := (div_le_iff₀ he).mp
      ((le_mul_of_one_le_right (by positivity) hl).trans h)
    rw [mul_one_div]
    field_simp
    linarith
  · have h := (le_div_iff₀ hh).mp hr
    rw [div_mul_eq_mul_div,div_le_iff₀ hc] at h
    have ht : -c*n/(C/b n^3) ≤ -(2*log (n:ℝ)) := by
      rw [div_div_eq_mul_div,div_le_iff₀ hc']
      linarith only [h]
    have heq : exp (2*log (n:ℝ)) = (n:ℝ)^2 := by
      rw [two_mul,exp_add,exp_log hn0,sq]
    calc
      _ ≤ (2*n:ℝ)*(2*exp (-(2*log (n:ℝ)))) := by
        gcongr
        linarith
      _ = _ := by rw [exp_neg,heq]; field_simp; ring

end OracleCount.KernelSlope
