module
public import BestWidth.Attained
import Mathlib.Tactic

/-! For densities of constant local shape a width and a price attain the best limiting risk. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

/-- If |f'| = s√f with s > 0, some width c n^(-1/3) and price attain the best limiting risk. -/
theorem density_attained {f : ℝ → ℝ} (hf : H1Density f) {s : ℝ} (hs : 0 < s)
    (h : ∀ x ∈ Ioc (0:ℝ) 1, 0 < f x ∧ |deriv f x| = s * √(f x)) :
    ∃ c p : ℝ, 0 < c ∧ 0 ≤ p ∧ miseConstant f c p = bestMise f := by
  obtain ⟨δ,p,hδ,hp,hb⟩ := best_attained
  have hu : 0 < s^(2/3:ℝ) := by positivity
  have hc : 0 < δ/s^(2/3:ℝ) := div_pos hδ hu
  refine ⟨δ/s^(2/3:ℝ),p,hc,hp,?_⟩
  rw [bestMise_eq hf hs h,← hb,mul_comm,miseConstant,profileLoss,← integral_div,
    ← intervalIntegral.integral_mul_const,intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  obtain ⟨h0,h1⟩ := h x hx
  have h2 : 0 < √(f x) := Real.sqrt_pos.mpr h0
  have h3 : deriv f x ≠ 0 := fun e => by
    rw [e,abs_zero] at h1; exact (mul_pos hs h2).ne h1
  have e := edgeTarget_scale (p := p) hc h0 h3
  rw [show |deriv f x|/√(f x) = s by rw [h1]; field_simp,div_mul_cancel₀ _ hu.ne'] at e
  exact e

/-- For the density 3x² the penalised rule computed from the sample attains the best limiting risk
at some width c n^(-1/3) and price p. -/
theorem square_attained : ∃ c p : ℝ, 0 < c ∧ 0 ≤ p ∧ ∀ δ > 0,
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*mise (fun x => 3*x^2) (estimator n (c*(n:ℝ)^(-(1/3):ℝ)) p δ)) atTop
      (𝓝 (bestMise fun x => 3*x^2)) := by
  obtain ⟨c,p,hc,hp,h⟩ := density_attained square_h1 (s := 6/√3) (by positivity) fun x hx =>
    ⟨by have := hx.1; positivity,by
      have hd : HasDerivAt (fun x : ℝ => 3*x^2) (6*x) x := by
        convert (hasDerivAt_pow 2 x).const_mul 3 using 1; norm_num; ring
      have h3 : 0 < √(3:ℝ) := by positivity
      rw [hd.deriv,abs_of_pos (by linarith [hx.1]),Real.sqrt_mul (by norm_num),Real.sqrt_sq hx.1.le]
      field_simp⟩
  refine ⟨c,p,hc,hp,fun δ hδ => h ▸ estimator_mise_limit square_h1 hc hp hδ ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [mul_left_comm,← Real.rpow_add hn']
  norm_num

end OracleCount.BestWidth
