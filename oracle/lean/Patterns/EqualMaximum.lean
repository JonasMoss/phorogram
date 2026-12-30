module
public import Patterns.EqualPieces
import Mathlib.Tactic

/-! # The sharp constant for the worst phase of equal splitting

See oracle/notes/split-patterns.md, §4.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Equal
open MeasureTheory ProbabilityTheory Filter Set Real HaarRisk
open scoped NNReal Topology

open Template
variable {Q : Pattern} {P : ℝ → ℝ}

/-- Write the width as t times H, with H³ = 12k. Throughout one
period the whole-cell bound is at most (k + 1) / H. -/
private theorem one_period {k H t : ℝ} (hk : 0 < k) (hh : 0 < H) (hc : H^3 = 12*k)
    (hl : 1/k ≤ t) (hr : t ≤ 1) :
    (B (t*H) + 1) / (t*H) ≤ (k+1)/H := by
  have ht := lt_of_lt_of_le (one_div_pos.mpr hk) hl
  have hkt := (div_le_iff₀ hk).mp hl
  have he : B (t*H) = k*t^3 := by rw [B,mul_pow,hc]; ring
  rw [he,div_le_div_iff₀ (by positivity) hh,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hh.le
  linarith only [mul_nonneg (sub_nonneg.mpr hr)
    (show 0 ≤ k*t^2 + t*k - 1 by linarith [mul_nonneg hk.le (sq_nonneg t)])]

theorem phase_ceiling (hu : Uniform Q) (hp : Profile (base Q) P) (x : ℝ) :
    P x ≤ ((Q.k:ℝ)+1) / (12*(Q.k:ℝ))^(1/3:ℝ) := by
  let H := (12*(Q.k:ℝ))^(1/3:ℝ)
  have hk := kpos Q
  have hh : 0 < H := by unfold H; positivity
  obtain ⟨y,⟨hl,hr⟩,hy⟩ := (period hu hp).exists_mem_Ioc (logk_pos Q) x
    (log H - log Q.k)
  rw [sub_add_cancel] at hr
  have hlo : 1/(Q.k:ℝ) ≤ exp y / H := by
    rw [div_le_div_iff₀ hk hh,one_mul]
    have e := Real.exp_le_exp.mpr hl.le
    rw [Real.exp_sub,Real.exp_log hh,Real.exp_log hk] at e
    exact (div_le_iff₀ hk).mp e
  have hhi : exp y / H ≤ 1 := by
    rw [div_le_one hh]
    exact (Real.exp_le_exp.mpr hr).trans_eq (Real.exp_log hh)
  have hw := one_period hk hh (cube (by positivity)) hlo hhi
  rw [div_mul_cancel₀ _ hh.ne'] at hw
  have he : cost Q (exp y) ≤ B (exp y) + 1 :=
    (integral_mono (value_int _ _) (whole_int _) (value_le Q (exp_pos _))).trans_eq (whole_mean _)
  rw [hy,← Real.log_exp y]
  exact (phase_upper hu hp (exp_pos y)).trans
    ((div_le_div_of_nonneg_right he (exp_pos y).le).trans hw)

/-- The finite-k bounds on the same scale, with explicit relative errors. -/
theorem maximum_bounds (hu : Uniform Q) (hp : Profile (base Q) P) :
    (1 - √((1/2:ℝ)/Q.k)) / (12:ℝ)^(1/3:ℝ) ≤ sSup (range P) / (Q.k:ℝ)^(2/3:ℝ) ∧
    sSup (range P) / (Q.k:ℝ)^(2/3:ℝ) ≤ (1 + 1/(Q.k:ℝ)) / (12:ℝ)^(1/3:ℝ) := by
  obtain ⟨_,hm,_,_,hl,_⟩ := extrema hu hp
  obtain ⟨x,hx⟩ := hm.1
  have hr := phase_ceiling hu hp x
  rw [hx] at hr
  have hk := kpos Q
  have he (v : ℝ) : v / (12*(Q.k:ℝ))^(1/3:ℝ) / (Q.k:ℝ)^(2/3:ℝ) =
      (v / Q.k) / (12:ℝ)^(1/3:ℝ) := by
    rw [div_div,Real.mul_rpow (by norm_num) hk.le, mul_assoc,
      ← Real.rpow_add hk,show (1/3:ℝ)+2/3 = 1 by norm_num,Real.rpow_one]
    ring
  have hs : √((Q.k:ℝ)/2) / Q.k = √((1/2:ℝ)/Q.k) := by
    have e : (1/2:ℝ)/Q.k = ((Q.k:ℝ)/2)/(Q.k:ℝ)^2 := by field_simp
    rw [e,Real.sqrt_div (x := (Q.k:ℝ)/2) (by positivity),Real.sqrt_sq hk.le]
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right hl (by positivity))
    rw [lower,he,sub_div (Q.k:ℝ) _ Q.k,div_self hk.ne',hs]
  · refine le_trans (div_le_div_of_nonneg_right hr (by positivity)) ?_
    rw [he,add_div,div_self hk.ne']

/-- The worst phase of the equal k-piece oracle grows as k^(2/3) / 12^(1/3). -/
theorem maximum_limit (f : ℕ → ℝ → ℝ)
    (hf : ∀ k (hk : 2 ≤ k), Profile (base (pieces k hk)) (f k)) :
    Tendsto (fun k : ℕ => sSup (range (f k)) / (k:ℝ)^(2/3:ℝ))
      atTop (𝓝 (1 / (12:ℝ)^(1/3:ℝ))) := by
  have small (c : ℝ) : Tendsto (fun k : ℕ => c / (k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := ((small (1/2)).sqrt.const_sub 1).div_const ((12:ℝ)^(1/3:ℝ))
  have hr := ((small 1).const_add 1).div_const ((12:ℝ)^(1/3:ℝ))
  simp only [Real.sqrt_zero,sub_zero,add_zero] at hl hr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr
  · filter_upwards [eventually_ge_atTop 2] with k hk
    exact (maximum_bounds (uniform k hk) (hf k hk)).1
  · filter_upwards [eventually_ge_atTop 2] with k hk
    exact (maximum_bounds (uniform k hk) (hf k hk)).2

#print axioms phase_ceiling
#print axioms maximum_limit

end OracleCount.Patterns.Equal
