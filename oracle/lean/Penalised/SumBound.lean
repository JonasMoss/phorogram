module
public import Penalised.ClockDrift
public import Penalised.ProfileLimit
import Mathlib.Tactic

/-! Uniform domination of density-weighted finite-block means. Multiplying
by the density cancels the denominator in the squared local slope. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem weighted_mean_bound {f : ℝ → ℝ} {p q c : ℝ} {w : ℕ → ℝ}
    (hf : H1Density f) (hc : 0 < c) (hp : 0 ≤ p) (hq : |q| ≤ 1/2)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ J : ℕ, ∀ x ∈ Icc (0:ℝ) 1, ∀ y : ℝ,
      |f x * (mean (blockSlope f n x (w n) J) p q J / J)| ≤
      K*(1+(deriv f y)^2)+K*(deriv f y - cellAverage (deriv f) x (x+w n*J))^2 := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.dens.cont.continuousOn (s := Icc (0:ℝ) 1))
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl,zero_le_one⟩)
  have hv := V_nonneg
  let K := 4*M*(p+3600*V)+2*(2*c)^3
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K,hk,?_⟩
  filter_upwards [hw.eventually_const_lt hc, hw.eventually_lt_const
    (show c < 2*c by linarith)] with n hn hu
  have hw' : 0 < w n := pos_of_mul_pos_right hn (by positivity)
  have hn' : (n:ℝ)*(w n)^3 ≤ (2*c)^3 := by
    have he := pow_le_pow_left₀ hn.le hu.le 3
    rw [mul_pow,← Real.rpow_mul_natCast (by positivity)] at he
    norm_num at he
    exact he
  intro J x hx y
  have hfx := hf.nonneg x hx
  rw [abs_mul,abs_of_nonneg hfx,← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (mean_div_bound _ hp hq J) hfx).trans ?_
  let u := cellAverage (deriv f) x (x+w n*J)
  let v := deriv f y
  have hsq : f x * (blockSlope f n x (w n) J)^2 ≤ (2*c)^3*u^2 := by
    rcases hfx.eq_or_lt with hz | hz
    · rw [← hz,zero_mul]; positivity
    rw [blockSlope,mul_pow,Real.sq_sqrt (by positivity),← mul_assoc,
      mul_div_cancel₀ _ hz.ne']
    exact mul_le_mul_of_nonneg_right hn' (sq_nonneg u)
  have hm : f x ≤ M := by
    have he := hM x hx
    rw [ext_eq hx,Real.norm_eq_abs,abs_of_nonneg hfx] at he
    exact he
  have hc₀ : 4*f x*(p+3600*V) ≤ K := by
    unfold K
    exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
  have hc₁ : 2*(2*c)^3 ≤ K := by unfold K; exact le_add_of_nonneg_left (by positivity)
  have h₂ : u^2 ≤ 2*(v^2+(v-u)^2) := by linarith [sq_nonneg (2*v-u)]
  have hb := hsq.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans
    (show (2*c)^3 * (2*(v^2+(v-u)^2)) ≤ K*(v^2+(v-u)^2) by
      rw [← mul_assoc,mul_comm _ (2:ℝ)]
      exact mul_le_mul_of_nonneg_right hc₁ (by positivity)))
  change f x * slopeCap _ p ≤ K*(1+v^2)+K*(v-u)^2
  unfold slopeCap
  linarith only [hb,hc₀,show 0 ≤ K*(v^2+(v-u)^2) by positivity]

end OracleCount.Penalised.Local
