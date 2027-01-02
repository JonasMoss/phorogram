module
public import Penalised.Mean
public import Penalised.Secant
public import Penalised.Surrogate
import Mathlib.Tactic

open MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem H_concave (θ : ℝ) {a b q r s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : |q| ≤ 1/2) (hr : |r| ≤ 1/2) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1) :
    s * H θ a q + t * H θ b r ≤ H θ (s*a+t*b) (s*q+t*r) := by
  have hp : 0 ≤ s*a+t*b := by positivity
  have hu : |s*q+t*r| ≤ 1/2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hs,abs_of_nonneg ht]
    nlinarith
  apply le_of_tendsto_of_tendsto
    (((mean_limit θ ha hq).const_mul s).add ((mean_limit θ hb hr).const_mul t))
    (mean_limit θ hp hu)
  filter_upwards with n
  have i := (value_int θ ha hq n).const_mul s
  have j := (value_int θ hb hr n).const_mul t
  have h := integral_mono (i.add j) (value_int θ hp hu n)
    (fun W => value_concave θ a b q r n W hs ht hst)
  simp only [Pi.add_apply] at h
  rw [integral_add i j, integral_const_mul, integral_const_mul] at h
  simpa only [mean,add_div,mul_div_assoc] using div_le_div_of_nonneg_right h (Nat.cast_nonneg n)

/-- Perspective of the untilted limiting optimum. -/
def J (θ p q : ℝ) := (1-q)*H (θ/(1-q)) (p/(1-q)) 0

variable (θ : ℝ) {p q : ℝ}

theorem J_bounds (p : ℝ) (hq : |q| ≤ 1/4) :
    0 ≤ J θ p q - H θ p q ∧
    J θ p q - H θ p q ≤ 8*q^2*(H θ p q - H θ p (-1/2)) := by
  have hq' : |q| ≤ 1/2 := by linarith
  have hz : |(0:ℝ)| ≤ 1/2 := by norm_num
  have hm : |(-1/2:ℝ)| ≤ 1/2 := by norm_num
  have hf := ((mean_limit_signed (θ/(1-q)) (p/(1-q)) hz).const_mul (1-q)).sub (mean_limit_signed θ p hq')
  have hg := ((mean_limit_signed θ p hq').sub (mean_limit_signed θ p hm)).const_mul (8*q^2)
  constructor
  · apply ge_of_tendsto hf
    filter_upwards with n
    have h : 0 ≤ ∫ W, (1-q)*value (θ/(1-q)) (p/(1-q)) 0 n W - value θ p q n W ∂wiener :=
      integral_nonneg fun W => (surrogate_bounds θ p hq n W).1
    rw [integral_sub ((value_int_signed (θ/(1-q)) (p/(1-q)) hz n).const_mul _) (value_int_signed θ p hq' n),
      integral_const_mul] at h
    simpa only [mean, sub_div, mul_div_assoc] using div_nonneg h (Nat.cast_nonneg n)
  apply le_of_tendsto_of_tendsto hf hg
  filter_upwards with n
  have i := (value_int_signed (θ/(1-q)) (p/(1-q)) hz n).const_mul (1-q)
  have j := value_int_signed θ p hq' n
  have k := value_int_signed θ p hm n
  have h := integral_mono (i.sub j) ((j.sub k).const_mul (8*q^2))
    (fun W => (surrogate_bounds θ p hq n W).2)
  simp only [Pi.sub_apply] at h
  rw [integral_sub i j,integral_const_mul,integral_const_mul,integral_sub j k] at h
  simpa only [mean,sub_div,mul_div_assoc] using div_le_div_of_nonneg_right h (Nat.cast_nonneg n)

theorem H_deriv (p : ℝ) {c : ℝ} (hj : HasDerivAt (J θ p) c 0) :
    HasDerivAt (H θ p) c 0 := by
  apply hasDerivAt_of_quadratic_gap (K := 8*(θ^2/6+2*|p|+3600*V)) hj
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1/4)] with q hq
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hq
  obtain ⟨h₁,h₂⟩ := J_bounds θ p hq.le
  rw [abs_sub_comm,abs_of_nonneg h₁]
  apply h₂.trans
  have hq' : |q| ≤ 1/2 := by linarith
  have h : H θ p q ≤ θ^2/6 + 1800*V + |p| := by
    have hp := H_price_le θ p 0 hq'
    rw [sub_zero] at hp
    linarith [(H_bounds θ le_rfl hq').2]
  have g : -(1800*V) - |p| ≤ H θ p (-1/2) := by
    have hm : |(-1/2:ℝ)| ≤ 1/2 := by norm_num
    have hp := H_price_le θ 0 p hm
    rw [zero_sub,abs_neg] at hp
    linarith [(H_bounds θ le_rfl hm).1]
  nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub h g) (sq_nonneg q)]


/-- Flat signal and zero price. The perspective is exactly linear in the tilt. -/
theorem flat_free_deriv : HasDerivAt (H 0 0) (-H 0 0 0) 0 := by
  apply H_deriv 0 0
  have he : J 0 0 = fun q => (1-q)*H 0 0 0 := by
    ext q
    simp [J]
  rw [he]
  simpa using (((hasDerivAt_id' (0:ℝ)).const_sub 1).mul_const (H 0 0 0))

end OracleCount.Penalised.Local
