module
public import Penalised.CapBound
public import Penalised.Fourth
public import Penalised.Series
public import Penalised.Marks
import Mathlib.Tactic

/-! Failure events can depend on the path. Fourth moments suffice. -/
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def moment4 := ∫ W, osc W ^ 4 ∂wiener

theorem rare_sq {s : Set Path} {A t : ℝ} (ht : 0 < t)
    (hs : wiener.real s ≤ A*t^2) (X : Path → ℝ)
    (h2 : Integrable (fun W => X W ^ 2) wiener)
    (h4 : Integrable (fun W => X W ^ 4) wiener)
    (he : (∫ W, X W ^ 4 ∂wiener) = moment4) :
    (∫ W in s, X W ^ 2 ∂wiener) ≤ (A + moment4)*t := by
  have h := integral_mono (h2.restrict (s := s))
    ((integrable_const (1/t)).add (h4.restrict.const_mul t)) (by
      intro W
      simp only [Pi.add_apply]
      apply (mul_le_mul_iff_right₀ ht).mp
      rw [mul_add, mul_one_div_cancel ht.ne']
      nlinarith [sq_nonneg (t * X W ^ 2 - 1), mul_nonneg ht.le (sq_nonneg (X W))])
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) (h4.restrict.const_mul t), setIntegral_const,
    smul_eq_mul,integral_const_mul] at h
  have hb : (∫ W in s, X W ^ 4 ∂wiener) ≤ moment4 := by
    rw [← he]
    exact setIntegral_le_integral h4 (Eventually.of_forall fun W => by
      change 0 ≤ X W ^ 4
      positivity)
  have hc : wiener.real s * (1/t) ≤ A*t := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ ht]
    nlinarith
  exact h.trans (by nlinarith)

theorem rare_cap (θ : ℝ) {p : ℝ} (hp : 0 ≤ p) (n : ℕ) {s : Set Path}
    {A t : ℝ} (hA : 0 ≤ A) (ht : 0 < t) (hu : t ≤ 1) (hs : wiener.real s ≤ A*t^2) :
    (∫ W in s, fourCap θ p n W ∂wiener) ≤ capConstant θ p * ((n:ℝ)+3)^3 * ((A+moment4)*t) := by
  have hm : 0 ≤ moment4 := integral_nonneg fun W => by positivity
  have hi (i : ℕ) : Integrable (fun W => stepOsc W i ^ 2) wiener :=
    (stationary_shift i).integrable_comp_of_integrable sq_integrable
  have hj (i : ℕ) : Integrable (fun W => stepOsc W i ^ 4) wiener :=
    (stationary_shift i).integrable_comp_of_integrable fourth_int
  have he (i : ℕ) : (∫ W, stepOsc W i ^ 4 ∂wiener) = moment4 := integral_shift i fourth_int
  apply fourCap_bound θ hp n (by positivity)
  · exact fun i => rare_sq ht hs (fun W => stepOsc W i) (hi i) (hj i) (he i)
  · exact fun i => rare_sq ht hs (fun W => stepOsc (shift 1 W) i)
      ((stationary_shift 1).integrable_comp_of_integrable (hi i))
      ((stationary_shift 1).integrable_comp_of_integrable (hj i))
      ((integral_shift 1 (hj i)).trans (he i))
  · nlinarith [mul_nonneg hA (show 0 ≤ t-t^2 by nlinarith)]

theorem poly_geom (C K : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hu : ρ < 1) :
    Summable (fun n : ℕ => C * ((n:ℝ)+3)^3 * (K*ρ^n)) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 3
    (show ‖ρ‖ < 1 by rwa [Real.norm_of_nonneg hρ.le])
  apply (((summable_nat_add_iff 3).mpr h).mul_left (C*K/ρ^3)).congr
  intro n
  rw [pow_add]
  push_cast
  field_simp

end OracleCount.Penalised.Local
