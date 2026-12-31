import PricedTree.Upper
import Mathlib.Tactic

/-! The sum of Z² along one path is large with probability about exp(-m (u-1-log u)/2). Only
exponential moments are used. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology
noncomputable section
namespace OracleCount.PricedTree

/-- The sum of Z² over the first i nodes of the leftmost path. -/
def path : ℕ → Field → ℝ
  | 0, _ => 0
  | i+1, Z => Z [] ^ 2 + path i (child false Z)

@[fun_prop] theorem path_meas (i : ℕ) : Measurable (path i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    change Measurable fun Z : Field => Z [] ^ 2 + path i (child false Z)
    fun_prop

theorem path_moment {v : ℝ} (hv : 0 < v) (i : ℕ) :
    ∫⁻ Z, ENNReal.ofReal (exp ((1-1/v)/2*path i Z)) ∂noise = ENNReal.ofReal (exp (log v/2)^i) := by
  induction i with
  | zero => simp [path]
  | succ i ih =>
    rw [lintegral_split (by fun_prop)]
    have h (p : ℝ × Field × Field) : ENNReal.ofReal (exp ((1-1/v)/2*path (i+1) (join p))) =
        ENNReal.ofReal (exp ((1-1/v)/2*p.1^2)) * ENNReal.ofReal (exp ((1-1/v)/2*path i p.2.1)) := by
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← mul_add]
      rfl
    simp only [h]
    rw [lintegral_prod_mul (f := fun x : ℝ => ENNReal.ofReal (exp ((1-1/v)/2*x^2)))
      (g := fun p : Field × Field => ENNReal.ofReal (exp ((1-1/v)/2*path i p.1)))
      (by fun_prop) (by fun_prop), sq_moment hv,
      lintegral_prod _ (by fun_prop)]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [ih, ← ENNReal.ofReal_mul (exp_pos _).le, pow_succ']

theorem path_real {v : ℝ} (hv : 0 < v) (i : ℕ) :
    Integrable (fun Z => exp ((1-1/v)/2*path i Z)) noise ∧
      ∫ Z, exp ((1-1/v)/2*path i Z) ∂noise = exp (log v/2)^i := by
  have h := path_moment hv i
  constructor
  · refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun Z => (exp_pos _).le), h]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun Z => (exp_pos _).le) (by fun_prop), h,
      ENNReal.toReal_ofReal (by positivity)]

/-- Below the price with t - 1 - log t = 2 log 2, some depth m has more than one node, in the
mean, whose path has energy at least u m, for some u above the price. -/
theorem many_paths {t : ℝ} (ht : 1 < t) (h : t - 1 - log t < 2*log 2) :
    ∃ (u : ℝ) (m : ℕ), t < u ∧ 0 < m ∧ 1 < 2^m * noise.real {Z | u*m ≤ path m Z} := by
  -- a slightly larger rate v
  obtain ⟨v, hv, hv'⟩ : ∃ v, t < v ∧ v - 1 - log v < 2*log 2 := by
    have hc : ContinuousAt (fun x : ℝ => x - 1 - log x) t := by
      have := continuousAt_log (show t ≠ 0 by linarith)
      fun_prop
    obtain ⟨v, h1, h2⟩ := ((hc.eventually_lt_const h).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (a := t) (s := Ioi t))).exists
    exact ⟨v, h2, h1⟩
  let ε := 2*log 2 - (v - 1 - log v)
  have hε : 0 < ε := sub_pos.mpr hv'
  let u := (t+v)/2
  let z := v + ε/2
  have u1 : t < u := by unfold u; linarith
  have u2 : u < v := by unfold u; linarith
  have z1 : v < z := by unfold z; linarith
  have v0 : 0 < v := by linarith
  have u0 : 0 < u := by linarith
  have z0 : 0 < z := by linarith
  let θ := (1-1/v)/2
  have hθ : 0 < θ := by
    have := (div_lt_one v0).mpr (show 1 < v by linarith)
    unfold θ; linarith
  let M := exp (log v/2)
  have hM : 0 < M := exp_pos _
  -- the two error rates
  let r (y : ℝ) := exp ((θ-(1-1/y)/2)*y) * exp (log y/2)
  have hr {y : ℝ} (hy : 0 < y) (hne : y ≠ v) : r y < M := by
    have h1 := log_lt_sub_one_of_pos (div_pos hy v0) (fun e => hne ((div_eq_one_iff_eq v0.ne').mp e))
    rw [log_div hy.ne' v0.ne'] at h1
    unfold r M
    rw [← exp_add]
    refine exp_lt_exp.mpr ?_
    have : (θ-(1-1/y)/2)*y = (1 - y/v)/2 := by unfold θ; field_simp; ring
    rw [this]; linarith
  let K := 2*(exp (-(θ*z))*M)
  have hK : 1 < K := by
    have e : K = exp (log 2 + (-(θ*z) + log v/2)) := by
      unfold K M; rw [exp_add, exp_add, exp_log two_pos]
    rw [e]
    refine one_lt_exp_iff.mpr ?_
    have h1 : θ*z = (v-1)/2 + θ*(ε/2) := by unfold z θ; field_simp
    have h2 : θ ≤ 1/2 := by have := one_div_pos.mpr v0; unfold θ; linarith
    have h3 : θ*(ε/2) ≤ 1/2*(ε/2) := by gcongr
    rw [h1]
    unfold ε at *
    linarith
  have bound (m : ℕ) : M^m ≤ exp (θ*z)^m * noise.real {Z | u*m ≤ path m Z} + r u^m + r z^m := by
    have hS : MeasurableSet {Z | u*m ≤ path m Z} := measurableSet_le measurable_const (path_meas m)
    obtain ⟨i0, e0⟩ := path_real v0 m
    obtain ⟨i1, e1⟩ := path_real u0 m
    obtain ⟨i2, e2⟩ := path_real z0 m
    have ii : Integrable ({Z | u*m ≤ path m Z}.indicator fun _ => exp (θ*z)^m) noise :=
      (integrable_const _).indicator hS
    have j1 := i1.const_mul (exp ((θ-(1-1/u)/2)*u)^m)
    have j2 := i2.const_mul (exp ((θ-(1-1/z)/2)*z)^m)
    have hm := integral_mono i0 ((ii.add j1).add j2) fun Z => ?_
    · have e := (integral_add (ii.add j1) j2).trans (congrArg (· + _) (integral_add ii j1))
      rw [integral_const_mul, integral_const_mul, e1, e2, ← mul_pow, ← mul_pow,
        integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm (noise.real _)] at e
      rw [e0] at hm
      exact hm.trans_eq e
    · set S := path m Z with hS'
      have p1 : 0 ≤ exp ((θ-(1-1/u)/2)*u)^m * exp ((1-1/u)/2*S) := by positivity
      have p2 : 0 ≤ exp ((θ-(1-1/z)/2)*z)^m * exp ((1-1/z)/2*S) := by positivity
      have p3 : 0 ≤ {Z | u*m ≤ path m Z}.indicator (fun _ => exp (θ*z)^m) Z :=
        indicator_nonneg (fun _ _ => by positivity) _
      change exp (θ*S) ≤ {Z | u*m ≤ path m Z}.indicator (fun _ => exp (θ*z)^m) Z +
        exp ((θ-(1-1/u)/2)*u)^m * exp ((1-1/u)/2*S) + exp ((θ-(1-1/z)/2)*z)^m * exp ((1-1/z)/2*S)
      rcases lt_or_ge S (u*m) with a | a
      · have hd : 0 ≤ θ - (1-1/u)/2 := by
          have := one_div_le_one_div_of_le u0 u2.le
          unfold θ; linarith
        have : exp (θ*S) ≤ exp ((θ-(1-1/u)/2)*u)^m * exp ((1-1/u)/2*S) := by
          rw [← exp_natCast_mul, ← exp_add]
          refine exp_le_exp.mpr ?_
          nlinarith [mul_nonneg hd (sub_nonneg.mpr a.le)]
        linarith
      rcases le_or_gt S (z*m) with b | b
      · rw [indicator_of_mem (show Z ∈ {Z | u*m ≤ path m Z} from a)]
        have : exp (θ*S) ≤ exp (θ*z)^m := by
          rw [← exp_natCast_mul]
          refine exp_le_exp.mpr ?_
          nlinarith [mul_le_mul_of_nonneg_left b hθ.le]
        linarith
      · have hd : 0 ≤ (1-1/z)/2 - θ := by
          have := one_div_le_one_div_of_le v0 z1.le
          unfold θ; linarith
        have : exp (θ*S) ≤ exp ((θ-(1-1/z)/2)*z)^m * exp ((1-1/z)/2*S) := by
          rw [← exp_natCast_mul, ← exp_add]
          refine exp_le_exp.mpr ?_
          nlinarith [mul_nonneg hd (sub_nonneg.mpr b.le)]
        linarith
  -- choose m
  have small {y : ℝ} (hy : 0 < y) (hne : y ≠ v) : ∀ᶠ m : ℕ in atTop, (r y/M)^m < 1/4 := by
    have h0 : 0 ≤ r y := by unfold r; positivity
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hM).mpr (hr hy hne))).eventually_lt_const (by norm_num)
  obtain ⟨m, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((small u0 u2.ne).and (small z0 z1.ne')).and
    ((tendsto_pow_atTop_atTop_of_one_lt hK).eventually_gt_atTop 2)).and
    (eventually_gt_atTop 0) |>.exists
  refine ⟨u, m, u1, h4, ?_⟩
  have hMm : 0 < M^m := by positivity
  rw [div_pow, div_lt_iff₀ hMm] at h1 h2
  have h5 := bound m
  have h6 : M^m/2 < exp (θ*z)^m * noise.real {Z | u*m ≤ path m Z} := by linarith
  have e : K^m * exp (θ*z)^m = 2^m * M^m := by
    rw [← mul_pow, ← mul_pow]; congr 1
    unfold K
    rw [show 2*(exp (-(θ*z))*M)*exp (θ*z) = 2*M*(exp (-(θ*z))*exp (θ*z)) by ring, ← exp_add]
    simp
  have h7 : 0 < exp (θ*z)^m := by positivity
  by_contra! hc
  have h8 : 2^m*(exp (θ*z)^m * noise.real {Z | u*m ≤ path m Z}) ≤ exp (θ*z)^m := by
    nlinarith
  have h9 : 2^m*(M^m/2) < 2^m*(exp (θ*z)^m * noise.real {Z | u*m ≤ path m Z}) := by gcongr
  have h10 : 2*exp (θ*z)^m < K^m*exp (θ*z)^m := by gcongr
  linarith

end OracleCount.PricedTree
