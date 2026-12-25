module

public import TameBins.CriticalRow
public import TameBins.ProfileExample
public import TameBins.ProfileRhoLarge
import Mathlib.Tactic

/-!
# The rows of cells in the example densities

The end of `Rho.ex s` at infinity is live, with the limit `s`. Where `n x f(x)` is `lam`, the number
of bins per observation is about `countC * lam ^ (-1/3)`, since the order of `f` tends to 1.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails.High
open OracleCount TameBins.Sparse.Ends TameBins.Sparse Row CritShape
open Real (exp log)
open Rho (ex spot far)

variable {n k : ℕ} {f : ℝ → ℝ} {S : Set ℝ} {s v w x b lam M c c' ζ : ℝ}

/-- The end of the line at `+∞`. -/
def top : End := ⟨0, 1, 1, .inl rfl, .inl ⟨rfl, rfl⟩⟩

theorem pt_top (u : ℝ) : top.pt u = exp u := by simp [End.pt, top]

theorem psi_top (f : ℝ → ℝ) (n : ℕ) (u : ℝ) : n * top.psi f u = strength f n 0 (exp u) := by
  rw [End.psi, pt_top, strength, sub_zero]; simp [top]

theorem strip_top (v w : ℝ) : strip top v w = Ico (exp v) (exp w) := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [pt_top]; exact ⟨Real.exp_le_exp.2 hu.1, Real.exp_lt_exp.2 hu.2⟩
  · rintro ⟨h1, h2⟩
    have h0 := (Real.exp_pos v).trans_le h1
    exact ⟨log x, ⟨(Real.le_log_iff_exp_le h0).2 h1, (Real.log_lt_iff_lt_exp h0).2 h2⟩, by
      rw [pt_top, Real.exp_log h0]⟩

theorem live_top (hs : 1 < s) : Live (ex s) top := by
  refine ⟨.inl rfl, (dead_or_falls (ex_shape hs) (isDomain_univ _) top).resolve_left ?_⟩
  rintro ⟨a, -, h⟩
  have h1 : exp 1 ≤ exp (max 1 (a + 1)) := Real.exp_le_exp.2 (le_max_left _ _)
  refine (Rho.ex_pos hs h1).ne' (h rfl _ ⟨max 1 (a + 1), ?_, pt_top _⟩)
  exact (lt_add_one a).trans_le (le_max_right _ _)

theorem lim_top (hs : 1 < s) : HasLim (ex s) top (s : EReal) := by
  refine (continuous_coe_real_ereal.tendsto s).comp ?_
  refine ((ex_inClass hs).2.2.2.2.comp Real.tendsto_exp_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with u hu
  rw [Function.comp_apply, drop, pt_top]
  simp only [top, sub_zero, one_mul, Real.abs_exp, Real.log_exp,
    abs_of_nonneg hu]

/-- The order tends to 1 from above. -/
theorem order_near (hs : 1 < s) (hζ : 0 < ζ) : ∀ᶠ x in atTop,
    1 ≤ order (ex s) (fun x => |x|) x ∧ order (ex s) (fun x => |x|) x ≤ 1 + ζ := by
  have h1 := (ex_inClass hs).2.2.2.2
  have h0 : 0 < s := by linarith
  filter_upwards [h1.eventually_const_lt h0, h1.eventually_lt_const (lt_add_one s),
    eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop ((s + 1) / ζ)]
    with x h2 h3 h4 h5
  have h6 := Real.log_pos h4
  rw [abs_of_pos (one_pos.trans h4), abs_of_pos h6] at h2 h3
  have h7 := pos_of_mul_pos_left h2 h6.le
  rw [div_le_iff₀ hζ] at h5
  refine ⟨by linarith, ?_⟩
  have h8 : order (ex s) (fun x => |x|) x - 1 ≤ ζ :=
    le_of_mul_le_mul_right (by linarith) h6
  linarith

/-- The number of bins per observation, from the order and the strength. -/
theorem rate_eq (hn : 1 ≤ n) (hx : 0 < x) (hf : 0 < f x) : (n : ℝ) ^ (2 / 3 : ℝ) * rate f x =
    n * f x * (order f (fun x => |x|) x / strength f n 0 x) ^ (1 / 3 : ℝ) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ (2 / 3 : ℝ) = ((n : ℝ) ^ 2) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
  have h2 : (n * f x : ℝ) = ((n * f x) ^ 3) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h3 : 0 ≤ order f (fun x => |x|) x := by unfold order; positivity
  have h4 : 0 < strength f n 0 x := by rw [strength, sub_zero]; positivity
  rw [h1, rate, ← Real.mul_rpow (by positivity) (by positivity)]
  rw [h2]
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  rw [order, strength, abs_of_pos hx, sub_zero]
  field_simp

/-- The number of bins that the limit law gives, against the number of observations. -/
theorem weight_between (hf : Density f) (hS : MeasurableSet S)
    (h : ∀ x ∈ S, c * (n * f x) ≤ (n : ℝ) ^ (2 / 3 : ℝ) * rate f x ∧
      (n : ℝ) ^ (2 / 3 : ℝ) * rate f x ≤ c' * (n * f x)) :
    c * (n * ∫ x in S, f x) ≤ weightOf f n S ∧ weightOf f n S ≤ c' * (n * ∫ x in S, f x) := by
  have i1 : IntegrableOn (fun x => n * f x) S := (hf.integrable.const_mul _).integrableOn
  have hm : Measurable (rate f) :=
    (hf.meas.mul (measurable_deriv f).abs).pow_const _
  have i2 : IntegrableOn (fun x => (n : ℝ) ^ (2 / 3 : ℝ) * rate f x) S := by
    refine (i1.const_mul c').mono' (hm.const_mul _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Finite.rate_nonneg hf x))]
    exact (h x hx).2
  rw [weightOf, ← integral_const_mul ((n : ℝ) ^ (2 / 3 : ℝ)),
    ← integral_const_mul (n : ℝ), ← integral_const_mul c,
    ← integral_const_mul c']
  exact ⟨setIntegral_mono_on (i1.const_mul c) i2 hS fun x hx => (h x hx).1,
    setIntegral_mono_on i2 (i1.const_mul c') hS fun x hx => (h x hx).2⟩

/-- The two ways to count bins by their last observation. -/
theorem tally_eq (f : ℝ → ℝ) (r₀ : ℝ) (r₁ : EReal) (α β : ℝ) (X : Fin n → ℝ) (P : Bins) (k : ℕ) :
    tallyAt f r₀ r₁ (Ioo α β) X P k = lastCount X P (between f n r₀ r₁ α β) k := by
  unfold tallyAt
  split_ifs with hk
  · simp only [allAt, lastCount, hk, true_or, true_and, between, mem_ofPred_eq, and_assoc]
  · simp only [lastAt, lastCount, hk, false_or, between, mem_ofPred_eq, and_assoc]

theorem spot_exp (s : ℝ) (n : ℕ) (lam : ℝ) : exp (log (spot s n lam)) = spot s n lam :=
  Real.exp_log (Rho.spot_pos _ _ _)

/-- The strength between the places with strength `b` and `lam`. -/
theorem strength_mem (hs : 1 < s) (hn : 1 ≤ n) (h0 : 0 < lam) (h1 : lam < b) (h : b ≤ n * (s - 1))
    (hx : x ∈ Icc (spot s n b) (spot s n lam)) :
    exp 1 ≤ x ∧ lam ≤ strength (ex s) n 0 x ∧ strength (ex s) n 0 x ≤ b := by
  have h2 := Rho.le_spot hs (h0.trans h1) h
  have h3 := Rho.le_spot hs h0 (h1.le.trans h)
  have h4 := h2.trans hx.1
  refine ⟨h4, ?_, ?_⟩
  · refine not_lt.1 fun h5 => hx.2.not_gt ?_
    rw [← Rho.strength_lt_iff hs hn h3 h4, Rho.strength_spot hs h0 (h1.le.trans h)]; exact h5
  · refine not_lt.1 fun h5 => hx.1.not_gt ?_
    rw [← Rho.strength_lt_iff hs hn h4 h2, Rho.strength_spot hs (h0.trans h1) h]; exact h5

/-- A short strip has few observations. -/
theorem strip_mass (hs : 1 < s) (hvw : v ≤ w)
    (h : ∀ u ∈ Icc v w, strength (ex s) n 0 (exp u) ≤ b) :
    n * (∫ x in strip top v w, ex s x) ≤ b * (w - v) := by
  rw [integral_strip _ _ hvw, ← intervalIntegral.integral_const_mul]
  have h1 : (∫ _u in v..w, b) = b * (w - v) := by simp [mul_comm]
  rw [← h1]
  refine intervalIntegral.integral_mono_on hvw ?_ intervalIntegrable_const fun u hu => ?_
  · refine IntervalIntegrable.const_mul ?_ _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hvw]
    exact integrableOn_psi (Rho.density_ex hs).integrable _ measurableSet_Ioc
  · rw [psi_top]; exact h u hu

end TameBins.Profile.Tails.High
