import RandomCuts.Model
import StringSlope.Rare
import Mathlib.Tactic

/-! # Two means over three uniform fractions

With at least three candidates, the largest β = p(1-p) has a finite mean of 1/β², and one bound serves all
numbers of candidates: 1/β² is at most the product of (p(1-p))^(-2/3) over the first three. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OracleCount.RandomCuts
variable {m : ℕ}

/-- The factor of one fraction. -/
def thin (p : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((p*(1-p))^(-(2/3):ℝ))

theorem thin_meas : Measurable thin := by unfold thin; fun_prop

theorem thin_fin : ∫⁻ p, thin p ∂uniform < ∞ := by
  have i1 : IntegrableOn (fun p : ℝ => p^(-(2/3):ℝ)) (Icc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have i2 : IntegrableOn (fun p : ℝ => (1-p)^(-(2/3):ℝ)) (Icc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(2/3)) (by norm_num)).comp_sub_left 1
    simpa using this.symm
  have i3 := (i1.add i2).const_mul 2
  refine lt_of_le_of_lt (lintegral_mono_ae (uniform_ae.mono fun p hp => ?_)) i3.lintegral_lt_top
  refine ENNReal.ofReal_le_ofReal ?_
  have q := sub_pos.2 hp.2
  have half {y : ℝ} (hy : 1/2 ≤ y) : y^(-(2/3):ℝ) ≤ 2 := by
    calc y^(-(2/3):ℝ) ≤ (1/2:ℝ)^(-(2/3):ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hy (by norm_num)
      _ = 2^(2/3:ℝ) := by rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
      _ ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have a1 := Real.rpow_nonneg hp.1.le (-(2/3))
  have a2 := Real.rpow_nonneg q.le (-(2/3))
  change _ ≤ 2*(p^(-(2/3):ℝ) + (1-p)^(-(2/3):ℝ))
  rw [Real.mul_rpow hp.1.le q.le]
  rcases le_total (1/2) p with h | h
  · nlinarith [half h]
  · nlinarith [half (y := 1-p) (by linarith)]

/-- The product over the first three candidates. -/
def thins (U : Fin (m+3) → ℝ) : ℝ≥0∞ := ∏ i : Fin (m+3), if (i:ℕ) < 3 then thin (U i) else 1

theorem thins_meas : Measurable (thins (m := m)) := by
  refine Finset.measurable_prod _ fun i _ => ?_
  split_ifs
  · exact thin_meas.comp (measurable_pi_apply i)
  · exact measurable_const

theorem first_three : (Finset.univ.filter fun i : Fin (m+3) => (i:ℕ) < 3).card = 3 := by
  have := Fin.card_filter_val_lt (n := m+3) (m := 3)
  simpa using this

theorem thins_le {U : Fin (m+3) → ℝ} {β : ℝ} (hβ : 0 < β) (hU : ∀ i, U i ∈ Ioo (0:ℝ) 1)
    (h : ∀ i, U i*(1-U i) ≤ β) : ENNReal.ofReal (1/β^2) ≤ thins U := by
  have e : ENNReal.ofReal (1/β^2) = ∏ i : Fin (m+3), if (i:ℕ) < 3 then ENNReal.ofReal (β^(-(2/3):ℝ)) else 1 := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, first_three,
      ← ENNReal.ofReal_pow (Real.rpow_nonneg hβ.le _), ← Real.rpow_natCast (β^(-(2/3):ℝ)), ← Real.rpow_mul hβ.le,
      show (-(2/3):ℝ)*((3:ℕ):ℝ) = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg hβ.le, Real.rpow_natCast, one_div]
  rw [e]
  refine Finset.prod_le_prod fun i _ => ?_
  split_ifs
  · exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (mul_pos (hU i).1 (sub_pos.2 (hU i).2)) (h i) (by norm_num))
  · exact le_rfl

/-- One number for all m. -/
def thinC : ℝ≥0∞ := (∫⁻ p, thin p ∂uniform)^3

theorem thins_mean : ∫⁻ U, thins U ∂(Measure.pi fun _ : Fin (m+3) => uniform) = thinC := by
  unfold thins
  rw [StringSlope.lintegral_prod_coord (g := fun i : Fin (m+3) => fun p => if (i:ℕ) < 3 then thin p else 1) (fun i => by
    split_ifs
    · exact thin_meas
    · exact measurable_const)]
  have e (i : Fin (m+3)) : ∫⁻ p, (if (i:ℕ) < 3 then thin p else 1) ∂uniform = if (i:ℕ) < 3 then ∫⁻ p, thin p ∂uniform else 1 := by
    split_ifs <;> simp
  simp only [e]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, first_three, thinC]

theorem thinC_fin : thinC < ∞ := ENNReal.pow_lt_top thin_fin

/-- The mean of p(1-p). -/
theorem sixth (i : Fin m) : Integrable (fun U : Fin m → ℝ => U i*(1-U i)) (Measure.pi fun _ : Fin m => uniform) ∧
    ∫ U, U i*(1-U i) ∂(Measure.pi fun _ : Fin m => uniform) = 1/6 := by
  have mp := measurePreserving_eval (fun _ : Fin m => uniform) i
  have ii : Integrable (fun p : ℝ => p*(1-p)) uniform := (by fun_prop : Continuous fun p : ℝ => p*(1-p)).continuousOn.integrableOn_Icc
  refine ⟨mp.integrable_comp_of_integrable ii, ?_⟩
  have e := integral_map (μ := Measure.pi fun _ : Fin m => uniform) (f := fun p : ℝ => p*(1-p)) mp.measurable.aemeasurable
    (by rw [mp.map_eq]; exact ii.aestronglyMeasurable)
  rw [mp.map_eq] at e
  refine e.symm.trans ?_
  rw [uniform, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have : ∀ p : ℝ, p*(1-p) = p - p^2 := fun p => by ring
  simp only [this]
  rw [intervalIntegral.integral_sub (f := fun p : ℝ => p) (continuous_id.intervalIntegrable _ _) ((continuous_pow 2).intervalIntegrable _ _)]
  simp; norm_num
end OracleCount.RandomCuts
