import Survey.EqualParts
import FixedPlaces.Main

/-! # Equal bins against free widths

Section 2 of oracle/survey.md ("When are equal bins good enough?") and the section "Equal bins against free widths" of
oracle/entries/oracle-loss.md. By `fixed_bins` the best equal bins lose a multiple of R^(1/3), and the best partition
fixed before the data loses the same multiple of J. How large is R^(1/3) / J? Here θ is `natural f`, one over the
natural length in units of n^(1/3). `R` and `priceOfEqual` are defined in `Survey/EqualParts.lean`.

* `theta_means`: J is the mean of θ(X) and R is the mean of θ(X)³, if X has density f.
* `equal_free`: J ≤ R^(1/3), and R^(1/3) ≤ J · `priceOfEqual t` if the longest natural length is at most t times the shortest.
* `equal_free_sharp`: for every t > 1 some density has equality in the second bound.
* `equal_free_unbounded`: without the condition there is no bound, even for densities close to 1.
* `price_values`: the numbers for t = 2, 5 and 10. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey
variable {f : ℝ → ℝ}



/-- **J and R are means of powers of θ.** -/
theorem theta_means (hf : Density f) :
    J f = ∫ x, natural f x ∂law (Icc 0 1) f ∧ R f = ∫ x, natural f x^3 ∂law (Icc 0 1) f := by
  have h (g : ℝ → ℝ) : ∫ x, g x ∂law (Icc 0 1) f = ∫ x in Icc (0:ℝ) 1, g x * f x := by
    rw [law, integral_withDensity_eq_integral_toReal_smul₀ (density_int hf).aemeasurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (inner_ae01.mono fun x hx => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hf.nonneg x (Ioo_subset_Icc_self hx)), smul_eq_mul, mul_comm]
  refine ⟨by rw [h, J_natural hf], ?_⟩
  rw [h, R, unit_integral]
  exact integral_congr_ae (inner_ae01.mono fun x hx => slope_natural hf hx)

/-- **Equal bins against free widths.** Let f be a density in H¹[0,1]. Then J ≤ R^(1/3). If a ≤ θ ≤ ta almost everywhere
where f > 0, then R^(1/3) is at most J times 2(t²+t+1)/(3t(t+1)) · (t(t+1)/2)^(1/3). -/
theorem equal_free (hf : Density f) : J f ≤ R f^(1/3:ℝ) ∧
    ∀ a t : ℝ, 0 < a → 1 < t →
      (∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), 0 < f x → a ≤ natural f x ∧ natural f x ≤ t*a) →
      R f^(1/3:ℝ) ≤ J f * (2*(t^2+t+1)/(3*t*(t+1)) * (t*(t+1)/2)^(1/3:ℝ)) := by
  refine ⟨OracleCount.FixedPlaces.equal_ge hf.h1, fun a t ha ht h => ?_⟩
  have ht0 : 0 < t := by linarith
  have hJ : 0 ≤ J f := intervalIntegral.integral_nonneg zero_le_one fun x hx =>
    Real.rpow_nonneg (mul_nonneg (hf.nonneg x hx) (abs_nonneg _)) _
  -- θ³ lies below its chord on [a, ta]
  have h1 : R f ≤ a^2 * ((t^2+t+1) * J f - a*(t*(t+1))) := by
    have e : a^2 * ((t^2+t+1) * J f - a*(t*(t+1))) =
        ∫ x in Icc (0:ℝ) 1, (a^2*(t^2+t+1) * (natural f x * f x) - a^3*(t*(t+1)) * f x) := by
      rw [integral_sub ((J_int hf).const_mul _) ((density_int hf).const_mul _), integral_const_mul, integral_const_mul,
        ← J_natural hf, ← unit_integral, hf.mass]
      ring
    rw [e, R, unit_integral]
    refine integral_mono_ae (slope_int hf) (((J_int hf).const_mul _).sub ((density_int hf).const_mul _)) ?_
    filter_upwards [inner_ae01, h] with x hx hb
    rw [slope_natural hf hx]
    rcases (hf.nonneg x (Ioo_subset_Icc_self hx)).eq_or_lt with h0 | h0
    · simp [← h0]
    · obtain ⟨h2, h3⟩ := hb h0
      have h4 : 0 ≤ (natural f x - a) * (t*a - natural f x) * (natural f x + a + t*a) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)) (by linarith [mul_pos ht0 ha])
      nlinarith [mul_nonneg h4 h0.le]
  -- and w²(u - w) ≤ 4u³/27 with u = (t²+t+1) J, w = a t(t+1)
  have h2 : R f ≤ (J f * priceOfEqual t)^3 := by
    refine h1.trans ?_
    rw [mul_pow, price_cube ht0, mul_div_assoc', le_div_iff₀ (by positivity)]
    have : 0 ≤ (2*((t^2+t+1) * J f) - 3*(a*(t*(t+1))))^2 * ((t^2+t+1) * J f + 3*(a*(t*(t+1)))) := by positivity
    nlinarith
  have hR : 0 ≤ R f := intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  have h3 := Real.rpow_le_rpow hR h2 (by norm_num : (0:ℝ) ≤ 1/3)
  rwa [root_cube (mul_nonneg hJ (price_pos ht0).le)] at h3

/-- **The bound is sharp.** For every t > 1 some density in H¹[0,1] has a ≤ θ ≤ ta with an a > 0, and equality. -/
theorem equal_free_sharp {t : ℝ} (ht : 1 < t) : ∃ f, Density f ∧ ∃ a : ℝ, 0 < a ∧
    (∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), a ≤ natural f x ∧ natural f x ≤ t*a) ∧
    R f^(1/3:ℝ) = J f * (2*(t^2+t+1)/(3*t*(t+1)) * (t*(t+1)/2)^(1/3:ℝ)) := sharp_density ht

/-- **No bound without the condition.** For every M and every ε > 0 some density in H¹[0,1] lies within ε of the uniform
one and has R^(1/3) > M J. -/
theorem equal_free_unbounded (M : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ f, Density f ∧
    (∀ x ∈ Icc (0:ℝ) 1, |f x - 1| ≤ ε) ∧ M * J f < R f^(1/3:ℝ) := steep_density M hε

/-- **The numbers.** The bound is 1.122, 1.699 and 2.558 for t = 2, 5 and 10, up to rounding. So it is below 1.13, 1.70
and 2.56. For t = 3^(1/3), the value for the density ½ + x, it is 1.034. -/
theorem price_values : |priceOfEqual 2 - 1.122| < 0.0005 ∧ |priceOfEqual 5 - 1.699| < 0.0005 ∧
    |priceOfEqual 10 - 2.558| < 0.0005 ∧ |priceOfEqual (3^(1/3:ℝ)) - 1.034| < 0.0005 := by
  have h {t v : ℝ} (ht : 0 < t) (hv : 0.0005 < v) (h1 : (v - 0.0005)^3 < 4*(t^2+t+1)^3/(27*(t*(t+1))^2))
      (h2 : 4*(t^2+t+1)^3/(27*(t*(t+1))^2) < (v + 0.0005)^3) : |priceOfEqual t - v| < 0.0005 := by
    rw [← price_cube ht] at h1 h2
    have h3 := lt_of_pow_lt_pow_left₀ 3 (price_pos ht).le h1
    have h4 := lt_of_pow_lt_pow_left₀ 3 (by linarith) h2
    rw [abs_lt]; constructor <;> linarith
  refine ⟨h ?_ ?_ ?_ ?_, h ?_ ?_ ?_ ?_, h ?_ ?_ ?_ ?_, ?_⟩
  iterate 12 norm_num
  have h0 : (0:ℝ) < 3^(1/3:ℝ) := by positivity
  have h3 := cube_root (show (0:ℝ) ≤ 3 by norm_num)
  generalize (3:ℝ)^(1/3:ℝ) = t at h0 h3 ⊢
  have l : 1.44224 < t := lt_of_pow_lt_pow_left₀ 3 h0.le (by rw [h3]; norm_num)
  have u : t < 1.44226 := lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [h3]; norm_num)
  have l1 : (1.44224^2 + 1.44224 + 1 : ℝ)^3 ≤ (t^2+t+1)^3 := by gcongr
  have u1 : (t^2+t+1)^3 ≤ (1.44226^2 + 1.44226 + 1 : ℝ)^3 := by gcongr
  have l2 : (1.44224 * (1.44224 + 1) : ℝ)^2 ≤ (t*(t+1))^2 := by gcongr
  have u2 : (t*(t+1))^2 ≤ (1.44226 * (1.44226 + 1) : ℝ)^2 := by gcongr
  refine h h0 (by norm_num) ?_ ?_
  · rw [lt_div_iff₀ (by positivity)]; norm_num at l1 u2 ⊢; linarith
  · rw [div_lt_iff₀ (by positivity)]; norm_num at u1 l2 ⊢; linarith

end Survey
