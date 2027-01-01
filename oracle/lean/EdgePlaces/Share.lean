module

public import Tolerance.Budget
public import EdgePlaces.Conj
import Mathlib.Tactic

/-! # The loss with a limited number of bins as a minimum over the sharing of the bins

`freeE r` = sup over s ≥ 0 of P(s) - r s is the least loss per natural length with r bins per natural
length, in [0,∞]. It is infinite at r = 0. `shareLoss` is ∫ θ f E(r). `share_least`: G(l) is the least
value of `shareLoss` over all r ≥ 0 with ∫ θ r ≤ l, and it is attained. `share_equal`: the same r
everywhere gives the upper bound E(l/Θ) ∫ (f|f'|)^(2/3).

This is `conj_lower` and `conj_attains` for the curve P, at the price t with G(l) = G*(t) - l t. The
derivative of G* at t is l, so r = P'(t/f) uses the whole budget. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.EdgePlaces
open GeneralPilot SharpRisk GridGeneral ScoreWeight Budget
variable {f r : ℝ → ℝ} {l t : ℝ}

/-- E(r) = sup_{s ≥ 0} (P(s) - r s), in [0,∞]. -/
def freeE (r : ℝ) : ℝ≥0∞ := conj priceP r

/-- ∫ θ f E(r). -/
def shareLoss (f r : ℝ → ℝ) : ℝ≥0∞ := curveLoss f freeE r

/-- θ f = (f |f'|)^(2/3). -/
theorem theta_mul (h : H1Density f) :
    ∀ᵐ x ∂unitVol, theta f x * f x = (f x * |deriv f x|)^(2/3:ℝ) := by
  filter_upwards [h1_ae h] with x ⟨h1, h2⟩
  rcases h1.eq_or_lt with h3 | h3
  · rw [← h3, mul_zero, zero_mul, Real.zero_rpow (by norm_num)]
  · rw [theta, sq_abs, ← weight_div h3]; field_simp

theorem price_int (h : H1Density f) (ht : 0 ≤ t) :
    Integrable (fun x => theta f x * f x * priceP (t / f x)) unitVol := by
  have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (price_integrable h ht)
  have h2 : Integrable (fun x => (f x * |deriv f x|)^(2/3:ℝ) * priceP (t / f x)) unitVol := h1
  exact h2.congr ((theta_mul h).mono fun x hx => by dsimp only; rw [hx])

theorem priceG_theta (h : H1Density f) (t : ℝ) :
    ∫ x, theta f x * f x * priceP (t / f x) ∂unitVol = priceG f t := by
  rw [priceG, unit_integral]
  exact integral_congr_ae ((theta_mul h).mono fun x hx => by dsimp only; rw [hx])

/-- **No sharing beats G(l).** -/
theorem share_lower (h : H1Density f) (hl : 0 < l) (hr : Share f l r) :
    ENNReal.ofReal (budgetG f l) ≤ shareLoss f r := by
  obtain ⟨t, ht, hm⟩ := priceG_max h hl
  rw [budgetG_eq ht hm, ← priceG_theta h]
  exact conj_lower h ht hr (price_int h ht)

/-- The number r = P'(t/f) of bins per natural length at the price t. -/
def shareAt (f : ℝ → ℝ) (t : ℝ) : ℝ → ℝ := slopeAt priceP f t

/-- The price t at which r = P'(t/f) uses the whole budget. -/
theorem share_price (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (hl : 0 < l) :
    ∃ t > 0, budgetG f l = priceG f t - l*t ∧ ∫ x, theta f x * shareAt f t x ∂unitVol = l := by
  obtain ⟨t, h0, hm⟩ := priceG_max h hl
  have ht := Tolerance.max_pos h (by push Not at hne; exact hne) hl h0 hm
  refine ⟨t, ht, budgetG_eq h0 hm, ?_⟩
  rw [← binDens_total h ht hm, unit_integral]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : f x = 0
  · simp [binDens, theta, hx]
  · simp only [theta, shareAt, slopeAt, binDens, sq_abs, hx, ite_false]

/-- **Some sharing attains G(l).** -/
theorem share_attains (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (hl : 0 < l) :
    ∃ t > 0, Share f l (shareAt f t) ∧ shareLoss f (shareAt f t) = ENNReal.ofReal (budgetG f l) := by
  obtain ⟨t, ht, hB, hmass⟩ := share_price h hne hl
  rw [hB, ← priceG_theta h]
  exact ⟨t, ht, conj_attains h priceP_concave priceP_mono (priceP_nonneg le_rfl) hl ht
    (price_int h ht.le) hmass⟩

/-- For the uniform density there is no loss and no bin is needed. -/
theorem share_uniform (h : ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (hl : 0 < l) :
    Share f l (fun _ => 0) ∧ shareLoss f (fun _ => 0) = 0 := by
  have hθ : ∀ᵐ x ∂unitVol, theta f x = 0 := by
    have h1 : ∀ᵐ x ∂unitVol, x ∈ Ioo (0:ℝ) 1 := by
      unfold unitVol
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [h1] with x hx
    have h2 : f =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using h y (Ioo_subset_Icc_self hy)
    rw [theta, h2.deriv_eq, deriv_const]; norm_num
  refine ⟨⟨ae_of_all _ fun _ => le_rfl, by simp, by simpa using hl.le⟩, ?_⟩
  rw [shareLoss, curveLoss, lintegral_congr_ae (g := fun _ => 0) (hθ.mono fun x hx => by simp [hx]),
    lintegral_zero]

/-- **G(l) is the least loss over all ways to share the bins.** For every density f in H¹[0,1] and
every l > 0, G(l) is the least value of ∫ θ f E(r) over all r ≥ 0 with ∫ θ r ≤ l. -/
theorem share_least (h : H1Density f) (hl : 0 < l) :
    IsLeast {v | ∃ r, Share f l r ∧ v = shareLoss f r} (ENNReal.ofReal (budgetG f l)) := by
  refine ⟨?_, by rintro _ ⟨r, hr, rfl⟩; exact share_lower h hl hr⟩
  by_cases hne : ∀ x ∈ Icc (0:ℝ) 1, f x = 1
  · obtain ⟨h1, h2⟩ := share_uniform hne hl
    refine ⟨_, h1, le_antisymm (share_lower h hl h1) (h2 ▸ zero_le)⟩
  · obtain ⟨t, -, h1, h2⟩ := share_attains h hne hl
    exact ⟨_, h1, h2.symm⟩

/-- **The same r everywhere** gives an upper bound for G(l). -/
theorem share_equal (h : H1Density f) (hl : 0 < l) {Θ : ℝ} (hΘ : 0 < Θ)
    (hi : Integrable (theta f) unitVol) (hΘ' : ∫ x, theta f x ∂unitVol = Θ) :
    ENNReal.ofReal (budgetG f l) ≤
      freeE (l/Θ) * ENNReal.ofReal (∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) := by
  refine (share_lower (r := fun _ => l/Θ) h hl ⟨ae_of_all _ fun _ => by positivity,
    hi.mul_const _, ?_⟩).trans_eq ?_
  · rw [integral_mul_const, hΘ', mul_div_cancel₀ _ hΘ.ne']
  · have h1 : Integrable (fun x => (f x * |deriv f x|)^(2/3:ℝ)) unitVol := freeW_int h
    rw [unit_integral, ofReal_integral_eq_lintegral_ofReal h1 ((h1_ae h).mono fun x hx =>
      Real.rpow_nonneg (mul_nonneg hx.1 (abs_nonneg _)) _), mul_comm, shareLoss,
      ← lintegral_mul_const'' _ h1.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    exact lintegral_congr_ae ((theta_mul h).mono fun x hx => by dsimp only; rw [hx])

/-- For p = 5 the integral of `best_edges` is the price Q of few bins. -/
theorem edgeInt_five (h : H1Density f) : edgeInt f 5 = budgetQ f := by
  have e : volume.restrict (Icc (0:ℝ) 1) = unitVol := (restrict_Ioc_eq_restrict_Icc).symm
  rw [budgetQ, e, edgeInt]
  refine lintegral_congr_ae ((h1_ae h).mono fun x hx => ?_)
  dsimp only
  split_ifs with h1
  · unfold edgeW; norm_num
  · rw [edgeW, hx.2 (le_antisymm (not_lt.1 h1) hx.1), Real.zero_rpow (by norm_num), zero_mul,
      ENNReal.ofReal_zero]

end OracleCount.EdgePlaces
