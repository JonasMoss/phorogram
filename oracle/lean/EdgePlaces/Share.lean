module

public import Tolerance.Budget
public import EdgePlaces.Power
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-! # The loss with a limited number of bins as a minimum over the sharing of the bins

`freeE r` = sup over s ≥ 0 of P(s) - r s is the least loss per natural length with r bins per natural
length, in [0,∞]. It is infinite at r = 0. `shareLoss` is ∫ θ f E(r). `share_least`: G(l) is the least
value of `shareLoss` over all r ≥ 0 with ∫ θ r ≤ l, and it is attained. `share_equal`: the same r
everywhere gives the upper bound E(l/Θ) ∫ (f|f'|)^(2/3).

The lower bound holds point by point at each price t. It is attained at the price t with
G(l) = G*(t) - l t and r = P'(t/f), since the derivative of G* at t is l. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.EdgePlaces
open GeneralPilot SharpRisk GridGeneral ScoreWeight Budget
variable {f r : ℝ → ℝ} {l t : ℝ}

/-- E(r) = sup_{s ≥ 0} (P(s) - r s), in [0,∞]. -/
def freeE (r : ℝ) : ℝ≥0∞ := ⨆ s : {s : ℝ // 0 ≤ s}, ENNReal.ofReal (priceP s - r * s)

/-- ∫ θ f E(r). -/
def shareLoss (f r : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (theta f x * f x) * freeE (r x) ∂unitVol

/-- A way to share l n^{1/3} bins: r ≥ 0 bins per natural length with ∫ θ r ≤ l. -/
structure Share (f : ℝ → ℝ) (l : ℝ) (r : ℝ → ℝ) : Prop where
  nonneg : ∀ᵐ x ∂unitVol, 0 ≤ r x
  int : Integrable (fun x => theta f x * r x) unitVol
  mass : ∫ x, theta f x * r x ∂unitVol ≤ l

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
  have hi : Integrable (fun x => theta f x * f x * priceP (t / f x) - t * (theta f x * r x)) unitVol :=
    (price_int h ht).sub (hr.int.const_mul t)
  have h1 : budgetG f l ≤ ∫ x, (theta f x * f x * priceP (t / f x) - t * (theta f x * r x))
      ∂unitVol := by
    rw [integral_sub (price_int h ht) (hr.int.const_mul t), integral_const_mul, priceG_theta h,
      budgetG_eq ht hm]
    linarith [mul_le_mul_of_nonneg_left hr.mass ht]
  refine (ENNReal.ofReal_le_ofReal h1).trans (le_trans (ENNReal.ofReal_le_of_le_toReal (b :=
    ∫⁻ x, ENNReal.ofReal (theta f x * f x * priceP (t / f x) - t * (theta f x * r x)) ∂unitVol) ?_) ?_)
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
    exact sub_le_self _ ENNReal.toReal_nonneg
  refine lintegral_mono_ae ?_
  filter_upwards [theta_nonneg h, h1_ae h] with x h2 h3
  rcases h3.1.eq_or_lt with h4 | h4
  · simp [theta_zero h4.symm]
  have e : theta f x * f x * priceP (t / f x) - t * (theta f x * r x) =
      theta f x * f x * (priceP (t / f x) - r x * (t / f x)) := by field_simp
  rw [e, ENNReal.ofReal_mul (mul_nonneg h2 h4.le)]
  gcongr
  exact le_iSup (fun s : {s : ℝ // 0 ≤ s} => ENNReal.ofReal (priceP s - r x * s))
    ⟨t / f x, div_nonneg ht h4.le⟩

/-- The tangent of P is above P. -/
theorem priceP_tangent {s v : ℝ} (hs : 0 < s) (hv : 0 ≤ v) (hd : DifferentiableAt ℝ priceP s) :
    priceP v ≤ priceP s + deriv priceP s * (v - s) := by
  have hc : ConvexOn ℝ (Ici 0) (-priceP) := priceP_concave.neg
  have h1 : HasDerivAt (-priceP) (-deriv priceP s) s := hd.hasDerivAt.neg
  rcases lt_trichotomy v s with h2 | rfl | h2
  · have h3 := hc.slope_le_of_hasDerivAt (mem_Ici.2 hv) (mem_Ici.2 hs.le) h2 h1
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h2)] at h3
    simp only [Pi.neg_apply] at h3
    linarith
  · simp
  · have h3 := hc.le_slope_of_hasDerivAt (mem_Ici.2 hs.le) (mem_Ici.2 hv) h2 h1
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h2)] at h3
    simp only [Pi.neg_apply] at h3
    linarith

/-- At a point where P has a derivative, the supremum in E is attained there. -/
theorem freeE_deriv {s : ℝ} (hs : 0 < s) (hd : DifferentiableAt ℝ priceP s) :
    freeE (deriv priceP s) = ENNReal.ofReal (priceP s - deriv priceP s * s) :=
  le_antisymm (iSup_le fun ⟨v, hv⟩ => ENNReal.ofReal_le_ofReal (by
    linarith [priceP_tangent hs hv hd]))
    (le_iSup (fun v : {v : ℝ // 0 ≤ v} => ENNReal.ofReal (priceP v - deriv priceP s * v)) ⟨s, hs.le⟩)

theorem deriv_priceP_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ deriv priceP s := by
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hs)]
  exact priceP_mono.derivWithin_nonneg

open scoped Classical in
/-- The number r = P'(t/f) of bins per natural length at the price t. -/
def shareAt (f : ℝ → ℝ) (t x : ℝ) : ℝ := if f x = 0 then 0 else deriv priceP (t / f x)

/-- P has a derivative at t/f(x) for almost every x with θ ≠ 0. -/
theorem price_smooth (h : H1Density f) (ht : 0 < t) :
    ∀ᵐ x ∂unitVol, theta f x = 0 ∨ 0 < f x ∧ DifferentiableAt ℝ priceP (t / f x) := by
  let S : Set ℝ := {x ∈ Ioi (0:ℝ) | ¬ DifferentiableAt ℝ priceP x}
  have hS : ((fun s => t/s) '' S).Countable := (concave_corners priceP_concave).image _
  filter_upwards [level_slope h.dens hS, GridGeneral.ext_ae f, h1_ae h] with x h1 h2 h3
  rw [h2.1, h2.2] at h1
  rcases h3.1.eq_or_lt with h4 | h4
  · exact .inl (theta_zero h4.symm)
  by_cases h5 : DifferentiableAt ℝ priceP (t / f x)
  · exact .inr ⟨h4, h5⟩
  · left
    rw [theta, h1 ⟨t / f x, ⟨div_pos ht h4, h5⟩, by field_simp⟩]
    norm_num

/-- **Some sharing attains G(l).** -/
theorem share_attains (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (hl : 0 < l) :
    ∃ t > 0, Share f l (shareAt f t) ∧ shareLoss f (shareAt f t) = ENNReal.ofReal (budgetG f l) := by
  obtain ⟨t, h0, hm⟩ := priceG_max h hl
  have ht := Tolerance.max_pos h (by push Not at hne; exact hne) hl h0 hm
  have hmass : ∫ x, theta f x * shareAt f t x ∂unitVol = l := by
    rw [← binDens_total h ht hm, unit_integral]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : f x = 0
    · simp [binDens, theta, hx]
    · simp only [theta, shareAt, binDens, sq_abs, hx, ite_false]
  have hint : Integrable (fun x => theta f x * shareAt f t x) unitVol := by
    by_contra h1
    rw [integral_undef h1] at hmass; exact hl.ne hmass
  have hr0 : ∀ᵐ x ∂unitVol, 0 ≤ shareAt f t x := by
    filter_upwards [h1_ae h] with x h1
    unfold shareAt
    split_ifs with h2
    · exact le_rfl
    · exact deriv_priceP_nonneg (div_pos ht (h1.1.lt_of_ne' h2))
  refine ⟨t, ht, ⟨hr0, hint, hmass.le⟩, ?_⟩
  have key : ∀ᵐ x ∂unitVol, 0 ≤ theta f x * f x * priceP (t / f x) - t * (theta f x * shareAt f t x) ∧
      ENNReal.ofReal (theta f x * f x) * freeE (shareAt f t x) =
        ENNReal.ofReal (theta f x * f x * priceP (t / f x) - t * (theta f x * shareAt f t x)) := by
    filter_upwards [price_smooth h ht, theta_nonneg h] with x h1 h2
    rcases h1 with h1 | ⟨h1, h3⟩
    · simp [h1]
    have hs := div_pos ht h1
    have e : theta f x * f x * priceP (t / f x) - t * (theta f x * shareAt f t x) =
        theta f x * f x * (priceP (t / f x) - deriv priceP (t / f x) * (t / f x)) := by
      simp only [shareAt, h1.ne', ite_false]; field_simp
    have h4 : 0 ≤ priceP (t / f x) - deriv priceP (t / f x) * (t / f x) := by
      linarith [priceP_tangent hs le_rfl h3, priceP_nonneg le_rfl]
    have h5 : 0 ≤ theta f x * f x := mul_nonneg h2 h1.le
    rw [e]
    refine ⟨mul_nonneg h5 h4, ?_⟩
    rw [ENNReal.ofReal_mul h5, ← freeE_deriv hs h3, shareAt, ite_eq_right h1.ne']
  have hi : Integrable (fun x => theta f x * f x * priceP (t / f x) -
      t * (theta f x * shareAt f t x)) unitVol := (price_int h ht.le).sub (hint.const_mul t)
  rw [shareLoss, lintegral_congr_ae (key.mono fun x hx => hx.2),
    ← ofReal_integral_eq_lintegral_ofReal hi (key.mono fun x hx => hx.1), integral_sub (price_int h ht.le) (hint.const_mul t),
    integral_const_mul, priceG_theta h, hmass, budgetG_eq h0 hm, mul_comm t]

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
  rw [shareLoss, lintegral_congr_ae (g := fun _ => 0) (hθ.mono fun x hx => by simp [hx]),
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
