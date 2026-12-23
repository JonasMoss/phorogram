module

public import Budget.OrderPin
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-! # Where the bins are

`binDens` is the density of bins, divided by n^{1/3}. Its integral over [0,1] is the derivative of
G* (`priceG_hasDeriv`), so it is l at a positive maximizer t of G*(t) - l t. In every near-optimal
partition with about l n^{1/3} bins, the number of bins that begin in [u,v) is close to n^{1/3}
times the integral of `binDens` over [u,v] (`bins_place`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk AlmostSure

variable {f g : ℝ → ℝ} {t l : ℝ}

/-- Bins per unit of length near x, divided by n^{1/3}: (f'²/f)^(1/3) P'(t/f). -/
def binDens (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (deriv f x ^ 2 / f x)^(1/3:ℝ) * deriv priceP (t / f x)

/-- The same for a density on the line with slope g. -/
def slopeD (f g : ℝ → ℝ) (t x : ℝ) : ℝ := (g x ^ 2 / f x)^(1/3:ℝ) * deriv priceP (t / f x)

/-! ### The derivative of the cost -/

theorem weight_div {a b : ℝ} (hb : 0 < b) :
    (b*|a|)^(2/3:ℝ) * (1/b) = (a^2/b)^(1/3:ℝ) := by
  have h1 : (|a|^2)^(1/3:ℝ) = |a|^(2/3:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg a)]; norm_num
  rw [← sq_abs a, Real.div_rpow (sq_nonneg _) hb.le, h1, Real.mul_rpow hb.le (abs_nonneg a),
    show (2/3:ℝ) = 1 - 1/3 by norm_num, Real.rpow_sub hb 1, Real.rpow_one]
  field_simp

/-- The derivative of the cost at almost every x. -/
theorem priceD_hasDeriv (hD : Dens f g) (ht : 0 < t) :
    ∀ᵐ x ∂unitVol, HasDerivAt (fun s => priceD f g s x) (slopeD f g t x) t := by
  let S : Set ℝ := {x ∈ Ioi (0:ℝ) | ¬ DifferentiableAt ℝ priceP x}
  have hS : ((fun s => t/s) '' S).Countable := (concave_corners priceP_concave).image _
  filter_upwards [GridGeneral.level_slope hD hS, GridGeneral.level_one hD 0] with x h1 h2
  have hzero (hg : g x = 0) : HasDerivAt (fun s => priceD f g s x) (slopeD f g t x) t := by
    simp only [priceD, slopeD, hg, abs_zero, mul_zero, zero_pow two_ne_zero, zero_div,
      Real.zero_rpow (show (2/3:ℝ) ≠ 0 by norm_num), Real.zero_rpow (show (1/3:ℝ) ≠ 0 by norm_num),
      zero_mul]
    exact hasDerivAt_const _ _
  rcases (hD.nonneg x).eq_or_lt with h3 | h3
  · exact hzero (h2 h3.symm)
  by_cases h4 : DifferentiableAt ℝ priceP (t / f x)
  · have h5 := (h4.hasDerivAt.comp t ((hasDerivAt_id t).div_const (f x))).const_mul
      ((f x * |g x|)^(2/3:ℝ))
    refine h5.congr_deriv ?_
    rw [slopeD, ← weight_div h3]; ring
  · exact hzero (h1 ⟨t / f x, ⟨div_pos ht h3, h4⟩, by field_simp⟩)

/-- **Lemma 3 on a part of [0,1].** -/
theorem place_deriv (hD : Dens f g) (ht : 0 < t) (E : Set ℝ) :
    HasDerivAt (fun s => ∫ x in E, priceD f g s x ∂unitVol) (∫ x in E, slopeD f g t x ∂unitVol)
      t := by
  have hd := ae_restrict_of_ae (s := E) (priceD_hasDeriv hD ht)
  have hint {s : ℝ} (hs : 0 ≤ s) : Integrable (priceD f g s) (unitVol.restrict E) :=
    (priceD_integrable hD hs).restrict
  have h2t : (0:ℝ) ≤ 2*t := by positivity
  have hlim : Tendsto (fun k : ℕ => t + 1/((k:ℝ)+1)) atTop (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => ?_⟩
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t
    · have : (0:ℝ) < 1/((k:ℝ)+1) := by positivity
      exact ne_of_gt (lt_add_of_pos_right t this)
  have hmeas : AEStronglyMeasurable (slopeD f g t) (unitVol.restrict E) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (k : ℕ) x => slope (fun s => priceD f g s x) t (t + 1/((k:ℝ)+1))) (fun k => ?_)
      (hd.mono fun x hx => (hasDerivAt_iff_tendsto_slope.mp hx).comp hlim)
    have hk : (0:ℝ) ≤ t + 1/((k:ℝ)+1) := by positivity
    simp only [slope_def_field]
    exact (((hint hk).sub (hint ht.le)).div_const _).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_lip (μ := unitVol.restrict E)
    (F := fun s x => priceD f g s x) (s := Ioo (t/2) (2*t))
    (bound := fun x => priceD f g (2*t) x / (t/2))
    (Ioo_mem_nhds (half_lt_self ht) (by linarith))
    (by filter_upwards [Ioi_mem_nhds ht] with s hs using
      (hint (le_of_lt hs)).aestronglyMeasurable) (hint ht.le) hmeas
    (ae_of_all _ fun x => by
      have hb : 0 ≤ priceD f g (2*t) x / (t/2) :=
        div_nonneg (priceD_nonneg hD h2t x) (half_pos ht).le
      refine LipschitzOnWith.of_dist_le_mul fun r hr s hs => ?_
      rw [Real.coe_nnabs, abs_of_nonneg hb, Real.dist_eq, Real.dist_eq]
      have hc {r s : ℝ} (hr : r ∈ Ioo (t/2) (2*t)) (hs : s ∈ Ioo (t/2) (2*t)) (hrs : r ≤ s) :=
        concave_chord (priceD_concave hD x) (priceD_mono hD x) (priceD_nonneg hD le_rfl x) ht
          hr hs hrs
      rcases le_total r s with h1 | h1
      · rw [abs_sub_comm, abs_sub_comm r s]; exact hc hr hs h1
      · exact hc hs hr h1)
    ((hint h2t).div_const _) hd).2

/-- The integral of `binDens` over a part of [0,1]. -/
theorem binDens_part (f : ℝ → ℝ) (t : ℝ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    ∫ x in Ico u v, slopeD (ext f) (slopeOf f) t x ∂unitVol = ∫ x in u..v, binDens f t x := by
  rw [intervalIntegral.integral_of_le huv, setIntegral_congr_set (Ico_ae_eq_Ioc' (by
      rw [unitVol, Measure.restrict_apply (measurableSet_singleton _)]
      exact measure_mono_null inter_subset_left (measure_singleton u)) (by
      rw [unitVol, Measure.restrict_apply (measurableSet_singleton _)]
      exact measure_mono_null inter_subset_left (measure_singleton v))),
    unitVol, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc hu hv)]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  have hx' : x ∈ Ioc (0:ℝ) 1 := Ioc_subset_Ioc hu hv hx
  simp only [slopeD, binDens, slopeOf, ext_eq (Ioc_subset_Icc_self hx'), indicator_of_mem hx']

/-- **Lemma 3** with the formula for the derivative of G*. -/
theorem priceG_hasDeriv (h : H1Density f) (ht : 0 < t) :
    HasDerivAt (priceG f) (∫ x in (0:ℝ)..1, binDens f t x) t := by
  have h1 := place_deriv h.dens ht univ
  simp only [Measure.restrict_univ] at h1
  rw [show priceG f = fun s => ∫ x, priceD (ext f) (slopeOf f) s x ∂unitVol from
    funext (priceG_unit f)]
  refine h1.congr_deriv ?_
  rw [← unit_integral]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
  rw [uIoc_of_le zero_le_one] at hx
  simp only [slopeD, binDens, ext_eq (Ioc_subset_Icc_self hx), indicator_of_mem hx]

/-- At a positive maximizer the total of `binDens` is l. -/
theorem binDens_total (h : H1Density f) (ht : 0 < t)
    (hm : ∀ s, 0 ≤ s → priceG f s - l*s ≤ priceG f t - l*t) :
    ∫ x in (0:ℝ)..1, binDens f t x = l :=
  (priceG_hasDeriv h ht).unique (priceG_slope h ht hm)

/-! ### The count -/

/-- The total price of a partition when bins that begin in [u,v) have the price t'. -/
theorem place_total (u v t' t : ℝ) (B : Bins) : ∑ e ∈ B, placePrice u v t' t e.1 =
    (t' - t) * (B.filter fun e => u ≤ e.1 ∧ e.1 < v).card + t * B.card := by
  classical
  have h1 (e : ℝ × ℝ) : placePrice u v t' t e.1 =
      (if u ≤ e.1 ∧ e.1 < v then t' - t else 0) + t := by
    by_cases h : u ≤ e.1 ∧ e.1 < v
    · rw [ite_eq_left h, placePrice_in h, sub_add_cancel]
    · rw [ite_eq_right h, placePrice_out h, zero_add]
  simp only [h1]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- The limit cost with the price t' on [u,v). -/
theorem place_integral (h : H1Density f) {t' : ℝ} (ht' : 0 ≤ t') (ht : 0 ≤ t) (u v : ℝ) :
    ∫ x, priceD (ext f) (slopeOf f) (placePrice u v t' t x) x ∂unitVol = priceG f t +
      ((∫ x in Ico u v, priceD (ext f) (slopeOf f) t' x ∂unitVol) -
        ∫ x in Ico u v, priceD (ext f) (slopeOf f) t x ∂unitVol) := by
  have hi' : Integrable (fun x => priceD (ext f) (slopeOf f) t' x) unitVol :=
    priceD_integrable h.dens ht'
  have hi : Integrable (fun x => priceD (ext f) (slopeOf f) t x) unitVol :=
    priceD_integrable h.dens ht
  have hs : Integrable ((Ico u v).indicator fun x => priceD (ext f) (slopeOf f) t' x -
      priceD (ext f) (slopeOf f) t x) unitVol := (hi'.sub hi).indicator measurableSet_Ico
  have h1 : (fun x => priceD (ext f) (slopeOf f) (placePrice u v t' t x) x) = fun x =>
      priceD (ext f) (slopeOf f) t x + (Ico u v).indicator (fun x =>
        priceD (ext f) (slopeOf f) t' x - priceD (ext f) (slopeOf f) t x) x := by
    funext x
    by_cases hx : x ∈ Ico u v
    · rw [placePrice_in hx, indicator_of_mem hx]; ring
    · rw [placePrice_out hx, indicator_of_notMem hx, add_zero]
  rw [h1, integral_add hi hs,
    integral_indicator measurableSet_Ico, integral_sub hi'.restrict hi.restrict, priceG_unit]

/-- **Where the bins are.** -/
theorem bins_place (h : H1Density f) (ht : 0 < t)
    (hm : ∀ s, 0 ≤ s → priceG f s - l*s ≤ priceG f t - l*t)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ Sure f fun n X => ∀ B : Bins, FreePartition B →
      (B.card:ℝ) ≤ (l+δ) * (n:ℝ)^(1/3:ℝ) →
      (n:ℝ)^(2/3:ℝ) * histLoss f X B ≤ budgetG f l + δ →
      |((B.filter fun e => u ≤ e.1 ∧ e.1 < v).card : ℝ) -
        (n:ℝ)^(1/3:ℝ) * ∫ x in u..v, binDens f t x| ≤ ε * (n:ℝ)^(1/3:ℝ) := by
  have hd := place_deriv h.dens ht (Ico u v)
  rw [binDens_part f t hu huv hv] at hd
  set b := ∫ x in u..v, binDens f t x
  obtain ⟨η, hη0, hηt, -, hp, hq⟩ := slope_step hd ht (show 0 < ε/4 by positivity)
  have hδ : 0 < ε*η/(4*(1+t)) := by positivity
  set δ := ε*η/(4*(1+t)) with hδe
  have hδ1 : δ*(1+t) = ε*η/4 := by rw [hδe]; field_simp
  have hε' : 0 < ε*η/4 := by positivity
  have ha : 0 ≤ t+η := by positivity
  have hb : 0 ≤ t-η := by linarith
  refine ⟨δ, hδ, ((place_sure (placePrice_fn ha ht.le u v) h hε').and
    (place_sure (placePrice_fn hb ht.le u v) h hε')).mono ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn X ⟨h1, h2⟩ B hB hc hL
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  replace h1 := h1 B hB
  replace h2 := h2 B hB
  rw [place_integral h ha ht.le, place_total] at h1
  rw [place_integral h hb ht.le, place_total] at h2
  set T := (n:ℝ)^(1/3:ℝ)
  have hT : 0 < T := by positivity
  set N := ((B.filter fun e => u ≤ e.1 ∧ e.1 < v).card : ℝ)
  have hnT : (n:ℝ) = (n:ℝ)^(2/3:ℝ) * T := by rw [← Real.rpow_add hn']; norm_num
  have h3 : n * histLoss f X B ≤ (priceG f t - l*t + δ) * T := by
    rw [budgetG_eq ht.le hm] at hL
    calc n * histLoss f X B = (n:ℝ)^(2/3:ℝ) * histLoss f X B * T := by
          nth_rw 1 [hnT]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hL hT.le
  have h4 := mul_le_mul_of_nonneg_left hc ht.le
  have h5 := mul_le_mul_of_nonneg_right hp hT.le
  have h6 := mul_le_mul_of_nonneg_right hq hT.le
  have h7 : δ*(1+t)*T = ε*η/4*T := by rw [hδ1]
  have h8 : 0 ≤ ε*η*T := by positivity
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_left ?_ hη0
    linarith
  · refine le_of_mul_le_mul_left ?_ hη0
    linarith

end OracleCount.Budget
