module

public import PseudoRegular.RunDeriv
public import Budget.OrderPlace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-! # Local derivatives and run intensity, following Budget.OrderPlace -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk Budget

variable {f g : ℝ → ℝ} {t l : ℝ}

/-- Run starts per unit of length near x, divided by n^{1/3}: (f'²/f)^(1/3) U'(t/f). -/
def startDens (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (deriv f x ^ 2 / f x)^(1/3:ℝ) * deriv priceU (t / f x)

/-- The same for a density on the line with slope g. -/
def startSlope (f g : ℝ → ℝ) (t x : ℝ) : ℝ := (g x ^ 2 / f x)^(1/3:ℝ) * deriv priceU (t / f x)

/-! ### The derivative of the cost -/

/-- The derivative of the cost at almost every x. -/
theorem runD_hasDeriv (hD : Dens f g) (ht : 0 < t) :
    ∀ᵐ x ∂unitVol, HasDerivAt (fun s => runD f g s x) (startSlope f g t x) t := by
  let S : Set ℝ := {x ∈ Ioi (0:ℝ) | ¬ DifferentiableAt ℝ priceU x}
  have hS : ((fun s => t/s) '' S).Countable := (concave_corners priceU_concave).image _
  filter_upwards [GridGeneral.level_slope hD hS, GridGeneral.level_one hD 0] with x h1 h2
  have hzero (hg : g x = 0) : HasDerivAt (fun s => runD f g s x) (startSlope f g t x) t := by
    simp only [runD, startSlope, hg, abs_zero, mul_zero, zero_pow two_ne_zero, zero_div,
      Real.zero_rpow (show (2/3:ℝ) ≠ 0 by norm_num), Real.zero_rpow (show (1/3:ℝ) ≠ 0 by norm_num),
      zero_mul]
    exact hasDerivAt_const _ _
  rcases (hD.nonneg x).eq_or_lt with h3 | h3
  · exact hzero (h2 h3.symm)
  by_cases h4 : DifferentiableAt ℝ priceU (t / f x)
  · have h5 := (h4.hasDerivAt.comp t ((hasDerivAt_id t).div_const (f x))).const_mul
      ((f x * |g x|)^(2/3:ℝ))
    refine h5.congr_deriv ?_
    rw [startSlope, ← weight_div h3]; ring
  · exact hzero (h1 ⟨t / f x, ⟨div_pos ht h3, h4⟩, by field_simp⟩)

/-- **Lemma 3 on a part of [0,1].** -/
theorem start_deriv (hD : Dens f g) (ht : 0 < t) (E : Set ℝ) :
    Integrable (startSlope f g t) (unitVol.restrict E) ∧
    HasDerivAt (fun s => ∫ x in E, runD f g s x ∂unitVol) (∫ x in E, startSlope f g t x ∂unitVol)
      t := by
  have hd := ae_restrict_of_ae (s := E) (runD_hasDeriv hD ht)
  have hint {s : ℝ} (hs : 0 ≤ s) : Integrable (runD f g s) (unitVol.restrict E) :=
    (runD_integrable hD hs).restrict
  have h2t : (0:ℝ) ≤ 2*t := by positivity
  have hlim : Tendsto (fun k : ℕ => t + 1/((k:ℝ)+1)) atTop (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => ?_⟩
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t
    · have : (0:ℝ) < 1/((k:ℝ)+1) := by positivity
      exact ne_of_gt (lt_add_of_pos_right t this)
  have hmeas : AEStronglyMeasurable (startSlope f g t) (unitVol.restrict E) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (k : ℕ) x => slope (fun s => runD f g s x) t (t + 1/((k:ℝ)+1))) (fun k => ?_)
      (hd.mono fun x hx => (hasDerivAt_iff_tendsto_slope.mp hx).comp hlim)
    have hk : (0:ℝ) ≤ t + 1/((k:ℝ)+1) := by positivity
    simp only [slope_def_field]
    exact (((hint hk).sub (hint ht.le)).div_const _).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_lip (μ := unitVol.restrict E)
    (F := fun s x => runD f g s x) (s := Ioo (t/2) (2*t))
    (bound := fun x => runD f g (2*t) x / (t/2))
    (Ioo_mem_nhds (half_lt_self ht) (by linarith))
    (by filter_upwards [Ioi_mem_nhds ht] with s hs using
      (hint (le_of_lt hs)).aestronglyMeasurable) (hint ht.le) hmeas
    (ae_of_all _ fun x => by
      have hb : 0 ≤ runD f g (2*t) x / (t/2) :=
        div_nonneg (runD_nonneg hD h2t x) (half_pos ht).le
      refine LipschitzOnWith.of_dist_le_mul fun r hr s hs => ?_
      rw [Real.coe_nnabs, abs_of_nonneg hb, Real.dist_eq, Real.dist_eq]
      have hc {r s : ℝ} (hr : r ∈ Ioo (t/2) (2*t)) (hs : s ∈ Ioo (t/2) (2*t)) (hrs : r ≤ s) :=
        concave_chord (runD_concave hD x) (runD_mono hD x) (runD_nonneg hD le_rfl x) ht
          hr hs hrs
      rcases le_total r s with h1 | h1
      · rw [abs_sub_comm, abs_sub_comm r s]; exact hc hr hs h1
      · exact hc hs hr h1)
    ((hint h2t).div_const _) hd)

/-- The integral of `startDens` over a part of [0,1]. -/
theorem startDens_part (f : ℝ → ℝ) (t : ℝ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    ∫ x in Ico u v, startSlope (ext f) (runSlope f) t x ∂unitVol = ∫ x in u..v, startDens f t x := by
  rw [intervalIntegral.integral_of_le huv, setIntegral_congr_set (Ico_ae_eq_Ioc' (by
      rw [unitVol, Measure.restrict_apply (measurableSet_singleton _)]
      exact measure_mono_null inter_subset_left (measure_singleton u)) (by
      rw [unitVol, Measure.restrict_apply (measurableSet_singleton _)]
      exact measure_mono_null inter_subset_left (measure_singleton v))),
    unitVol, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc hu hv)]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  have hx' : x ∈ Ioc (0:ℝ) 1 := Ioc_subset_Ioc hu hv hx
  simp only [startSlope, startDens, runSlope, ext_eq (Ioc_subset_Icc_self hx'), indicator_of_mem hx']

/-- **Lemma 3** with the formula for the derivative of G*. -/
theorem runG_hasDeriv (h : H1Density f) (ht : 0 < t) :
    HasDerivAt (runG f) (∫ x in (0:ℝ)..1, startDens f t x) t := by
  have h1 := (start_deriv h.dens ht univ).2
  simp only [Measure.restrict_univ] at h1
  rw [show runG f = fun s => ∫ x, runD (ext f) (runSlope f) s x ∂unitVol from
    funext (runG_unit f)]
  refine h1.congr_deriv ?_
  rw [← unit_integral]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
  rw [uIoc_of_le zero_le_one] at hx
  simp only [startSlope, startDens, ext_eq (Ioc_subset_Icc_self hx), indicator_of_mem hx]

/-- At a positive maximizer the total of `startDens` is l. -/
theorem startDens_total (h : H1Density f) (ht : 0 < t)
    (hm : ∀ s, 0 ≤ s → runG f s - l*s ≤ runG f t - l*t) :
    ∫ x in (0:ℝ)..1, startDens f t x = l :=
  (runG_hasDeriv h ht).unique (runG_slope h ht hm)


/-- Positive dual maximizers determine a unique intensity almost everywhere. -/
theorem startDens_unique (h : H1Density f) {s : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ms : ∀ r, 0 ≤ r → runG f r - l*r ≤ runG f s - l*s)
    (mt : ∀ r, 0 ≤ r → runG f r - l*r ≤ runG f t - l*t) :
    startDens f s =ᵐ[unitVol] startDens f t := by
  have eq (r : ℝ) : startSlope (ext f) (runSlope f) r =ᵐ[unitVol] startDens f r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp only [startSlope, startDens, runSlope, ext_eq (Ioc_subset_Icc_self hx), indicator_of_mem hx]
  have aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a < b)
      (ma : ∀ r, 0 ≤ r → runG f r - l*r ≤ runG f a - l*a)
      (mb : ∀ r, 0 ≤ r → runG f r - l*r ≤ runG f b - l*b) :
      startDens f b =ᵐ[unitVol] startDens f a := by
    have ia := (start_deriv h.dens ha univ).1
    have ib := (start_deriv h.dens hb univ).1
    rw [Measure.restrict_univ] at ia ib
    refine (integral_eq_iff_of_ae_le (ib.congr (eq b)) (ia.congr (eq a)) ?_).mp ?_
    · filter_upwards [runD_hasDeriv h.dens ha, runD_hasDeriv h.dens hb, eq a, eq b]
        with x da db ea eb
      rw [← ea, ← eb]
      have hc := runD_concave h.dens x
      exact (hc.le_slope_of_hasDerivAt ha.le hb.le hab db).trans
        (hc.slope_le_of_hasDerivAt ha.le hb.le hab da)
    · rw [← unit_integral, ← unit_integral, startDens_total h hb mb, startDens_total h ha ma]
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact (aux hs ht hst ms mt).symm
  · exact EventuallyEq.rfl
  · exact aux ht hs hts mt ms

end OracleCount.PseudoRegular
