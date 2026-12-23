module

public import Budget.LimitFun
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-! # G* has no corners

A concave function has at most countably many corners (`concave_corners`). The corners of the cost
at x lie at prices t with t/f(x) in a countable set. On the level sets of f the slope is zero almost
everywhere, so the integral G* is differentiable at each t > 0 (`priceG_deriv`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk

variable {f g φ : ℝ → ℝ} {t l x : ℝ}

theorem convex_corners (h : ConvexOn ℝ (Ici 0) φ) :
    {x ∈ Ioi (0:ℝ) | ¬ DifferentiableAt ℝ φ x}.Countable := by
  have hm := h.monotoneOn_rightDeriv
  rw [interior_Ici] at hm
  have hcount := hm.countable_not_continuousWithinAt
  refine hcount.mono ?_
  rintro x ⟨hx, hd⟩
  refine ⟨hx, fun hc => hd ?_⟩
  have hx0 : 0 < x := hx
  have hxi : x ∈ interior (Ici (0:ℝ)) := by rwa [interior_Ici]
  have hr := h.hasDerivWithinAt_rightDeriv_of_mem_interior hxi
  have hl := h.hasDerivWithinAt_leftDeriv_of_mem_interior hxi
  have h1 := h.leftDeriv_le_rightDeriv_of_mem_interior hxi
  have h2 : derivWithin φ (Ioi x) x ≤ derivWithin φ (Iio x) x := by
    have h3 := (hc.continuousAt (Ioi_mem_nhds hx0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio x))
    refine le_of_tendsto h3 ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hx0)] with y hy hy0
    have hyi : y ∈ interior (Ici (0:ℝ)) := by rwa [interior_Ici]
    exact (h.rightDeriv_le_slope_of_mem_interior hyi hx0.le hy).trans
      (h.slope_le_leftDeriv_of_mem_interior (le_of_lt hy0) hxi hy)
  rw [← le_antisymm h1 h2] at hr
  have h4 := hl.union hr
  rw [← hasDerivWithinAt_sdiff_singleton, show (Iio x ∪ Ioi x) \ {x} = univ \ {x} by
    ext y; simp, hasDerivWithinAt_sdiff_singleton, hasDerivWithinAt_univ] at h4
  exact h4.differentiableAt

theorem concave_corners (h : ConcaveOn ℝ (Ici 0) φ) :
    {x ∈ Ioi (0:ℝ) | ¬ DifferentiableAt ℝ φ x}.Countable := by
  have hcount := convex_corners h.neg
  refine hcount.mono ?_
  rintro x ⟨hx, hd⟩
  refine ⟨hx, fun h1 => hd ?_⟩
  simpa using h1.neg

/-- Chords of a nonnegative concave function between t/2 and 2t. -/
theorem concave_chord (h : ConcaveOn ℝ (Ici 0) φ) (hm : MonotoneOn φ (Ici 0))
    (h0 : 0 ≤ φ 0) (ht : 0 < t) {r s : ℝ} (hr : r ∈ Ioo (t/2) (2*t)) (hs : s ∈ Ioo (t/2) (2*t))
    (hrs : r ≤ s) : |φ s - φ r| ≤ φ (2*t)/(t/2) * |s - r| := by
  have hr0 : 0 < r := (half_pos ht).trans hr.1
  have hs0 : 0 < s := hr0.trans_le hrs
  have h1 := hm hr0.le hs0.le hrs
  have h2 := hm hr0.le (by positivity : (0:ℝ) ≤ 2*t) hr.2.le
  rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr hrs)]
  have h6 := hm (mem_Ici.mpr le_rfl) hr0.le hr0.le
  rcases hrs.eq_or_lt with rfl | hlt
  · simp
  have h3 := h.slope_anti_adjacent (mem_Ici.mpr le_rfl) hs0.le hr0 hlt
  have h4 : (φ r - φ 0)/(r-0) ≤ φ (2*t)/(t/2) := by
    rw [sub_zero]
    exact div_le_div₀ (by linarith) (by linarith) (half_pos ht) hr.1.le
  have h5 := h3.trans h4
  rwa [div_le_iff₀ (sub_pos.mpr hlt)] at h5

/-- **G* is differentiable** at each positive price. -/
theorem priceG_deriv (h : H1Density f) (ht : 0 < t) : DifferentiableAt ℝ (priceG f) t := by
  have hD := h.dens
  set F := ext f
  set g := slopeOf f
  let S : Set ℝ := {x ∈ Ioi (0:ℝ) | ¬ DifferentiableAt ℝ priceP x}
  have hS : ((fun s => t/s) '' S).Countable := (concave_corners priceP_concave).image _
  have hdiff : ∀ᵐ x ∂unitVol, DifferentiableAt ℝ (fun s => priceD F g s x) t := by
    filter_upwards [GridGeneral.level_slope hD hS, GridGeneral.level_one hD 0] with x h1 h2
    have hzero (hg : g x = 0) : DifferentiableAt ℝ (fun s => priceD F g s x) t := by
      simp only [priceD, hg, abs_zero, mul_zero, Real.zero_rpow (show (2/3:ℝ) ≠ 0 by norm_num),
        zero_mul]
      exact differentiableAt_const _
    rcases (hD.nonneg x).eq_or_lt with h3 | h3
    · exact hzero (h2 h3.symm)
    by_cases h4 : DifferentiableAt ℝ priceP (t / F x)
    · exact (h4.comp t (differentiableAt_id.div_const _)).const_mul _
    · exact hzero (h1 ⟨t / F x, ⟨div_pos ht h3, h4⟩, by field_simp⟩)
  have hd : ∀ᵐ x ∂unitVol, HasDerivAt (fun s => priceD F g s x)
      (deriv (fun s => priceD F g s x) t) t := hdiff.mono fun x hx => hx.hasDerivAt
  have hint {s : ℝ} (hs : 0 ≤ s) := priceD_integrable hD hs
  have h2t : (0:ℝ) ≤ 2*t := by positivity
  have hlim : Tendsto (fun k : ℕ => t + 1/((k:ℝ)+1)) atTop (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => ?_⟩
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t
    · have : (0:ℝ) < 1/((k:ℝ)+1) := by positivity
      exact ne_of_gt (lt_add_of_pos_right t this)
  have hmeas : AEStronglyMeasurable (fun x => deriv (fun s => priceD F g s x) t) unitVol := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (k : ℕ) x => slope (fun s => priceD F g s x) t (t + 1/((k:ℝ)+1))) (fun k => ?_)
      (hd.mono fun x hx => (hasDerivAt_iff_tendsto_slope.mp hx).comp hlim)
    have hk : (0:ℝ) ≤ t + 1/((k:ℝ)+1) := by positivity
    simp only [slope_def_field]
    exact (((hint hk).sub (hint ht.le)).div_const _).aestronglyMeasurable
  have key := hasDerivAt_integral_of_dominated_loc_of_lip (μ := unitVol)
    (F := fun s x => priceD F g s x) (s := Ioo (t/2) (2*t))
    (bound := fun x => priceD F g (2*t) x / (t/2))
    (Ioo_mem_nhds (half_lt_self ht) (by linarith))
    (by filter_upwards [Ioi_mem_nhds ht] with s hs using
      (hint (le_of_lt hs)).aestronglyMeasurable) (hint ht.le) hmeas
    (ae_of_all _ fun x => by
      have hb : 0 ≤ priceD F g (2*t) x / (t/2) :=
        div_nonneg (priceD_nonneg hD h2t x) (half_pos ht).le
      refine LipschitzOnWith.of_dist_le_mul fun r hr s hs => ?_
      rw [Real.coe_nnabs, abs_of_nonneg hb, Real.dist_eq, Real.dist_eq]
      have hc {r s : ℝ} (hr : r ∈ Ioo (t/2) (2*t)) (hs : s ∈ Ioo (t/2) (2*t)) (hrs : r ≤ s) :=
        concave_chord (priceD_concave hD x) (priceD_mono hD x) (priceD_nonneg hD le_rfl x) ht
          hr hs hrs
      rcases le_total r s with h1 | h1
      · rw [abs_sub_comm, abs_sub_comm r s]; exact hc hr hs h1
      · exact hc hs hr h1)
    ((hint h2t).div_const _) hd
  simp only [funext (priceG_unit f)]
  exact key.2.differentiableAt

/-- At a positive maximizer of G*(t) - l t the derivative of G* is l. -/
theorem priceG_slope (h : H1Density f) (ht : 0 < t)
    (hm : ∀ s, 0 ≤ s → priceG f s - l*s ≤ priceG f t - l*t) : HasDerivAt (priceG f) l t := by
  have h1 := (priceG_deriv h ht).hasDerivAt
  have h2 : HasDerivAt (fun s => priceG f s - l*s) (deriv (priceG f) t - l) t := by
    have h3 := h1.sub ((hasDerivAt_id t).const_mul l)
    rw [mul_one] at h3
    exact h3
  have h3 : IsLocalMax (fun s => priceG f s - l*s) t := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using hm s (le_of_lt hs)
  have h4 := h3.hasDerivAt_eq_zero h2
  rwa [sub_eq_zero.mp h4] at h1

end OracleCount.Budget
