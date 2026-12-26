module

public import PseudoRegular.RunDual
import Budget.LimitDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-! # G* has no corners

A concave function has at most countably many corners (`Budget.concave_corners`). The corners of the cost
at x lie at prices t with t/f(x) in a countable set. On the level sets of f the slope is zero almost
everywhere, so the integral G* is differentiable at each t > 0 (`runG_deriv`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

variable {f g φ : ℝ → ℝ} {t l x : ℝ}

/-- **G* is differentiable** at each positive price. -/
theorem runG_deriv (h : H1Density f) (ht : 0 < t) : DifferentiableAt ℝ (runG f) t := by
  have hD := h.dens
  set F := ext f
  set g := runSlope f
  let S : Set ℝ := {x ∈ Ioi (0:ℝ) | ¬ DifferentiableAt ℝ priceU x}
  have hS : ((fun s => t/s) '' S).Countable := (Budget.concave_corners priceU_concave).image _
  have hdiff : ∀ᵐ x ∂unitVol, DifferentiableAt ℝ (fun s => runD F g s x) t := by
    filter_upwards [GridGeneral.level_slope hD hS, GridGeneral.level_one hD 0] with x h1 h2
    have hzero (hg : g x = 0) : DifferentiableAt ℝ (fun s => runD F g s x) t := by
      simp only [runD, hg, abs_zero, mul_zero, Real.zero_rpow (show (2/3:ℝ) ≠ 0 by norm_num),
        zero_mul]
      exact differentiableAt_const _
    rcases (hD.nonneg x).eq_or_lt with h3 | h3
    · exact hzero (h2 h3.symm)
    by_cases h4 : DifferentiableAt ℝ priceU (t / F x)
    · exact (h4.comp t (differentiableAt_id.div_const _)).const_mul _
    · exact hzero (h1 ⟨t / F x, ⟨div_pos ht h3, h4⟩, by field_simp⟩)
  have hd : ∀ᵐ x ∂unitVol, HasDerivAt (fun s => runD F g s x)
      (deriv (fun s => runD F g s x) t) t := hdiff.mono fun x hx => hx.hasDerivAt
  have hint {s : ℝ} (hs : 0 ≤ s) := runD_integrable hD hs
  have h2t : (0:ℝ) ≤ 2*t := by positivity
  have hlim : Tendsto (fun k : ℕ => t + 1/((k:ℝ)+1)) atTop (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => ?_⟩
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t
    · have : (0:ℝ) < 1/((k:ℝ)+1) := by positivity
      exact ne_of_gt (lt_add_of_pos_right t this)
  have hmeas : AEStronglyMeasurable (fun x => deriv (fun s => runD F g s x) t) unitVol := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (k : ℕ) x => slope (fun s => runD F g s x) t (t + 1/((k:ℝ)+1))) (fun k => ?_)
      (hd.mono fun x hx => (hasDerivAt_iff_tendsto_slope.mp hx).comp hlim)
    have hk : (0:ℝ) ≤ t + 1/((k:ℝ)+1) := by positivity
    simp only [slope_def_field]
    exact (((hint hk).sub (hint ht.le)).div_const _).aestronglyMeasurable
  have key := hasDerivAt_integral_of_dominated_loc_of_lip (μ := unitVol)
    (F := fun s x => runD F g s x) (s := Ioo (t/2) (2*t))
    (bound := fun x => runD F g (2*t) x / (t/2))
    (Ioo_mem_nhds (half_lt_self ht) (by linarith))
    (by filter_upwards [Ioi_mem_nhds ht] with s hs using
      (hint (le_of_lt hs)).aestronglyMeasurable) (hint ht.le) hmeas
    (ae_of_all _ fun x => by
      have hb : 0 ≤ runD F g (2*t) x / (t/2) :=
        div_nonneg (runD_nonneg hD h2t x) (half_pos ht).le
      refine LipschitzOnWith.of_dist_le_mul fun r hr s hs => ?_
      rw [Real.coe_nnabs, abs_of_nonneg hb, Real.dist_eq, Real.dist_eq]
      have hc {r s : ℝ} (hr : r ∈ Ioo (t/2) (2*t)) (hs : s ∈ Ioo (t/2) (2*t)) (hrs : r ≤ s) :=
        Budget.concave_chord (runD_concave hD x) (runD_mono hD x) (runD_nonneg hD le_rfl x) ht
          hr hs hrs
      rcases le_total r s with h1 | h1
      · rw [abs_sub_comm, abs_sub_comm r s]; exact hc hr hs h1
      · exact hc hs hr h1)
    ((hint h2t).div_const _) hd
  simp only [funext (runG_unit f)]
  exact key.2.differentiableAt

/-- At a positive maximizer of G*(t) - l t the derivative of G* is l. -/
theorem runG_slope (h : H1Density f) (ht : 0 < t)
    (hm : ∀ s, 0 ≤ s → runG f s - l*s ≤ runG f t - l*t) : HasDerivAt (runG f) l t := by
  have h1 := (runG_deriv h ht).hasDerivAt
  have h2 : HasDerivAt (fun s => runG f s - l*s) (deriv (runG f) t - l) t := by
    have h3 := h1.sub ((hasDerivAt_id t).const_mul l)
    rw [mul_one] at h3
    exact h3
  have h3 : IsLocalMax (fun s => runG f s - l*s) t := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using hm s (le_of_lt hs)
  have h4 := h3.hasDerivAt_eq_zero h2
  rwa [sub_eq_zero.mp h4] at h1

end OracleCount.PseudoRegular
