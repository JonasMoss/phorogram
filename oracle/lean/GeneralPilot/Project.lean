module

public import GeneralPilot.Hats
public import GeneralPilot.Cells
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The spline projection as a linear estimate, and of a pilot

* `hatKernel_good`: the projection kernel is a good kernel with leverage of order J.
* `L2Pilot.hatProj`: the projection of a pilot is a pilot, with measurable coefficients.
* `hatProj_sqDist_integrable`: the risk of the projection is finite if that of the pilot is. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot

variable {J n : ℕ} {f : ℝ → ℝ} {q : (Fin n → ℝ) → ℝ → ℝ}

/-! ### The kernel -/

/-- The squared norm of a column is the diagonal value of the kernel. -/
theorem hatKernel_diag (hJ : 0 < J) (t : ℝ) :
    (∫ x in (0:ℝ)..1, hatKernel J x t ^ 2) = hatKernel J t t := by
  have h := kerOp_hatSum hJ (fun i => hatSum J (hatInv J i) t) t
  rw [kerOp] at h
  simp only [← hatKernel_coef, hatKernel_symm J t] at h
  simpa only [sq] using h

/-- The leverage of the projection is at most 4 J. -/
theorem hatKernel_diag_le (hJ : 0 < J) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    hatKernel J t t ≤ 4 * J := by
  have h := hatSum_eval_sq_le hJ (fun i => hatSum J (hatInv J i) t) ht
  simp only [← hatKernel_coef, hatKernel_diag hJ] at h
  rcases le_or_gt (hatKernel J t t) 0 with h0 | h0
  · exact h0.trans (by positivity)
  · rw [sq] at h
    exact le_of_mul_le_mul_right h h0

theorem hatKernel_good' (hJ : 0 < J) : GoodKernel 1 (4 * J) (hatKernel J) where
  meas := (hatKernel_cont J).measurable
  op u hu := by rw [one_mul]; exact hatProj_sq_le hJ hu
  adj u hu := by
    have e : (fun s t => hatKernel J t s) = hatKernel J := by
      funext s t; exact hatKernel_symm J t s
    rw [e, one_mul]; exact hatProj_sq_le hJ hu
  col_memLp t _ := hatSum_memLp J _
  col t ht := by
    rw [hatKernel_diag hJ]; exact hatKernel_diag_le hJ (Ioc_subset_Icc_self ht)

/-- The projection kernel has operator norm 1 and columns of squared norm O(J). -/
theorem hatKernel_good : ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, 0 < J → GoodKernel 1 (C * J) (hatKernel J) :=
  ⟨4, by norm_num, fun _ hJ => hatKernel_good' hJ⟩

/-! ### Projection of a pilot -/

/-- The coefficients of the projected pilot are measurable in the sample. -/
theorem L2Pilot.measurable_hatCoef (hq : L2Pilot q) (J i : ℕ) :
    Measurable fun X => hatCoef J (q X) i := by
  unfold hatCoef
  refine Finset.measurable_fun_sum _ fun j _ => Measurable.const_mul ?_ _
  simp only [hatMoment, unitVol_int]
  refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right ?_)
  exact (((hat_cont J j).measurable.comp measurable_snd).mul hq.meas).stronglyMeasurable

/-- A spline with measurable coefficients is a pilot. -/
theorem l2Pilot_hatSum {c : (Fin n → ℝ) → ℕ → ℝ} (hc : ∀ i, Measurable fun X => c X i) :
    L2Pilot fun X => hatSum J (c X) where
  meas := by
    simp only [Function.uncurry_def, hatSum]
    exact Finset.measurable_fun_sum _ fun i _ =>
      ((hc i).comp measurable_fst).mul ((hat_cont J i).measurable.comp measurable_snd)
  memLp X := hatSum_memLp J _

theorem L2Pilot.hatProj_eq (hq : L2Pilot q) (J : ℕ) :
    (fun X => hatProj J (q X)) = fun X => hatSum J (hatCoef J (q X)) :=
  funext fun X => GeneralPilot.hatProj_eq (hq.memLp X)

/-- The projection of a pilot is a pilot. -/
theorem L2Pilot.hatProj (hq : L2Pilot q) (J : ℕ) : L2Pilot fun X => hatProj J (q X) := by
  rw [hq.hatProj_eq J]; exact l2Pilot_hatSum (hq.measurable_hatCoef J)

theorem L2Pilot.hatProj_cont (hq : L2Pilot q) (J : ℕ) (X : Fin n → ℝ) :
    Continuous (GeneralPilot.hatProj J (q X)) := by
  rw [GeneralPilot.hatProj_eq (hq.memLp X)]; exact hatSum_cont J _

/-- Values of f outside [0,1] do not matter for the distance. -/
theorem sqDist_ext (g f : ℝ → ℝ) : sqDist g (ext f) = sqDist g f := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  simp only [ext_eq hx]

theorem density_memLp (h : H1Density f) : MemLp f 2 unitVol := by
  refine (cont_memLp h.dens.cont).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact ext_eq (Ioc_subset_Icc_self hx)

/-- The loss of a pilot is measurable in the sample. -/
theorem L2Pilot.measurable_sqDist (h : H1Density f) (hq : L2Pilot q) :
    Measurable fun X => sqDist (q X) f := by
  simp only [← sqDist_ext _ f, sqDist_eq]
  refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right ?_)
  exact ((hq.meas.sub (h.dens.cont.measurable.comp measurable_snd)).pow_const 2).stronglyMeasurable

/-- The risk of the projected pilot is finite when that of the pilot is. -/
theorem hatProj_sqDist_integrable (h : H1Density f) (hJ : 0 < J) (hq : L2Pilot q)
    (hi : Integrable (fun X => sqDist (q X) f) (sampleLaw f n)) :
    Integrable (fun X => sqDist (hatProj J (q X)) f) (sampleLaw f n) := by
  have := h.prob
  refine (hi.add (integrable_const (sqDist (hatSum J fun _ => 0) f))).mono'
    ((hq.hatProj J).measurable_sqDist h).aestronglyMeasurable (Eventually.of_forall fun X => ?_)
  rw [Real.norm_of_nonneg (sqDist_nonneg _ _)]
  exact hatProj_sqDist_le hJ (hq.memLp X) (density_memLp h) _

/-- The projection inequality in expectation. -/
theorem hatProj_risk_le (h : H1Density f) (hJ : 0 < J) (hq : L2Pilot q)
    (hi : Integrable (fun X => sqDist (q X) f) (sampleLaw f n)) (c : ℕ → ℝ) :
    ∫ X, sqDist (hatProj J (q X)) f ∂sampleLaw f n ≤
      (∫ X, sqDist (q X) f ∂sampleLaw f n) + sqDist (hatSum J c) f := by
  have := h.prob
  refine (integral_mono (hatProj_sqDist_integrable h hJ hq hi) (hi.add (integrable_const _))
    fun X => hatProj_sqDist_le hJ (hq.memLp X) (density_memLp h) c).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul]

end OracleCount.GeneralPilot
