module
public import Penalised.FastScanCover
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Sharp normal tail with an independent (potentially unbounded) shift. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanCover
open Real Set Filter Topology MeasureTheory ProbabilityTheory

theorem prefactor_pos {u : ℝ} (hu : 0 < u) : 0 < prefactor u := by
  unfold prefactor
  positivity

theorem tail_integral {u : ℝ} (hu : 0 < u) (v : ℝ) :
    (gaussianReal 0 1).real (Ioi (u-v/u)) / prefactor u =
    ∫ z in Ioi (0:ℝ), exp v * exp (-z) * exp (-(((z-v)/u)^2)/2) := by
  let f := fun z : ℝ => u + (z-v)/u
  have hi : f '' Ioi 0 = Ioi (u-v/u) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      change u-v/u < u + (z-v)/u
      have h : 0 < z := hz
      rw [sub_div]
      linarith [div_pos h hu]
    intro hx
    have h : u-v/u < x := hx
    refine ⟨(x-u)*u+v,?_,?_⟩
    · change 0 < (x-u)*u+v
      field_simp at h
      nlinarith
    unfold f
    field_simp
    ring
  have hd (z : ℝ) (_ : z ∈ Ioi 0) : HasDerivWithinAt f (1/u) (Ioi 0) z :=
    ((((hasDerivAt_id' z).sub_const v).div_const u).const_add u).hasDerivWithinAt
  have hinj : InjOn f (Ioi 0) := by
    intro x _ y _ h
    unfold f at h
    exact sub_left_injective (b := v) ((div_left_inj₀ hu.ne').mp (add_left_cancel h))
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),
    ← hi, integral_image_eq_integral_abs_deriv_smul (f' := fun _ => 1/u)
      measurableSet_Ioi hd hinj, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
  simp only [smul_eq_mul, abs_of_pos (one_div_pos.mpr hu), gaussianPDFReal,
    NNReal.coe_one, mul_one, sub_zero, prefactor]
  have he : -(f z ^ 2)/2 = -(u^2)/2 + v + (-z) + (-(((z-v)/u)^2)/2) := by
    unfold f
    field_simp
    ring
  rw [he, exp_add, exp_add, exp_add]
  field_simp

theorem shifted_limit {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) (v : ℝ) :
    Tendsto (fun n => (gaussianReal 0 1).real (Ioi (u n - v/u n)) / prefactor (u n))
      atTop (𝓝 (exp v)) := by
  let f := fun n (z : ℝ) => exp v * exp (-z) * exp (-(((z-v)/u n)^2)/2)
  have h : Tendsto (fun n => ∫ z in Ioi 0, f n z) atTop
      (𝓝 (∫ z in Ioi (0:ℝ), exp v * exp (-z))) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (show Measurable (f n) by unfold f; fun_prop).aestronglyMeasurable)
      ((integrableOn_exp_neg_Ioi 0).const_mul (exp v)) ?_ ?_
    · intro n
      filter_upwards with z
      unfold f
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by
        linarith [sq_nonneg ((z-v)/u n)]))
    filter_upwards with z
    have ht := ((tendsto_const_nhds (x := z-v)).div_atTop hu).pow 2
    simpa [f] using ((Real.continuous_exp.continuousAt.tendsto.comp (ht.neg.div_const 2)).const_mul (exp v * exp (-z)))
  rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] at h
  exact h.congr' ((hu.eventually (eventually_gt_atTop 0)).mono fun n hn =>
    (tail_integral hn v).symm)


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Integrate the sharp tail over an independent shift. -/
theorem independent_limit {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) {V G : Ω → ℝ}
    (hv : Measurable V) (hg : Measurable G) (hl : HasLaw G (gaussianReal 0 1) μ)
    (hind : IndepFun V G μ) (he : Integrable (fun ω => exp (V ω)) μ) :
    Tendsto (fun n => μ.real {ω | u n - V ω/u n < G ω} / prefactor (u n))
      atTop (𝓝 (∫ ω, exp (V ω) ∂μ)) := by
  let ν := μ.map V
  let tail := fun x => (gaussianReal 0 1).real (Ioi x)
  have hm : Antitone tail := fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)
  let F := fun n v => tail (u n - v/u n) / prefactor (u n)
  have hν : Integrable exp ν := (integrable_map_measure
    (by fun_prop) hv.aemeasurable).2 he
  have ht : Tendsto (fun n => ∫ v, F n v ∂ν) atTop (𝓝 (∫ v, exp v ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun n => (show Measurable (F n) by
        unfold F
        exact (hm.measurable.comp (by fun_prop)).div_const _).aestronglyMeasurable)
      ?_ hν (Eventually.of_forall fun v => shifted_limit hu v)
    filter_upwards [hu.eventually (eventually_gt_atTop 0)] with n hn
    filter_upwards with v
    have hp := prefactor_pos hn
    unfold F tail
    rw [Real.norm_of_nonneg (div_nonneg measureReal_nonneg hp.le),div_le_iff₀ hp, mul_comm]
    exact shifted_tail hn v
  rw [← integral_map hv.aemeasurable (f := exp) (by fun_prop)]
  apply ht.congr
  intro n
  let S := {z : ℝ × ℝ | u n - z.1/u n < z.2}
  have hs : MeasurableSet S := measurableSet_lt (by fun_prop) (by fun_prop)
  have hi : Integrable (S.indicator (1 : ℝ × ℝ → ℝ)) (ν.prod (gaussianReal 0 1)) :=
    (integrable_const _).indicator hs
  change _ = μ.real ((fun ω => (V ω,G ω)) ⁻¹' S) / _
  rw [← map_measureReal_apply (hv.prodMk hg) hs,
    hind.map_prod_eq_prod_map_map hv.aemeasurable hg.aemeasurable, hl.map_eq,
    ← integral_indicator_one hs, integral_prod _ hi, ← integral_div]
  apply integral_congr_ae
  filter_upwards with v
  change tail _ / _ = (∫ x, (Ioi (u n - v/u n)).indicator (1 : ℝ → ℝ) x
    ∂gaussianReal 0 1) / _
  rw [integral_indicator_one measurableSet_Ioi]

end OracleCount.Penalised.Extreme.Fast.ScanCover
