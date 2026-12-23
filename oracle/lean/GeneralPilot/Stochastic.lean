module

public import GeneralPilot.Spline

/-! # Nonnegative kernels with unit row and column integrals

This criterion handles asymmetric pilots. A uniform pointwise bound D
gives a squared column bound D, and both operators are L² contractions.
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot

variable {D : ℝ} {K : ℝ → ℝ → ℝ} {u : ℝ → ℝ}

/-- Jensen's inequality for a single bounded probability density. -/
theorem weighted_sq {p : ℝ → ℝ} (hp : Measurable p)
    (hb : ∀ t ∈ Ioc (0:ℝ) 1, p t ∈ Icc (0:ℝ) D)
    (hone : ∫ t, p t ∂unitVol = 1) (hu : MemLp u 2 unitVol) :
    (∫ t, p t * u t ∂unitVol)^2 ≤ ∫ t, p t * u t ^ 2 ∂unitVol := by
  have hbd : ∀ᵐ t ∂unitVol, ‖p t‖ ≤ D := by
    filter_upwards [unit_ae] with t ht
    rw [Real.norm_of_nonneg (hb t ht).1]
    exact (hb t ht).2
  have hi := (MemLp.of_bound (p := 2) hp.aestronglyMeasurable D hbd).integrable (by norm_num)
  have hl := (hu.integrable (by norm_num)).bdd_mul hp.aestronglyMeasurable hbd
  have hr := hu.integrable_sq.bdd_mul hp.aestronglyMeasurable hbd
  let a := ∫ t, p t * u t ∂unitVol
  have h : ∫ t, (2 * a * (p t * u t) - a^2 * p t) ∂unitVol ≤
      ∫ t, p t * u t ^ 2 ∂unitVol := by
    refine integral_mono_ae ((hl.const_mul _).sub (hi.const_mul _)) hr ?_
    filter_upwards [unit_ae] with t ht
    nlinarith only [mul_nonneg (hb t ht).1 (sq_nonneg (u t - a))]
  rw [integral_sub (hl.const_mul _) (hi.const_mul _), integral_const_mul,
    integral_const_mul, hone] at h
  dsimp only [a] at h
  linarith

theorem stochastic_contract (hm : Measurable (Function.uncurry K))
    (hb : ∀ x ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) 1, K x t ∈ Icc (0:ℝ) D)
    (row : ∀ x ∈ Ioc (0:ℝ) 1, ∫ t, K x t ∂unitVol = 1)
    (col : ∀ t ∈ Ioc (0:ℝ) 1, ∫ x, K x t ∂unitVol = 1)
    (hu : MemLp u 2 unitVol) :
    (∫ x in (0:ℝ)..1, kerOp K u x ^ 2) ≤ ∫ x in (0:ℝ)..1, u x ^ 2 := by
  have hi : Integrable (Function.uncurry fun x t => K x t * u t ^ 2)
      (unitVol.prod unitVol) := by
    refine (hu.integrable_sq.comp_snd unitVol).bdd_mul hm.aestronglyMeasurable (c := D) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae unit_ae,
      Measure.quasiMeasurePreserving_snd.ae unit_ae] with z hx ht
    exact (Real.norm_of_nonneg (hb z.1 hx z.2 ht).1).trans_le (hb z.1 hx z.2 ht).2
  simp only [kerOp, unit_int]
  calc
    _ ≤ ∫ x, ∫ t, K x t * u t ^ 2 ∂unitVol ∂unitVol := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi.integral_prod_left ?_
      filter_upwards [unit_ae] with x hx
      exact weighted_sq (hm.comp (measurable_const.prodMk measurable_id)) (hb x hx) (row x hx) hu
    _ = _ := by
      rw [integral_integral_swap hi]
      refine integral_congr_ae ?_
      filter_upwards [unit_ae] with t ht
      rw [integral_mul_const, col t ht, one_mul]

theorem stochastic_good (hm : Measurable (Function.uncurry K))
    (hb : ∀ x ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) 1, K x t ∈ Icc (0:ℝ) D)
    (row : ∀ x ∈ Ioc (0:ℝ) 1, ∫ t, K x t ∂unitVol = 1)
    (col : ∀ t ∈ Ioc (0:ℝ) 1, ∫ x, K x t ∂unitVol = 1) :
    GoodKernel 1 D K := by
  have hc (t) (ht : t ∈ Ioc (0:ℝ) 1) : MemLp (fun x => K x t) 2 unitVol := by
    refine MemLp.of_bound (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable D ?_
    filter_upwards [unit_ae] with x hx
    exact (Real.norm_of_nonneg (hb x hx t ht).1).trans_le (hb x hx t ht).2
  refine ⟨hm, fun u hu => ?_, fun u hu => ?_, hc, fun t ht => ?_⟩
  · rw [one_mul]
    exact stochastic_contract hm hb row col hu
  · rw [one_mul]
    exact stochastic_contract (K := fun x t => K t x) (hm.comp measurable_swap)
      (fun x hx t ht => hb t ht x hx) col row hu
  · rw [unit_int]
    calc
      _ ≤ ∫ x, D * K x t ∂unitVol := by
        refine integral_mono_ae (hc t ht).integrable_sq
          (((hc t ht).integrable (by norm_num)).const_mul D) ?_
        filter_upwards [unit_ae] with x hx
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hb x hx t ht).2 (hb x hx t ht).1
      _ = D := by rw [integral_const_mul, col t ht, mul_one]

end OracleCount.GeneralPilot
