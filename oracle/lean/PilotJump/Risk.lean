import PilotJump.Smooth

/-! # The risk of a linear estimate

An estimate that is an average of w(x,Xᵢ) has mean squared error bias² plus variance/n
(`lin_risk`). `barK` is the kernel of a histogram with fixed bins. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.PilotJump
open KernelSlope GeneralPilot

variable {n : ℕ} {P : Measure ℝ} {b C M : ℝ} {f ψ : ℝ → ℝ} {Θ : Finset ℝ} {w : ℝ → ℝ → ℝ} {c : ℝ → ℝ}

/-- Bias and variance of an average. -/
theorem mse [IsProbabilityMeasure P] (hn : 0 < n) {v : ℝ → ℝ} (hv : MemLp v 2 P) (c : ℝ) :
    ∫ X : Fin n → ℝ, ((∑ i, v (X i))/n - c)^2 ∂iidLaw P n =
      ((∫ t, v t ∂P) - c)^2 + ((∫ t, v t ^ 2 ∂P) - (∫ t, v t ∂P)^2)/n := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set m := ∫ t, v t ∂P with hm
  unfold iidLaw
  let S : (Fin n → ℝ) → ℝ := ∑ i, fun X => v (X i)
  have h1 : MemLp S 2 (Measure.pi fun _ : Fin n => P) := memLp_finsetSum' _ fun i _ =>
    hv.comp_measurePreserving (measurePreserving_eval _ i)
  have h2 : ∫ X, S X ∂(Measure.pi fun _ : Fin n => P) = n*m := by
    simp only [S, Finset.sum_apply]
    have hi (i : Fin n) : Integrable (fun X : Fin n → ℝ => v (X i)) (Measure.pi fun _ : Fin n => P) :=
      (hv.comp_measurePreserving (measurePreserving_eval _ i)).integrable one_le_two
    rw [integral_finsetSum _ fun i _ => hi i]
    simp only [integral_comp_eval (μ := fun _ : Fin n => P) hv.aestronglyMeasurable]
    simp [hm]
  have h3 : Var[S; Measure.pi fun _ : Fin n => P] = n * ((∫ t, v t^2 ∂P) - m^2) := by
    rw [variance_sum_pi fun _ => hv]
    simp only [variance_eq_sub hv]
    simp [hm]; ring
  rw [variance_eq_sub h1, h2] at h3
  simp only [Pi.pow_apply] at h3
  have h4 := h1.integrable_sq
  have h5 := h1.integrable one_le_two
  have e (X : Fin n → ℝ) : ((∑ i, v (X i))/n - c)^2 = S X^2/n^2 - 2*c/n*S X + c^2 := by
    simp only [S, Finset.sum_apply]; field_simp; ring
  simp only [e]
  have i1 : Integrable (fun X => S X^2/(n:ℝ)^2) (Measure.pi fun _ : Fin n => P) := h4.div_const _
  have i2 : Integrable (fun X => 2*c/n*S X) (Measure.pi fun _ : Fin n => P) := h5.const_mul _
  have i3 : Integrable (fun X => S X^2/(n:ℝ)^2 - 2*c/n*S X) (Measure.pi fun _ : Fin n => P) := i1.sub i2
  rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_div, integral_const_mul, h2]
  rw [sub_eq_iff_eq_add] at h3
  rw [h3]; simp; field_simp; ring

/-- **Bias and variance of a linear estimate.** -/
theorem lin_risk [IsProbabilityMeasure P] (hn : 0 < n) (hw : Measurable (Function.uncurry w))
    (hC : ∀ x t, |w x t| ≤ C) (hc : Measurable c) (hM : ∀ x, |c x| ≤ M) :
    Integrable (fun X : Fin n → ℝ => ∫ x, ((∑ i, w x (X i))/n - c x)^2 ∂unitVol) (iidLaw P n) ∧
    ∫ X : Fin n → ℝ, (∫ x, ((∑ i, w x (X i))/n - c x)^2 ∂unitVol) ∂iidLaw P n =
      ∫ x, (((∫ t, w x t ∂P) - c x)^2 + ((∫ t, w x t ^ 2 ∂P) - (∫ t, w x t ∂P)^2)/n) ∂unitVol := by
  have := unitVol_isProb
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hi : Integrable (Function.uncurry fun (X : Fin n → ℝ) x => ((∑ i, w x (X i))/n - c x)^2)
      ((iidLaw P n).prod unitVol) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) ((C+M)^2) (ae_of_all _ fun p => ?_)
    · have h1 : Measurable fun p : (Fin n → ℝ) × ℝ => ∑ i, w p.2 (p.1 i) :=
        Finset.measurable_fun_sum _ fun i _ =>
          hw.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
      exact ((h1.div_const _).sub (hc.comp measurable_snd)).pow_const 2
    · simp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ?_ (hM _))) 2
      rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hC _ _).trans ?_)
      simp [mul_comm]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h1 : Measurable (w x) := hw.comp measurable_prodMk_left
  exact mse hn (MemLp.of_bound h1.aestronglyMeasurable C (ae_of_all _ fun t => hC x t)) (c x)

/-! ### The law of one observation -/

theorem Nice.law (h : Nice f ψ Θ M) (g : ℝ → ℝ) : ∫ t, g t ∂densLaw f = ∫ t, f t * g t ∂unitVol := by
  rw [densLaw, integral_withDensity_eq_integral_toReal_smul h.meas.ennreal_ofReal (by simp)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [ENNReal.toReal_ofReal (h.nonneg t), smul_eq_mul]

theorem Nice.f_int (h : Nice f ψ Θ M) : Integrable f unitVol := by
  have := unitVol_isProb
  exact Integrable.of_bound h.meas.aestronglyMeasurable M (ae_of_all _ h.abs_bd)

theorem Nice.prob (h : Nice f ψ Θ M) : IsProbabilityMeasure (densLaw f) := by
  refine ⟨?_⟩
  rw [densLaw, withDensity_apply _ .univ, Measure.restrict_univ]
  change ∫⁻ x, ENNReal.ofReal (f x) ∂unitVol = 1
  rw [← ofReal_integral_eq_lintegral_ofReal h.f_int (ae_of_all _ h.nonneg)]
  have := h.mass
  rw [unit_int] at this
  rw [this, ENNReal.ofReal_one]

/-! ### Two kernels -/

/-- The kernel of the histogram with bins B. -/
def barK (B : Bins) (x t : ℝ) : ℝ :=
  ∑ e ∈ B, (Ico e.1 e.2).indicator (fun _ => (Ico e.1 e.2).indicator (fun _ => (e.2-e.1)⁻¹) t) x

theorem histogram_barK (B : Bins) (X : Fin n → ℝ) (x : ℝ) :
    histogram X B x = (∑ i, barK B x (X i))/n := by
  unfold histogram barK sampleHeight sampleMass
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hx : x ∈ Ico e.1 e.2
  · simp only [indicator_of_mem hx]
    rw [div_div, div_eq_mul_inv, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [indicator_apply, mem_Ico]
    split_ifs
    · rw [mul_inv]; ring
    · simp
  · simp [indicator_of_notMem hx]

theorem barK_meas (B : Bins) : Measurable (Function.uncurry (barK B)) := by
  unfold barK Function.uncurry
  refine Finset.measurable_fun_sum _ fun e _ => ?_
  have h : Measurable ((Ico e.1 e.2 ×ˢ Ico e.1 e.2 : Set (ℝ×ℝ)).indicator fun _ => (e.2-e.1)⁻¹) :=
    measurable_const.indicator (measurableSet_Ico.prod measurableSet_Ico)
  convert h using 2 with p
  simp only [indicator_apply, mem_prod]
  split_ifs <;> simp_all

theorem barK_bd (B : Bins) : ∃ C, ∀ x t, |barK B x t| ≤ C := by
  refine ⟨∑ e ∈ B, |(e.2-e.1)⁻¹|, fun x t => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)⟩
  simp only [indicator_apply]
  split_ifs <;> simp

theorem ref_nonneg (hb : 0 < b) (x t : ℝ) : 0 ≤ refKernel b x t :=
  tsum_nonneg fun m => pairK_nonneg hb x m t

theorem ref_bd (hb : 0 < b) : ∃ C, ∀ x t, |refKernel b x t| ≤ C := by
  have hs := weight_summable hb 0
  simp only [pow_zero, one_mul] at hs
  refine ⟨∑' k, weight b k * 4, fun x t => ?_⟩
  have h1 (k : ℕ) : ‖weight b k * (FrequencyRule.cosB k x * FrequencyRule.cosB k t)‖ ≤ weight b k * 4 := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (weight_pos b k)]
    refine mul_le_mul_of_nonneg_left ?_ (weight_pos b k).le
    calc |FrequencyRule.cosB k x| * |FrequencyRule.cosB k t| ≤ 2 * 2 := by gcongr <;> exact SlopeRule.cosB_abs k _
      _ = 4 := by norm_num
  rw [refKernel_series hb, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded (hs.mul_right 4).hasSum h1

/-- The mean of the kernel estimate. -/
theorem Nice.mean_ref (h : Nice f ψ Θ M) (hb : 0 < b) (x : ℝ) : ∫ t, refKernel b x t ∂densLaw f = sm b f x := by
  rw [h.law, sm, ← ref_smooth hb h.meas h.abs_bd x, unit_int]
  exact integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)

end OracleCount.PilotJump
