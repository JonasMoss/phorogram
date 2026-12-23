module

public import GeneralPilot.Basic
public import GeneralPilot.LossExpand

/-! # Risk of a linear estimate, and the errors of its loss and score

The general statements of `LossExpand` for a density in H¹[0,1] and a kernel with
`GoodKernel A D K`. `linPilot_risk` is the risk formula, `linPilot_risk_le` the upper bound.
`linPilot_error` bounds the second moments of loss and shifted score around the risk. -/

open MeasureTheory Set ProbabilityTheory
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot

variable {f : ℝ → ℝ} {A D : ℝ} {K : ℝ → ℝ → ℝ} {n : ℕ}

theorem unitVol_isProb : IsProbabilityMeasure unitVol :=
  ⟨by simp [unitVol, Real.volume_Ioc]⟩

theorem unit_int (g : ℝ → ℝ) : ∫ x in (0:ℝ)..1, g x = ∫ x, g x ∂unitVol :=
  intervalIntegral.integral_of_le zero_le_one

theorem unit_ae : ∀ᵐ x ∂unitVol, x ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc

theorem ext_ae (f : ℝ → ℝ) : ∀ᵐ x ∂unitVol, ext f x = f x :=
  unit_ae.mono fun _ hx => ext_eq (Ioc_subset_Icc_self hx)

/-- The sup norm of the density. -/
theorem density_bound (h : H1Density f) : ∃ F : ℝ, ∀ x, ext f x ≤ F := by
  obtain ⟨F, hF⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image h.dens.cont.continuousOn
  refine ⟨F, fun x => ?_⟩
  have h1 : ext f x = ext f (max 0 (min x 1)) := (ext_eq (clip_mem x)).symm
  rw [h1]
  exact hF ⟨_, clip_mem x, rfl⟩

theorem kerOp_ext (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    kerOp K f x = ∫ t, K x t * ext f t ∂unitVol := by
  rw [kerOp, unit_int]
  exact integral_congr_ae ((ext_ae f).mono fun t ht => by simp only [ht])

theorem sqDist_unit (g f : ℝ → ℝ) : sqDist g f = ∫ x, (g x - ext f x) ^ 2 ∂unitVol := by
  rw [sqDist_eq]
  exact integral_congr_ae ((ext_ae f).mono fun t ht => by simp only [ht])

theorem sq_ext (f : ℝ → ℝ) : ∫ x in (0:ℝ)..1, f x ^ 2 = ∫ x, ext f x ^ 2 ∂unitVol := by
  rw [unit_int]
  exact integral_congr_ae ((ext_ae f).mono fun t ht => by simp only [ht])

/-- A good kernel satisfies the assumptions of the general setting. -/
theorem GoodKernel.data (hK : GoodKernel A D K) (h : H1Density f) {F : ℝ}
    (hF : ∀ x, ext f x ≤ F) : KerData unitVol (densLaw f) (ext f) F A D K := by
  have := unitVol_isProb
  have hφ : MemLp (ext f) 2 unitVol :=
    MemLp.of_bound h.dens.cont.aestronglyMeasurable F (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (h.dens.nonneg x)]; exact hF x)
  refine ⟨h.dens.cont.measurable, h.dens.nonneg, hF, h.law_ext.symm, ?_, hK.meas, ?_,
    fun u hu => ?_, unit_ae.mono fun t ht => hK.col_memLp t ht,
    unit_ae.mono fun t ht => by simpa only [unit_int] using hK.col t ht⟩
  · have h1 := hK.adj (fun _ => 1) (memLp_const 1)
    have h2 : 0 ≤ ∫ x in (0:ℝ)..1, kerOp (fun s t => K t s) (fun _ => 1) x ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
    simp only [one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1
    linarith
  · simpa only [unit_int, kerOp] using hK.op (ext f) hφ
  · simpa only [unit_int, kerOp] using hK.adj u hu

/-- The mean of the estimate is the operator applied to the density. -/
theorem kerOp_cen (hK : GoodKernel A D K) (h : H1Density f) : kerOp K f = cen (densLaw f) K := by
  have := unitVol_isProb
  have := h.prob
  obtain ⟨F, hF⟩ := density_bound h
  funext x
  rw [kerOp_ext, cen, (hK.data h hF).integral_law]

theorem sqDist_loss (f : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (X : Fin n → ℝ) :
    sqDist (linPilot K X) f = genLoss unitVol (ext f) K X := sqDist_unit _ _

theorem genRisk_eq (hK : GoodKernel A D K) (h : H1Density f) :
    genRisk unitVol (densLaw f) (ext f) K n =
      sqDist (kerOp K f) f + colVar unitVol (densLaw f) K / n := by
  rw [genRisk, kerOp_cen hK h, sqDist_unit]

/-- **The risk formula.** Squared bias plus the variance of one centered column over n. -/
theorem linPilot_risk (h : H1Density f) (hK : GoodKernel A D K) (hn : 0 < n) :
    Integrable (fun X => sqDist (linPilot K X) f) (sampleLaw f n) ∧
      ∫ X, sqDist (linPilot K X) f ∂sampleLaw f n =
        sqDist (kerOp K f) f + colVar unitVol (densLaw f) K / n := by
  have := unitVol_isProb
  have := h.prob
  obtain ⟨F, hF⟩ := density_bound h
  rw [← genRisk_eq hK h]
  simp only [sqDist_loss]
  exact (hK.data h hF).loss_risk hn

/-- The risk is at most squared bias plus D/n. -/
theorem linPilot_risk_le (h : H1Density f) (hK : GoodKernel A D K) (hn : 0 < n) :
    Integrable (fun X => sqDist (linPilot K X) f) (sampleLaw f n) ∧
      ∫ X, sqDist (linPilot K X) f ∂sampleLaw f n ≤ sqDist (kerOp K f) f + D / n := by
  have := unitVol_isProb
  have := h.prob
  obtain ⟨F, hF⟩ := density_bound h
  obtain ⟨h1, h2⟩ := linPilot_risk h hK hn
  refine ⟨h1, h2.trans_le ?_⟩
  have := (hK.data h hF).colVar_le
  gcongr

/-- The score, shifted by terms that are the same for every kernel. -/
def shiftScore (f : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (X : Fin n → ℝ) : ℝ :=
  cvScore K X + (∫ x in (0:ℝ)..1, f x ^ 2) +
    2 * ((∑ i, f (X i)) / n - ∫ x in (0:ℝ)..1, f x ^ 2)

theorem shiftScore_ae (h : H1Density f) (hK : GoodKernel A D K) :
    ∀ᵐ X ∂sampleLaw f n, shiftScore f K X = genScore unitVol (densLaw f) (ext f) K X := by
  have := unitVol_isProb
  have := h.prob
  obtain ⟨F, hF⟩ := density_bound h
  have hd := hK.data h hF
  filter_upwards [KerData.sample_ae (hd.law_ac (ext_ae f))] with X hX
  have h1 : ∫ x, ext f x ∂densLaw f = ∫ x, ext f x ^ 2 ∂unitVol := by
    rw [hd.integral_law]; simp only [sq]
  rw [shiftScore, genScore, cvScore, devMean, h1, sq_ext f, unit_int, pairMean]
  simp only [hX]
  simp only [linPilot]
  ring

/-- **Second moments of the errors.** The constant depends on f, A and D₀ only. -/
theorem linPilot_error (h : H1Density f) (A D₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ (D : ℝ) (K : ℝ → ℝ → ℝ), D ≤ D₀ * n → GoodKernel A D K →
    ∀ M : ℝ, M = ∫ X, sqDist (linPilot K X) f ∂sampleLaw f n →
      Integrable (fun X => (shiftScore f K X - M) ^ 2 + (sqDist (linPilot K X) f - M) ^ 2)
        (sampleLaw f n) ∧
      ∫ X, ((shiftScore f K X - M) ^ 2 + (sqDist (linPilot K X) f - M) ^ 2) ∂sampleLaw f n ≤
        C * M / n := by
  have := unitVol_isProb
  have := h.prob
  obtain ⟨F, hF⟩ := density_bound h
  set E := KerData.errConst F A D₀ (∫ x, ext f x ^ 2 ∂unitVol)
  refine ⟨|E| + 1, by positivity, fun n hn D K hD hK M hM => ?_⟩
  have hd := hK.data h hF
  have hM' : M = genRisk unitVol (densLaw f) (ext f) K n := by
    rw [hM, (linPilot_risk h hK (by omega)).2, genRisk_eq hK h]
  obtain ⟨h1, h2⟩ := hd.error_sq_le hn hD
  have he : (fun X => (shiftScore f K X - M) ^ 2 + (sqDist (linPilot K X) f - M) ^ 2)
      =ᵐ[sampleLaw f n] fun X =>
        (genScore unitVol (densLaw f) (ext f) K X - genRisk unitVol (densLaw f) (ext f) K n) ^ 2 +
        (genLoss unitVol (ext f) K X - genRisk unitVol (densLaw f) (ext f) K n) ^ 2 := by
    filter_upwards [shiftScore_ae h hK] with X hX
    rw [hX, sqDist_loss, hM']
  refine ⟨h1.congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  refine h2.trans ?_
  have hR : 0 ≤ genRisk unitVol (densLaw f) (ext f) K n := KerData.genRisk_nonneg n
  rw [hM']
  have : E ≤ |E| + 1 := by linarith [le_abs_self E]
  gcongr

end OracleCount.GeneralPilot
