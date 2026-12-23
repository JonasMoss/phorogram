module

public import GeneralPilot.Basic
public import H1Counts.Upper
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Comparison with the oracle at one sample

A histogram fitted to a pilot g is compared with the best histogram for f at the same sample.
The excess loss is controlled by the pilot error and the tolerance. The oracle loss itself is
measurable and has risk of order n^{-2/3}. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot
variable {n : ℕ} {X : Fin n → ℝ} {B : Bins} {f g : ℝ → ℝ} {τ : ℝ}

instance : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance

/-! ### The L² geometry -/

/-- The error that a fit pays for a pilot at squared distance d and a tolerance τ. -/
def pilotErr (g f : ℝ → ℝ) (τ : ℝ) : ℝ := 2 * sqDist g f + τ / 2

theorem pilotErr_nonneg (g f : ℝ → ℝ) (hτ : 0 ≤ τ) : 0 ≤ pilotErr g f τ := by
  have := sqDist_nonneg g f
  unfold pilotErr; positivity

theorem histLoss_eq_sqDist (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) :
    histLoss f X B = sqDist (histogram X B) f := rfl

theorem histogram_meas (X : Fin n → ℝ) (B : Bins) : Measurable (histogram X B) := by
  unfold histogram
  exact Finset.measurable_sum _ fun e _ => measurable_const.indicator measurableSet_Ico

theorem histogram_memLp (X : Fin n → ℝ) (B : Bins) : MemLp (histogram X B) 2 unitVol := by
  unfold histogram
  refine memLp_finsetSum _ fun e _ => ?_
  have hm : MeasurableSet (Ico e.1 e.2) := measurableSet_Ico
  exact memLp_indicator_const 2 hm.nullMeasurableSet _ (Or.inr (measure_ne_top _ _))

/-- The square root of the squared distance is the distance in L². -/
theorem sqrt_sqDist {u v : ℝ → ℝ} (hu : MemLp u 2 unitVol) (hv : MemLp v 2 unitVol) :
    √(sqDist u v) = ‖hu.toLp u - hv.toLp v‖ := by
  rw [← MemLp.toLp_sub, ← Real.sqrt_sq (norm_nonneg ((hu.sub hv).toLp _)),
    ← real_inner_self_eq_norm_sq, L2.inner_def, sqDist_eq]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(hu.sub hv).coeFn_toLp] with x hx
  rw [hx]; simp [pow_two]

theorem sqrt_sqDist_tri {u v w : ℝ → ℝ} (hu : MemLp u 2 unitVol) (hv : MemLp v 2 unitVol)
    (hw : MemLp w 2 unitVol) : √(sqDist u w) ≤ √(sqDist u v) + √(sqDist v w) := by
  rw [sqrt_sqDist hu hv, sqrt_sqDist hu hw, sqrt_sqDist hv hw]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem sqDist_comm (u v : ℝ → ℝ) : sqDist u v = sqDist v u := by
  unfold sqDist; congr 1; ext x; ring

/-- **Attainment.** A near fit to g is almost as close to f as the best histogram. -/
theorem PilotNear.attain (h : PilotNear g X B τ) (hτ : 0 ≤ τ) (hf : MemLp f 2 unitVol)
    (hg : MemLp g 2 unitVol) :
    √(histLoss f X B) ≤ √(oracleLoss f X) + 2 * √(sqDist g f) + √τ := by
  have hstep (C : Bins) (hC : FreePartition C) :
      √(histLoss f X B) - (2 * √(sqDist g f) + √τ) ≤ √(histLoss f X C) := by
    have h0 : √(histLoss g X B) ≤ √(histLoss g X C) + √τ := by
      refine (Real.sqrt_le_sqrt (h.2 C hC)).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
      nlinarith [Real.sq_sqrt (histLoss_nonneg g X C), Real.sq_sqrt hτ,
        mul_nonneg (Real.sqrt_nonneg (histLoss g X C)) (Real.sqrt_nonneg τ)]
    simp only [histLoss_eq_sqDist] at h0 ⊢
    have h1 := sqrt_sqDist_tri (histogram_memLp X B) hg hf
    have h2 := sqrt_sqDist_tri (histogram_memLp X C) hf hg
    rw [sqDist_comm f g] at h2
    linarith
  have : Nonempty {C : Bins // FreePartition C} := ⟨⟨B, h.1⟩⟩
  have hfin : √(histLoss f X B) - (2 * √(sqDist g f) + √τ) ≤ √(oracleLoss f X) := by
    rcases le_or_gt (√(histLoss f X B) - (2 * √(sqDist g f) + √τ)) 0 with h0 | h0
    · exact h0.trans (Real.sqrt_nonneg _)
    · refine Real.le_sqrt_of_sq_le (le_ciInf fun C => ?_)
      rw [← Real.sq_sqrt (histLoss_nonneg f X C)]
      exact pow_le_pow_left₀ h0.le (hstep C C.2) 2
  linarith

/-- The same with the two errors in one term. -/
theorem PilotNear.attain_err (h : PilotNear g X B τ) (hτ : 0 ≤ τ) (hf : MemLp f 2 unitVol)
    (hg : MemLp g 2 unitVol) :
    √(histLoss f X B) ≤ √(oracleLoss f X) + 2 * √(pilotErr g f τ) := by
  have h1 := Real.sq_sqrt (sqDist_nonneg g f)
  have h2 := Real.sq_sqrt hτ
  have : √(sqDist g f) + √τ / 2 ≤ √(pilotErr g f τ) := by
    refine Real.le_sqrt_of_sq_le ?_
    unfold pilotErr
    nlinarith [sq_nonneg (√(sqDist g f) - √τ / 2)]
  linarith [h.attain hτ hf hg]

/-- From distances to losses, with a free weight η. -/
theorem gap_le {s o e η : ℝ} (hs : 0 ≤ s) (ho : 0 ≤ o) (he : 0 ≤ e) (hη : 0 < η)
    (h : √s ≤ √o + 2 * √e) : s - o ≤ 2 * η * o + (2 / η + 4) * e := by
  have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  have h2 : 0 ≤ 2 / η * (η * √o - √e) ^ 2 := by positivity
  have h3 : 2 / η * (η * √o - √e) ^ 2 =
      2 * η * √o ^ 2 + 2 / η * √e ^ 2 - 4 * (√o * √e) := by field_simp; ring
  have h4 : (√o + 2 * √e) ^ 2 = √o ^ 2 + 4 * (√o * √e) + 4 * √e ^ 2 := by ring
  rw [h3] at h2
  rw [h4] at h1
  rw [Real.sq_sqrt ho, Real.sq_sqrt he] at h1 h2
  rw [Real.sq_sqrt hs] at h1
  linarith

/-- The excess loss of a near fit, with a free weight η. -/
theorem PilotNear.excess (h : PilotNear g X B τ) (hτ : 0 ≤ τ) (hf : MemLp f 2 unitVol)
    (hg : MemLp g 2 unitVol) {η : ℝ} (hη : 0 < η) :
    histLoss f X B - oracleLoss f X ≤
      2 * η * oracleLoss f X + (2 / η + 4) * (2 * sqDist g f + τ / 2) :=
  gap_le (histLoss_nonneg _ _ _) (oracleLoss_nonneg _ _) (pilotErr_nonneg g f hτ) hη
    (h.attain_err hτ hf hg)

/-- The loss of a near fit is at most twice the oracle loss, up to the pilot error. -/
theorem PilotNear.loss_le (h : PilotNear g X B τ) (hτ : 0 ≤ τ) (hf : MemLp f 2 unitVol)
    (hg : MemLp g 2 unitVol) :
    histLoss f X B ≤ 2 * oracleLoss f X + 8 * (2 * sqDist g f + τ / 2) := by
  have := h.excess hτ hf hg (η := 1 / 2) (by norm_num)
  norm_num at this ⊢
  linarith

/-! ### The oracle loss of an H¹ density -/

theorem h1_memLp (h : H1Density f) : MemLp f 2 unitVol := by
  have hc : ContinuousOn (fun x => f x) (Icc 0 1) := by
    have := h.ac.continuousOn; rwa [uIcc_of_le zero_le_one] at this
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine MemLp.of_bound ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hM x (Ioc_subset_Icc_self hx)

theorem histLoss_ext (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) :
    histLoss (ext f) X B = histLoss f X B := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  simp only [ext_eq hx]

theorem measurable_infLoss (hf : Continuous f) (n : ℕ) : Measurable (infLoss (n := n) f) := by
  refine measurable_of_Iio fun v => ?_
  have h : infLoss (n := n) f ⁻¹' Iio v = ⋃ i : GridCandidate, {X | lossOf f X i.2.val < v} := by
    ext X
    simp only [mem_preimage, mem_Iio, infLoss_lt_iff hf, mem_iUnion, mem_ofPred_eq]
  rw [h]
  exact MeasurableSet.iUnion fun i => measurableSet_lt
    (measurable_lossOf (mem_gridPartitions.mp i.2.property) hf n) measurable_const

theorem measurable_oracleLoss (h : H1Density f) (n : ℕ) :
    Measurable (oracleLoss (n := n) f) := by
  rw [funext (oracleLoss_eq (n := n) h)]
  exact measurable_infLoss h.dens.cont n

/-- **The oracle risk is of order n^{-2/3}.** Equal bins already achieve this. -/
theorem oracle_risk (h : H1Density f) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    Integrable (oracleLoss f) (sampleLaw f n) ∧
      (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂sampleLaw f n ≤ C := by
  let G := ∫ x in (0:ℝ)..1, (Ioc (0:ℝ) 1).indicator (deriv f) x ^ 2
  have hG : 0 ≤ G := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  refine ⟨G + 2, by positivity, fun n hn1 => ?_⟩
  obtain ⟨hT0, hn, he⟩ := cube_scale n
  have hT : 1 ≤ (n:ℝ)^(1/3:ℝ) := Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
  have hc := h.dens.cheap hT hn
  rw [h.law_ext] at hc
  obtain ⟨D, hDi, hDe, hDc⟩ := hc
  rw [← he]
  set T := (n:ℝ)^(1/3:ℝ)
  have hTp : 0 < T := by linarith
  have hnp : (0:ℝ) < n := by rw [hn]; positivity
  have hle (X : Fin n → ℝ) : (n:ℝ) * oracleLoss f X ≤ D X := by
    obtain ⟨C, hC, hl⟩ := hDc X
    refine (mul_le_mul_of_nonneg_left ?_ hnp.le).trans hl
    rw [← hC.histLoss_cont X h.dens.cont, histLoss_ext]
    exact oracleLoss_le f X hC
  have hi : Integrable (fun X => (n:ℝ) * oracleLoss f X) (sampleLaw f n) := by
    refine hDi.mono' ((measurable_oracleLoss h n).const_mul _).aestronglyMeasurable
      (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg hnp.le (oracleLoss_nonneg f X))]; exact hle X
  have hi' : Integrable (oracleLoss f) (sampleLaw f n) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hnp.ne') _).mp hi
  refine ⟨hi', ?_⟩
  have h1 := (integral_mono hi hDi hle).trans hDe
  rw [integral_const_mul, hn] at h1
  refine le_of_mul_le_mul_left ?_ hTp
  change _ ≤ T * (G + 2)
  change _ ≤ (G + 2) * T at h1
  linarith

end OracleCount.GeneralPilot
