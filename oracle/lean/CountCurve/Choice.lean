import CountCurve.Row
import BinNumber.Main

/-! # The perfect correction, and its regret on one sample

The perfect correction adds to the training score of the k-bin fit the mean gap between its test
and its training score. `regret` bounds the loss of the choice against any other number of bins by
the deviations of the gaps from their means. -/

open MeasureTheory Set
set_option linter.unusedSectionVars false
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot

variable {f : ℝ → ℝ} {n : ℕ} {w τ C a : ℝ} {R Z : (Fin n → ℝ) → ℝ}
  {c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ}

/-- The mean gap between the test and the training score of the k-bin fit. The test score of a
histogram g is its loss without the term that does not depend on g, ∫ g² - 2 ∫ g f. -/
def meanGap (f : ℝ → ℝ) (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ) (k : Numbers w) : ℝ :=
  ∫ X, (histLoss f X (cutBins (c k X)) - (∫ x in (0:ℝ)..1, f x^2) -
    score X (cutBins (c k X))) ∂sampleLaw f n

/-- The number of bins K minimises the training score plus the perfect correction. -/
structure PerfectChoice (f : ℝ → ℝ) (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (K : (Fin n → ℝ) → Numbers w) : Prop where
  meas : ∀ k, MeasurableSet {X | K X = k}
  best : ∀ X k, score X (cutBins (c (K X) X)) + meanGap f c (K X) ≤
    score X (cutBins (c k X)) + meanGap f c k

/-- Measurable near-best fits for every number of bins. -/
structure Fits (w τ : ℝ) (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ) : Prop where
  meas : ∀ k, Measurable (c k)
  near : ∀ k X, NearBest w τ X (c k X)

/-- Half of the gap without the common term. -/
def dev (f : ℝ → ℝ) (R : (Fin n → ℝ) → ℝ) (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (k : Numbers w) (X : Fin n → ℝ) : ℝ := gapOf f X (cutBins (c k X))/2 - R X

theorem Fits.loss_meas (hw : 0 < w) (h : H1Density f) (hc : Fits w τ c) (k : Numbers w) :
    Measurable (listLoss f c k) :=
  loss_meas_fixed (ClassRule.h1_cont h) (hc.meas k) fun X => (hc.near k X).wide.cuts hw

theorem Fits.score_meas (hw : 0 < w) (hc : Fits w τ c) (k : Numbers w) :
    Measurable fun X => score X (cutBins (c k X)) := by
  have hj (j) : Measurable fun X => c k X j := (measurable_pi_apply j).comp (hc.meas k)
  simp only [fun X => score_eq ((hc.near k X).wide.cuts hw) X]
  exact (Finset.measurable_sum _ fun j _ =>
    ((mass_meas (hj _) (hj _)).pow_const 2).div ((hj _).sub (hj _))).neg

theorem Control.root {x Z Y e : ℝ} (hC : 0 < C) (he : 0 < e) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (h : x^2 ≤ Z*(C*Y)) : |x| ≤ C/e*Z + e*Y := by
  refine abs_le_of_sq_le_sq (h.trans ?_) (by positivity)
  have : Z*(C*Y) = (C/e*Z)*(e*Y) := by field_simp
  rw [this]
  nlinarith [mul_nonneg (show 0 ≤ C/e*Z by positivity) (show 0 ≤ e*Y by positivity),
    sq_nonneg (C/e*Z), sq_nonneg (e*Y)]

theorem Control.Z_int (H : Control f n w C a R Z) (h : H1Density f) : Integrable Z (sampleLaw f n) := by
  have := sampleLaw_prob h n
  exact ((memLp_two_iff_integrable_sq H.meas.aestronglyMeasurable).mpr H.int).integrable one_le_two

variable (H : Control f n w C a R Z) (h : H1Density f) (hw : 0 < w) (hC : 0 < C)
  (hc : Fits w τ c)
include H h hw hC hc

theorem Control.dev_meas (k : Numbers w) : Measurable (dev f R c k) :=
  ((((hc.loss_meas hw h k).sub_const _).sub (hc.score_meas hw k)).div_const _).sub H.ref_meas

theorem Control.dev_le {e : ℝ} (he : 0 < e) : ∀ᵐ X ∂sampleLaw f n, ∀ k,
    |dev f R c k X| ≤ C/e*Z X + e*(listLoss f c k X + w^2) := by
  filter_upwards [H.all] with X hX k
  refine Control.root hC he (add_nonneg (histLoss_nonneg _ _ _) (sq_nonneg _)) (H.nonneg X) ?_
  exact ((hX k (c k X) τ k.2.1 k.2.2 (hc.near k X)).1).trans_eq (by rw [← mul_add]; rfl)

theorem Control.loss_le : ∀ᵐ X ∂sampleLaw f n, ∀ k,
    listLoss f c k X ≤ C*(τ + Z X + 1/(k:ℝ)^2) := by
  filter_upwards [H.all] with X hX k
  exact (hX k (c k X) τ k.2.1 k.2.2 (hc.near k X)).2.2

theorem Control.loss_int (k : Numbers w) : Integrable (listLoss f c k) (sampleLaw f n) := by
  have := sampleLaw_prob h n
  refine ((((integrable_const τ).add (H.Z_int h)).add (integrable_const (1/(k:ℝ)^2))).const_mul C).mono'
    (hc.loss_meas hw h k).aestronglyMeasurable
    ((H.loss_le h hw hC hc).mono fun X hX => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ listLoss f c k X from histLoss_nonneg _ _ _)]
  exact hX k

theorem Control.dev_int (k : Numbers w) : Integrable (dev f R c k) (sampleLaw f n) := by
  have := sampleLaw_prob h n
  refine (((H.Z_int h).const_mul (C/1)).add
    (((H.loss_int h hw hC hc k).add (integrable_const (w^2))).const_mul 1)).mono'
    (H.dev_meas h hw hC hc k).aestronglyMeasurable
    ((H.dev_le h hw hC hc one_pos).mono fun X hX => ?_)
  exact hX k

theorem Control.meanGap_eq (k : Numbers w) : meanGap f c k =
    2*(∫ X, R X ∂sampleLaw f n) + 2*∫ X, dev f R c k X ∂sampleLaw f n := by
  have e : ∀ X, histLoss f X (cutBins (c k X)) - (∫ x in (0:ℝ)..1, f x^2) -
      score X (cutBins (c k X)) = 2*R X + 2*dev f R c k X := fun X => by
    unfold dev gapOf; ring
  rw [meanGap]
  simp_rw [e]
  rw [integral_add (H.ref_int.const_mul 2) ((H.dev_int h hw hC hc k).const_mul 2),
    integral_const_mul, integral_const_mul]

/-- The loss of the choice against the loss at any other number of bins, on every sample. -/
theorem Control.regret {K : (Fin n → ℝ) → Numbers w} (hK : PerfectChoice f c K)
    (X : Fin n → ℝ) (o : Numbers w) :
    listLoss f c (K X) X - listLoss f c o X ≤
      2*(dev f R c (K X) X - ∫ Y, dev f R c (K X) Y ∂sampleLaw f n) -
      2*(dev f R c o X - ∫ Y, dev f R c o Y ∂sampleLaw f n) := by
  have h1 := hK.best X o
  rw [H.meanGap_eq h hw hC hc, H.meanGap_eq h hw hC hc] at h1
  unfold dev gapOf listLoss at *
  linarith

/-- The mean of a deviation, against the loss on the sample at hand. -/
theorem Control.mean_dev (ha : 0 < a) {e : ℝ} (he : 0 < e) :
    ∀ᵐ X ∂sampleLaw f n, ∀ k, |∫ Y, dev f R c k Y ∂sampleLaw f n| ≤
      (C/e + e*C)*(∫ Y, Z Y ∂sampleLaw f n) + e*(C*τ + C/a*listLoss f c k X + w^2) := by
  have := sampleLaw_prob h n
  have hd : ∀ k, |∫ Y, dev f R c k Y ∂sampleLaw f n| ≤
      C/e*(∫ Y, Z Y ∂sampleLaw f n) +
        e*(C*(τ + (∫ Y, Z Y ∂sampleLaw f n) + 1/(k:ℝ)^2) + w^2) := by
    intro k
    have hi := H.loss_int h hw hC hc k
    have hZ := H.Z_int h
    have i3 : Integrable (fun Y => C/e*Z Y) (sampleLaw f n) := hZ.const_mul _
    have i4 : Integrable (fun Y => e*(listLoss f c k Y + w^2)) (sampleLaw f n) :=
      (hi.add (integrable_const _)).const_mul _
    have h1 : |∫ Y, dev f R c k Y ∂sampleLaw f n| ≤
        ∫ Y, (C/e*Z Y + e*(listLoss f c k Y + w^2)) ∂sampleLaw f n :=
      (abs_integral_le_integral_abs).trans (integral_mono_ae (H.dev_int h hw hC hc k).abs
        (i3.add i4)
        ((H.dev_le h hw hC hc he).mono fun Y hY => hY k))
    rw [integral_add i3 i4,
      integral_const_mul, integral_const_mul, integral_add hi (integrable_const _)] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    have h2 : ∫ Y, listLoss f c k Y ∂sampleLaw f n ≤
        C*(τ + (∫ Y, Z Y ∂sampleLaw f n) + 1/(k:ℝ)^2) := by
      have i5 : Integrable (fun Y => τ + Z Y) (sampleLaw f n) := (integrable_const τ).add hZ
      have i6 : Integrable (fun Y => C*(τ + Z Y + 1/(k:ℝ)^2)) (sampleLaw f n) :=
        (i5.add (integrable_const _)).const_mul C
      refine (integral_mono_ae hi i6
        ((H.loss_le h hw hC hc).mono fun Y hY => hY k)).trans_eq ?_
      rw [integral_const_mul, integral_add i5 (integrable_const _),
        integral_add (integrable_const τ) hZ]
      simp
    refine h1.trans ?_
    gcongr
  filter_upwards [H.all] with X hX k
  refine (hd k).trans ?_
  have h3 := (hX k (c k X) τ k.2.1 k.2.2 (hc.near k X)).2.1
  have h4 : C*(1/(k:ℝ)^2) ≤ C/a*listLoss f c k X := by
    have : 1/(k:ℝ)^2 ≤ listLoss f c k X/a := by
      rw [le_div_iff₀ ha]; exact (le_of_eq (by ring)).trans h3
    calc _ ≤ C*(listLoss f c k X/a) := by gcongr
      _ = _ := by ring
  nlinarith

end OracleCount.CountCurve
