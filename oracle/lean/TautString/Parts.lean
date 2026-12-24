module

public import TautString.Tube
public import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts

/-! # Integration by parts against a function of bounded variation

For g of bounded variation let μ be its Stieltjes measure. The integral of g against a linear piece
of the string, and the one-sided limits of g, are written as integrals over (0,1) against μ. -/

open MeasureTheory Set Filter
open scoped Topology
open VectorMeasure
noncomputable section
@[expose] public section
namespace OracleCount.TautString

variable {g : ℝ → ℝ} {a b x y c : ℝ}

/-- The length of [a,b] to the left of x. -/
def ramp (a b x : ℝ) : ℝ := max 0 (min (b-a) (x-a))

theorem ramp_mono (a b : ℝ) : Monotone (ramp a b) := fun x y h => by unfold ramp; gcongr

theorem ramp_cont (a b : ℝ) : Continuous (ramp a b) := by unfold ramp; fun_prop

theorem ramp_mem (hab : a ≤ b) (x : ℝ) : ramp a b x ∈ Icc 0 (b-a) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem ramp_bv (hab : a ≤ b) : BoundedVariationOn (ramp a b) univ :=
  ((ramp_mono a b).monotoneOn _).boundedVariationOn (C := b-a) fun x _ =>
    abs_le.mpr ⟨by linarith [(ramp_mem hab x).1], (ramp_mem hab x).2⟩

theorem lim_ramp (a b x : ℝ) : (ramp a b).leftLim x = ramp a b x ∧ (ramp a b).rightLim x = ramp a b x :=
  ⟨(ramp_cont a b).continuousWithinAt.leftLim_eq, (ramp_cont a b).continuousWithinAt.rightLim_eq⟩

theorem ramp_sub (hab : a ≤ b) (hxy : x ≤ y) :
    ramp a b y - ramp a b x = max (min y b - max x a) 0 := by
  unfold ramp; grind

theorem ramp_measure (hab : a ≤ b) : (ramp_bv hab).vectorMeasure =
    (volume.restrict (Ioc a b)).toSignedMeasure := by
  refine VectorMeasure.ext_of_Icc _ _ fun u v huv => ?_
  rw [BoundedVariationOn.vectorMeasure_Icc _ huv, (lim_ramp _ _ _).1, (lim_ramp _ _ _).2,
    Measure.toSignedMeasure_apply_measurable measurableSet_Icc, measureReal_restrict_apply measurableSet_Icc,
    measureReal_congr (show Icc u v ∩ Ioc a b =ᵐ[volume] Ioc u v ∩ Ioc a b from
      (Ioc_ae_eq_Icc.symm).inter (EventuallyEqSet.refl _ _)), Ioc_inter_Ioc, Real.volume_real_Ioc]
  exact ramp_sub hab huv

/-- g equals its right limit almost everywhere. -/
theorem rightLim_ae (hg : BoundedVariationOn g univ) : ∀ᵐ x, g.rightLim x = g x := by
  filter_upwards [hg.locallyBoundedVariationOn.ae_differentiableAt] with x hx
  exact hx.continuousAt.continuousWithinAt.rightLim_eq

/-- The integral of g over a bin. -/
theorem integral_bin (hg : BoundedVariationOn g univ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x in a..b, g x = (b-a) * g.leftLim 1 - ∫ᵛ x in Ioo 0 1, ramp a b x ∂•hg.vectorMeasure := by
  have h1 := (ramp_bv hab).setIntegral_Ioo_leftLim_smul_vectorMeasure_eq_sub hg (zero_lt_one' ℝ)
  simp only [fun x => (lim_ramp a b x).1, fun x => (lim_ramp a b x).2] at h1
  have h2 : ramp a b 0 = 0 := by unfold ramp; grind
  have h3 : ramp a b 1 = b - a := by unfold ramp; grind
  have h4 : ∫ᵛ x in Ioo 0 1, g.rightLim x ∂<• (ramp_bv hab).vectorMeasure = ∫ x in a..b, g x := by
    rw [ramp_measure hab, VectorMeasure.setIntegral_toSignedMeasure measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, intervalIntegral.integral_of_le hab,
      setIntegral_congr_ae (g := g) (by measurability)
        ((rightLim_ae hg).mono fun x h _ => h)]
    refine setIntegral_congr_set ?_
    refine (Ioo_ae_eq_Ioc.inter (EventuallyEqSet.refl _ _)).trans ?_
    rw [inter_eq_right.mpr (Ioc_subset_Ioc ha hb)]
  rw [h1, h2, h3, h4]; simp

theorem leftLim_parts (hg : BoundedVariationOn g univ) (hc : c ∈ Ioo (0:ℝ) 1) :
    g.leftLim c = g.leftLim 1 -
      ∫ᵛ x in Ioo 0 1, (Ico c 1).indicator (fun _ => (1:ℝ)) x ∂•hg.vectorMeasure := by
  rw [VectorMeasure.setIntegral_indicator measurableSet_Ioo measurableSet_Ico,
    VectorMeasure.setIntegral_const, inter_eq_right.mpr (Ico_subset_Ioo_left hc.1),
    hg.vectorMeasure_Ico hc.2.le]
  simp

theorem rightLim_parts (hg : BoundedVariationOn g univ) (hc : c ∈ Ioo (0:ℝ) 1) :
    g.rightLim c = g.leftLim 1 -
      ∫ᵛ x in Ioo 0 1, (Ioo c 1).indicator (fun _ => (1:ℝ)) x ∂•hg.vectorMeasure := by
  rw [VectorMeasure.setIntegral_indicator measurableSet_Ioo measurableSet_Ioo,
    VectorMeasure.setIntegral_const, inter_eq_right.mpr (Ioo_subset_Ioo_left hc.1.le),
    hg.vectorMeasure_Ioo hc.2]
  simp

/-- A bound for integrals against μ by the variation. -/
theorem norm_stieltjes_le (hg : BoundedVariationOn g univ) {φ : ℝ → ℝ} {C : ℝ}
    (hφ : ∀ x ∈ Ioo (0:ℝ) 1, |φ x| ≤ C) (hC : 0 ≤ C) :
    |∫ᵛ x in Ioo 0 1, φ x ∂•hg.vectorMeasure| ≤ C * (eVariationOn g (Ioo 0 1)).toReal := by
  have h1 := VectorMeasure.norm_setIntegral_le_of_norm_le_const (μ := hg.vectorMeasure)
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (s := Ioo (0:ℝ) 1) (f := φ) hφ
  refine h1.trans ?_
  have h2 : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  have h3 : hg.vectorMeasure.variation.real (Ioo 0 1) ≤ (eVariationOn g (Ioo 0 1)).toReal :=
    ENNReal.toReal_mono (hg.mono (subset_univ _)) hg.variation_vectorMeasure_Ioo_le
  calc _ ≤ C * 1 * (eVariationOn g (Ioo 0 1)).toReal := by gcongr
    _ = _ := by rw [mul_one]

end OracleCount.TautString
