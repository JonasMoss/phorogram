import Survey.Basic
import JumpRisk.Main
import JumpRisk.LineMain
import KernelCv.Kernels
import HalfRisk.Rule

/-! # Jumps, the half-line and the line

The limit C ∫ (f|f'|)^(2/3) of the least loss also holds for densities with jumps, and for densities on [0,∞) and
on ℝ. For [0,1] with f in H¹ see `Survey/Oracle.lean` and `Survey/OneRule.lean`.

* `jumps`: densities of bounded variation on [0,1], and one rule for all of them.
* `unbounded`: the same for the domains [0,∞) and ℝ, for densities of bounded variation and in H¹. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey
variable {n : ℕ} {f : ℝ → ℝ} {D : Set ℝ}

/-- f is a density on D. -/
structure DensityOn (D : Set ℝ) (f : ℝ → ℝ) : Prop where
  nonneg : ∀ x ∈ D, 0 ≤ f x
  mass : ∫ x in D, f x = 1

/-- The integral in the limit is finite. -/
theorem integrable_jumps (h : DensityOn (Icc 0 1) f) (hv : BoundedVariationOn f (Icc 0 1)) :
    IntegrableOn (fun x => (f x * |deriv f x|)^(2/3:ℝ)) (Icc 0 1) := by
  have hi : IntegrableOn f (Icc 0 1) := .of_integral_ne_zero (by rw [h.mass]; exact one_ne_zero)
  have hd : IntegrableOn (deriv f) (Icc 0 1) := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      (BoundedVariationOn.intervalIntegrable_deriv ?_)
    rwa [uIcc_of_le zero_le_one]
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  let M := f 0 + (eVariationOn f (Icc 0 1)).toReal
  have hM x (hx : x ∈ Icc (0:ℝ) 1) : f x ≤ M := by
    have := (le_abs_self _).trans (Real.dist_eq _ _ ▸ hv.dist_le hx h0)
    linarith
  refine ((integrable_const 1).add (hd.abs.const_mul M)).mono'
    ((hi.aestronglyMeasurable.mul hd.abs.aestronglyMeasurable).aemeasurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have h1 := mul_nonneg (h.nonneg x hx) (abs_nonneg (deriv f x))
  have h2 := mul_le_mul_of_nonneg_right (hM x hx) (abs_nonneg (deriv f x))
  rw [Real.norm_of_nonneg (by positivity)]
  change _ ≤ 1 + M * |deriv f x|
  rcases le_total (f x * |deriv f x|) 1 with h3 | h3
  · linarith [Real.rpow_le_one h1 h3 (show (0:ℝ) ≤ 2/3 by norm_num)]
  · have := Real.rpow_le_rpow_of_exponent_le h3 (show (2/3:ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at this
    linarith

/-- **Jumps cost nothing to first order.** For every density of bounded variation on [0,1] the oracle has the risk
C n^(-2/3) ∫ (f|f'|)^(2/3), where f' is the derivative almost everywhere. One rule, computed from the sample alone,
has the same risk for all of them. The integral is finite. -/
theorem jumps : (∀ f, DensityOn (Icc 0 1) f → BoundedVariationOn f (Icc 0 1) →
      IntegrableOn (fun x => (f x * |deriv f x|)^(2/3:ℝ)) (Icc 0 1) ∧
        HasRisk f (fun _ => oracle f) (C * J f)) ∧
    ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ ∀ f, DensityOn (Icc 0 1) f → BoundedVariationOn f (Icc 0 1) →
      HasRisk f (fun n X => loss f (hist X (B n X))) (C * J f) := by
  have hb {f} (h : DensityOn (Icc 0 1) f) (hv : BoundedVariationOn f (Icc 0 1)) :
      OracleCount.JumpRisk.BVDensity f :=
    ⟨hv, h.nonneg, by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]; exact h.mass⟩
  refine ⟨fun f h hv => ?_, ?_⟩
  · refine ⟨integrable_jumps h hv, hasRisk_iff.mpr ⟨?_, ?_⟩⟩
    · rw [← funext (samples_eq f)]
      exact .of_forall fun n => by
        have := (hb h hv).integrable_oracleLoss n
        rw [← samples_eq] at this
        exact this.congr (ae_of_all _ fun X => (oracle_eq f X).symm)
    · simp only [oracle_eq]; exact OracleCount.JumpRisk.oracleLimit f (hb h hv)
  · obtain ⟨B, h1, h2, h3⟩ := OracleCount.JumpRisk.oneRule
    refine ⟨B, isRule_iff.mpr ⟨h2, h1⟩, fun f h hv => ?_⟩
    simp only [loss_hist]
    exact hasRisk_iff.mpr (h3 f (hb h hv))

/-! ## Unbounded domains -/

/-- A fit on D: finitely many disjoint finite bins in D that contain all observations. Outside the bins the
histogram is zero. -/
structure FitOn (D : Set ℝ) (X : Sample n) (B : Bins) : Prop where
  proper : ∀ e ∈ B, e.1 < e.2
  disjoint : ∀ e ∈ B, ∀ g ∈ B, e = g ∨ e.2 ≤ g.1 ∨ g.2 ≤ e.1
  covers : ∀ i, ∃ e ∈ B, X i ∈ Ico e.1 e.2
  inside : ∀ e ∈ B, e.1 ∈ D

/-- The loss on D, and the least loss of a fit on D. -/
def lossOn (D : Set ℝ) (f h : ℝ → ℝ) : ℝ := ∫ x in D, (h x - f x)^2
def oracleOn (D : Set ℝ) (f : ℝ → ℝ) (X : Sample n) : ℝ := ⨅ B : {B // FitOn D X B}, lossOn D f (hist X B)

/-- The law of n independent observations with density f on D, and the integral in the limit. -/
def samplesOn (D : Set ℝ) (f : ℝ → ℝ) (n : ℕ) : Measure (Sample n) := Measure.pi fun _ => law D f
def JOn (D : Set ℝ) (f : ℝ → ℝ) : ℝ := ∫ x in D, (f x * |deriv f x|)^(2/3:ℝ)

/-- The mean of L is a n^(-2/3) to first order, for observations on D. -/
def HasRiskOn (D : Set ℝ) (f : ℝ → ℝ) (L : ∀ n, Sample n → ℝ) (a : ℝ) : Prop :=
  (∀ᶠ n in atTop, Integrable (L n) (samplesOn D f n)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, L n X ∂samplesOn D f n) atTop (𝓝 a)

/-- Two classes of functions on D: bounded variation, and H¹. -/
inductive Class | variation | sobolev

def Class.On : Class → Set ℝ → (ℝ → ℝ) → Prop
  | .variation, D, f => BoundedVariationOn f D
  | .sobolev, D, f => (∀ a ∈ D, ∀ b ∈ D, AbsolutelyContinuousOnInterval f a b) ∧
      IntegrableOn (fun x => f x^2) D ∧ IntegrableOn (fun x => deriv f x^2) D

open OracleCount OracleCount.LineRisk OracleCount.HalfRisk

theorem line_fit {X : Sample n} {B : Bins} : FitOn univ X B ↔ LineFit X B :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3, fun _ _ => trivial⟩⟩

theorem half_fit {X : Sample n} {B : Bins} : FitOn (Ici 0) X B ↔ HalfFit X B :=
  ⟨fun h => ⟨⟨h.1, h.2, h.3⟩, h.4⟩, fun h => ⟨h.1.1, h.1.2, h.1.3, h.2⟩⟩

theorem line_loss (f : ℝ → ℝ) (X : Sample n) (B : Bins) : lossOn univ f (hist X B) = lineLoss f X B := by
  rw [lossOn, hist_eq, Measure.restrict_univ, lineLoss]

theorem half_loss (f : ℝ → ℝ) (X : Sample n) (B : Bins) : lossOn (Ici 0) f (hist X B) = halfLoss f X B := by
  rw [lossOn, hist_eq, halfLoss]

theorem line_oracle (f : ℝ → ℝ) (n : ℕ) : oracleOn (n := n) univ f = lineOracle f := funext fun X =>
  (Equiv.subtypeEquivRight fun _ => line_fit).iInf_congr fun B => (line_loss f X B).symm

theorem half_oracle (f : ℝ → ℝ) (n : ℕ) : oracleOn (n := n) (Ici 0) f = halfOracle f := funext fun X =>
  (Equiv.subtypeEquivRight fun _ => half_fit).iInf_congr fun B => (half_loss f X B).symm

theorem line_samples (f : ℝ → ℝ) (n : ℕ) : samplesOn univ f n = sampleLaw n (tailLaw f) := by
  simp only [samplesOn, law, Measure.restrict_univ]; rfl

theorem half_samples (f : ℝ → ℝ) (n : ℕ) : samplesOn (Ici 0) f n = sampleLaw n (halfLaw f) := rfl

theorem line_limit (f : ℝ → ℝ) : C * JOn univ f = lineLimit f := by
  rw [JOn, Measure.restrict_univ]; rfl

theorem half_limit (f : ℝ → ℝ) : C * JOn (Ici 0) f = halfLimit f := rfl

theorem line_bv (h : DensityOn univ f) (hv : Class.On .variation univ f) : JumpRisk.LineBV f :=
  ⟨hv, fun x => h.nonneg x trivial, by simpa using h.mass⟩

theorem half_bv (h : DensityOn (Ici 0) f) (hv : Class.On .variation (Ici 0) f) : JumpRisk.HalfBV f :=
  ⟨hv, h.nonneg, h.mass⟩

theorem line_h1 (h : DensityOn univ f) (hv : Class.On .sobolev univ f) : LineH1 f := by
  obtain ⟨h1, h2, h3⟩ := hv
  have h4 := h.mass
  rw [Measure.restrict_univ] at h4
  exact ⟨⟨fun x => h.nonneg x trivial, .of_integral_ne_zero (by rw [h4]; exact one_ne_zero), h4,
    integrableOn_univ.mp h2⟩, fun a b => h1 a trivial b trivial, integrableOn_univ.mp h3⟩

theorem half_h1 (h : DensityOn (Ici 0) f) (hv : Class.On .sobolev (Ici 0) f) : HalfRisk.HalfH1 f :=
  ⟨h.nonneg, fun b hb => hv.1 0 self_mem_Ici b hb, h.mass, hv.2.1, hv.2.2⟩

/-- **The half-line and the line.** Let D be [0,∞) or ℝ, and take one of the two classes. There is no condition on
the tails or the moments.

1. For every density of the class the oracle on D has the risk C n^(-2/3) ∫ (f|f'|)^(2/3), and that integral is
   finite.
2. One rule, computed from the sample alone, has the same risk for all densities of the class. The rule may depend
   on D and on the class. -/
theorem unbounded (hD : D = Ici 0 ∨ D = univ) (c : Class) :
    (∀ f, DensityOn D f → c.On D f →
      IntegrableOn (fun x => (f x * |deriv f x|)^(2/3:ℝ)) D ∧
        HasRiskOn D f (fun _ => oracleOn D f) (C * JOn D f)) ∧
    ∃ B : ∀ n, Sample n → Bins, (∀ n X, (∀ i, X i ∈ D) → FitOn D X (B n X)) ∧
      ∀ f, DensityOn D f → c.On D f → HasRiskOn D f (fun n X => lossOn D f (hist X (B n X))) (C * JOn D f) := by
  have tol : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (1/((n:ℝ)+1))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/3 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine squeeze_zero' (.of_forall fun n => by positivity) ?_ h
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    calc _ ≤ (n:ℝ)^(2/3:ℝ) * (1/n) := by gcongr; linarith
      _ = _ := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hn', Function.comp]; norm_num
  rcases hD with rfl | rfl
  · simp only [HasRiskOn, half_oracle, half_loss, half_samples, half_limit, half_fit]
    cases c with
    | variation =>
      refine ⟨fun f h hv => ?_, ?_⟩
      · obtain ⟨h1, h2, h3⟩ := JumpRisk.halfOracleLimit f (half_bv h hv)
        exact ⟨h1, eventually_atTop.mpr ⟨1, h2⟩, h3⟩
      · obtain ⟨B, h1, h2⟩ := JumpRisk.halfOneRule
        exact ⟨B, h1, fun f h hv => h2 f (half_bv h hv)⟩
    | sobolev =>
      refine ⟨fun f h hv => ?_, ?_⟩
      · obtain ⟨h1, -, h2, h3⟩ := half_sharp_risk (half_h1 h hv)
        exact ⟨h1, .of_forall h2, h3⟩
      · obtain ⟨_, B, -, -, h1, h2⟩ := half_cv_rule KernelCv.gauss_symKernel (fun n => by positivity) tol
        refine ⟨B, fun n X hX => (h1 n X hX).1, fun f h hv => ?_⟩
        obtain ⟨-, h3, h4, -⟩ := h2 f (half_h1 h hv)
        exact ⟨h3, h4⟩
  · simp only [HasRiskOn, line_oracle, line_loss, line_samples, line_limit, line_fit]
    cases c with
    | variation =>
      refine ⟨fun f h hv => ?_, ?_⟩
      · obtain ⟨h1, h2, h3⟩ := JumpRisk.lineOracleLimit f (line_bv h hv)
        exact ⟨h1.integrableOn, eventually_atTop.mpr ⟨1, h2⟩, h3⟩
      · obtain ⟨B, h1, h2⟩ := JumpRisk.lineOneRule
        exact ⟨B, fun n X _ => h1 n X, fun f h hv => h2 f (line_bv h hv)⟩
    | sobolev =>
      refine ⟨fun f h hv => ?_, ?_⟩
      · obtain ⟨h1, -, h2, h3⟩ := line_sharp_risk (line_h1 h hv)
        exact ⟨h1.integrableOn, eventually_atTop.mpr ⟨1, h2⟩, h3⟩
      · obtain ⟨_, B, -, h1, h2⟩ := KernelCv.gauss_cv_rule (fun n => by positivity) tol
        refine ⟨B, fun n X _ => (h1 n X).1, fun f h hv => ?_⟩
        obtain ⟨h3, h4, -⟩ := h2 f (line_h1 h hv)
        exact ⟨h3, h4⟩

end Survey
