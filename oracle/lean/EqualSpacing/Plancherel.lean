module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic

/-! # Plancherel for real functions in L¹ ∩ L², and smoothing by a normal step

`integral_mul_eq` is ∫ f g = ∫ Re (f̂ conj ĝ). `ft_smooth` is the transform of
x ↦ E f(x + √g Z). -/

open MeasureTheory ProbabilityTheory FourierTransform Complex
open scoped ComplexConjugate ContDiff
noncomputable section
@[expose] public section
namespace OracleCount.EqualSpacing

/-- The Fourier transform on L² is given by the integral for functions in L¹ ∩ L². -/
theorem fourier_toLp_ae {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕 f := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) h1
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    hc.locallyIntegrable fun g hg hgc => ?_
  have hg1 : HasCompactSupport (ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg2 : ContDiff ℝ ∞ (ofRealCLM ∘ g) := by fun_prop
  set φ := hg1.toSchwartzMap hg2 with hφ
  have e1 := congrArg (fun T => T φ) (Lp.fourier_toTemperedDistribution_eq (h2.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at e1
  have e2 := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    (μ := volume) (ν := volume) (f := φ) (g := f)
    Real.continuous_fourierChar (by exact continuous_inner) φ.integrable h1
  have e3 : ∀ (h : ℝ → ℂ) x, g x • h x = φ x • h x := fun h x => by
    simp [hφ, HasCompactSupport.toSchwartzMap_toFun]
  simp only [e3]
  refine e1.symm.trans (Eq.trans ?_ (e2.trans ?_))
  · refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx, SchwartzMap.fourier_coe]; rfl
  · refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [VectorFourier.fourierIntegral, Real.fourier_eq, LinearMap.flip_apply]
    simp only [innerₗ_apply_apply, real_inner_comm]

/-- Plancherel for real functions in L¹ ∩ L². -/
theorem integral_mul_eq {f g : ℝ → ℝ} (hf : Integrable f) (hf2 : MemLp f 2) (hg : Integrable g)
    (hg2 : MemLp g 2) :
    Integrable (fun ξ => (𝓕 (fun x => (f x : ℂ)) ξ * conj (𝓕 (fun x => (g x : ℂ)) ξ)).re) ∧
    ∫ x, f x * g x = ∫ ξ, (𝓕 (fun x => (f x : ℂ)) ξ * conj (𝓕 (fun x => (g x : ℂ)) ξ)).re := by
  have hF : MemLp (fun x => (f x : ℂ)) 2 := hf2.ofReal
  have hG : MemLp (fun x => (g x : ℂ)) 2 := hg2.ofReal
  have aF := fourier_toLp_ae hf.ofReal hF
  have aG := fourier_toLp_ae hg.ofReal hG
  have h := Lp.inner_fourier_eq (hG.toLp _) (hF.toLp _)
  have hi := L2.integrable_inner (𝕜 := ℂ) (𝓕 (hG.toLp _)) (𝓕 (hF.toLp _))
  have e : (fun ξ => inner ℂ ((𝓕 (hG.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) ξ)
      ((𝓕 (hF.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) ξ)) =ᵐ[volume]
      fun ξ => 𝓕 (fun x => (f x : ℂ)) ξ * conj (𝓕 (fun x => (g x : ℂ)) ξ) := by
    filter_upwards [aF, aG] with ξ h1 h2
    exact (congrArg₂ (inner ℂ) h2 h1).trans (RCLike.inner_apply _ _)
  have hi' := hi.congr e
  refine ⟨hi'.re, ?_⟩
  rw [L2.inner_def, L2.inner_def, integral_congr_ae e] at h
  have h3 : ∫ x, inner ℂ (hG.toLp _ x) (hF.toLp _ x) = ((∫ x, f x * g x : ℝ) : ℂ) := by
    refine Eq.trans (integral_congr_ae ?_) integral_ofReal
    filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with x h1 h2
    rw [h1, h2]; simp
  rw [h3] at h
  have h4 := congrArg re h
  rw [ofReal_re] at h4
  rw [← h4]
  exact (integral_re hi').symm

/-- The mean of f after a normal step of variance g. -/
def smooth (g : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, f (x + √g * y) ∂gaussianReal 0 1

/-- f(x + √g y) is integrable in the pair (x, y). -/
theorem integrable_step {f : ℝ → ℝ} (hm : Measurable f) (hf : Integrable f) (g : ℝ) :
    Integrable (fun p : ℝ × ℝ => f (p.1 + √g * p.2)) (volume.prod (gaussianReal 0 1)) := by
  rw [integrable_prod_iff' (Measurable.aestronglyMeasurable (by fun_prop))]
  refine ⟨.of_forall fun y => hf.comp_add_right (√g * y), ?_⟩
  simp only [integral_add_right_eq_self (fun x => ‖f x‖)]
  exact integrable_const _

theorem measurable_smooth {f : ℝ → ℝ} (hm : Measurable f) (g : ℝ) : Measurable (smooth g f) := by
  have : StronglyMeasurable fun p : ℝ × ℝ => f (p.1 + √g * p.2) :=
    Measurable.stronglyMeasurable (by fun_prop)
  exact this.integral_prod_right.measurable

theorem integrable_smooth {f : ℝ → ℝ} (hm : Measurable f) (hf : Integrable f) (g : ℝ) :
    Integrable (smooth g f) := (integrable_step hm hf g).integral_prod_left

theorem integral_smooth {f : ℝ → ℝ} (hm : Measurable f) (hf : Integrable f) (g : ℝ) :
    ∫ x, smooth g f x = ∫ x, f x := by
  simp only [smooth]
  rw [integral_integral_swap (integrable_step hm hf g)]
  simp [integral_add_right_eq_self f]

/-- A normal step of variance g multiplies the transform by e^{-(2πξ)² g/2}. -/
theorem ft_smooth {f : ℝ → ℝ} (hm : Measurable f) (hf : Integrable f) {g : ℝ} (hg : 0 ≤ g)
    (ξ : ℝ) :
    𝓕 (fun x => (smooth g f x : ℂ)) ξ =
      Real.exp (-((2 * Real.pi * ξ) ^ 2 * g / 2)) * 𝓕 (fun x => (f x : ℂ)) ξ := by
  have hc : charFun (gaussianReal 0 1) (2 * Real.pi * ξ * √g) =
      Real.exp (-((2 * Real.pi * ξ) ^ 2 * g / 2)) := by
    rw [charFun_gaussianReal, ofReal_exp]
    congr 1
    have : ((√g : ℝ) : ℂ) ^ 2 = g := by rw [← ofReal_pow, Real.sq_sqrt hg]
    push_cast
    rw [mul_pow, this]
    ring
  have hi : Integrable (fun p : ℝ × ℝ => cexp (↑(-2 * Real.pi * p.1 * ξ) * I) *
      (f (p.1 + √g * p.2) : ℂ)) (volume.prod (gaussianReal 0 1)) := by
    refine (integrable_step hm hf g).ofReal.bdd_mul (c := 1) (by fun_prop) ?_
    exact .of_forall fun p => (norm_exp_ofReal_mul_I _).le
  rw [← hc, charFun_apply_real, Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul, smooth]
  calc _ = ∫ x, ∫ y, cexp (↑(-2 * Real.pi * x * ξ) * I) * (f (x + √g * y) : ℂ)
          ∂gaussianReal 0 1 := by
        congr with x
        rw [integral_const_mul]; congr 1; exact integral_ofReal.symm
    _ = ∫ y, (∫ x, cexp (↑(-2 * Real.pi * x * ξ) * I) * (f (x + √g * y) : ℂ))
          ∂gaussianReal 0 1 := integral_integral_swap
            (f := fun x y => cexp (↑(-2 * Real.pi * x * ξ) * I) * (f (x + √g * y) : ℂ)) hi
    _ = _ := by
        rw [← integral_mul_const]
        refine integral_congr_ae (.of_forall fun y => ?_)
        dsimp only
        refine Eq.trans ?_ (integral_const_mul _ _)
        refine Eq.trans ?_ (integral_add_right_eq_self (fun x =>
          cexp (↑(2 * Real.pi * ξ * √g) * y * I) *
            (cexp (↑(-2 * Real.pi * x * ξ) * I) * (f x : ℂ))) (√g * y))
        refine integral_congr_ae (.of_forall fun x => ?_)
        dsimp only
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring

end OracleCount.EqualSpacing
