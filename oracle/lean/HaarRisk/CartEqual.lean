module
public import HaarRisk.CartBlocks
import Mathlib.Tactic

/-! # Comparison in cost per unit length

The block width is 2h with h³ = 6. Cost uses Brownian split coordinates,
including the common root noise. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart
open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

def equalRisk (h : ℝ) := h^2/12 + 1/h

theorem equal_best {h : ℝ} (hh : 0 < h) (h6 : h^3 = 6) :
    (2*h)*equalRisk h = 3 ∧ ∀ w : ℝ, 0 < w → equalRisk h ≤ equalRisk w := by
  unfold equalRisk
  constructor
  · field_simp
    linarith
  intro w hw
  have he : (w^2/12 + 1/w) - (h^2/12 + 1/h) = (w-h)^2*(w+2*h)/(12*w) := by
    field_simp
    linear_combination (w-h) * 2 * h6
  apply sub_nonneg.mp
  rw [he]
  positivity

def bias (r : ℝ) := r^3/12

/-- The two entries are stopping and keeping the cut. X is root noise,
z split noise. Both are standardized. -/
def stump (r X p z : ℝ) :=
  min (X^2 + bias r) (X^2 + z^2 + bias (p*r) + bias ((1-p)*r))

theorem stump_eq {h p : ℝ} (h6 : h^3 = 6) (hp : p ∈ Icc (1/4:ℝ) (3/4))
    (X z : ℝ) : stump (2*h) X p z = X^2 + 1 + remainder (scale p) z := by
  have hs : (scale p)^2 = 4*p*(1-p) :=
    Real.sq_sqrt (mul_nonneg (by linarith [hp.1]) (by linarith [hp.2]))
  have hb (a : ℝ) : bias (a*(2*h)) = 4*a^3 := by
    unfold bias
    rw [mul_pow,mul_pow,h6]
    ring
  have hr := hb 1
  rw [one_mul, one_pow,mul_one] at hr
  unfold stump remainder
  rw [hs, hr, hb, hb, ← min_add_add_left]
  congr 1 <;> ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {Γ : Type*} [MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]

/-- Inclusive middle half, any empirical winner. At twice the optimum width
even perfect pruning costs at least 1.002 times the best equal-bin risk. -/
theorem versus_equal (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    (h : ℝ) (hh : 0 < h) (h6 : h^3 = 6)
    (d : Γ → ℝ) (X p z : Γ × ℝ × Ω → ℝ)
    (hx : HasLaw X (gaussianReal 0 1) (Q.prod (centerLaw.prod P)))
    (hp : Measurable p) (hz : Measurable z) (hb : ∀ v, p v ∈ Icc (1/4:ℝ) (3/4))
    (hw : ∀ g a, ∀ᵐ ω ∂P, Wins W a (d g) ω
      (scale (p (g,a,ω))) (z (g,a,ω))) :
    1.002 * equalRisk h ≤
      (∫ v, stump (2*h) (X v) (p v) (z v) ∂Q.prod (centerLaw.prod P)) / (2*h) := by
  have hs v := scale_bounds (hb v).1 (hb v).2
  have hm : Measurable (fun v => scale (p v)) := by unfold scale; fun_prop
  have hr := mix (Q := Q) hW hc h0 d (fun v => scale (p v)) z hm hz hs hw
  let ν := Q.prod (centerLaw.prod P)
  have he : (∫ v, (X v)^2 ∂ν) = 1 :=
    (hx.integral_comp (f := fun x : ℝ => x^2) (by fun_prop)).trans second
  have hi : Integrable (fun v => (X v)^2 + 1) ν :=
    (integrable_of_integral_eq_one he).add (integrable_const _)
  have hj : Integrable (fun v => remainder (scale (p v)) (z v)) ν := by
    by_contra hn
    rw [integral_undef hn] at hr
    norm_num at hr
  simp_rw [fun v => stump_eq h6 (hb v) (X v) (z v)]
  rw [integral_add hi hj, integral_add (integrable_of_integral_eq_one he)
    (integrable_const _), he, integral_const, probReal_univ, one_smul,
    le_div_iff₀ (by positivity)]
  linarith [(equal_best hh h6).1]

end OracleCount.Cart
