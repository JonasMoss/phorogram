module
public import Penalised.Bias
import Mathlib.Tactic

/-! Finite-sample comparison and its second-moment counterpart. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

/-- Bounds for the first two moments, including integrability to rule out
the zero-by-convention value of a nonintegrable Bochner integral. -/
structure RiskBounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L : Ω → ℝ) (a b : ℝ) : Prop where
  int : Integrable L μ
  mean : (∫ x, L x ∂μ) ≤ a
  int_sq : Integrable (fun x => L x ^ 2) μ
  second : (∫ x, L x ^ 2 ∂μ) ≤ b

theorem RiskBounds.mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : Ω → ℝ} {a b c d : ℝ} (h : RiskBounds μ L a b) (ha : a ≤ c) (hb : b ≤ d) :
    RiskBounds μ L c d :=
  ⟨h.int,h.mean.trans ha,h.int_sq,h.second.trans hb⟩

theorem moments_of_envelope {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L K : Ω → ℝ} {u v a b : ℝ}
    (hm : AEStronglyMeasurable L μ) (hv : 0 ≤ v)
    (hl : ∀ᵐ x ∂μ, 0 ≤ L x ∧ L x ≤ u + v * K x)
    (hk : RiskBounds μ K a b) :
    RiskBounds μ L (u + v*a) (2*u^2 + 2*v^2*b) := by
  have hi : Integrable (fun x => u + v * K x) μ :=
    (integrable_const _).add (hk.int.const_mul _)
  have hj : Integrable (fun x => 2*u^2 + 2*v^2 * K x ^ 2) μ :=
    (integrable_const _).add (hk.int_sq.const_mul _)
  have hl' : ∀ᵐ x ∂μ, L x ^ 2 ≤ 2*u^2 + 2*v^2 * K x ^ 2 := by
    filter_upwards [hl] with x hx
    refine (pow_le_pow_left₀ hx.1 hx.2 2).trans ?_
    nlinarith [sq_nonneg (u - v*K x)]
  have hiL : Integrable L μ := hi.mono' hm (by
    filter_upwards [hl] with x hx
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2)
  have hjL : Integrable (fun x => L x ^ 2) μ := hj.mono' (hm.pow 2) (by
    filter_upwards [hl'] with x hx
    rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨hiL,(integral_mono_ae hiL hi (hl.mono fun _ hx => hx.2)).trans ?_,hjL,
    (integral_mono_ae hjL hj hl').trans ?_⟩
  · rw [integral_add (integrable_const _) (hk.int.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hk.mean hv) _
  · rw [integral_add (integrable_const _) (hk.int_sq.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hk.second (by positivity)) _

/-- Uniform noise statement needed by the finite-sample argument. -/
def NoiseControl (f : ℝ → ℝ) (A : ℝ) (n : ℕ) (w : ℝ) : Prop :=
  ∃ K : (Fin n → ℝ) → ℝ,
    RiskBounds (iidLaw (densLaw f) n) K (A/(n*w)) (A/(n*w)^2) ∧
    ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ C : Bins, Valid w C → (∀ e ∈ C, e.2-e.1 ≤ 2*w) →
      (∑ e ∈ C, massErr f X e.1 e.2 ^ 2 / (e.2-e.1)) ≤ K X

variable {f : ℝ → ℝ} {n : ℕ} {w δ price A r : ℝ}

def scaledLoss (f : ℝ → ℝ) (fit : (Fin n → ℝ) → Bins) (r : ℝ) (X : Fin n → ℝ) :=
  r * histLoss f X (fit X)

def h1Energy (f : ℝ → ℝ) := derivativeEnergy ((Ioc (0:ℝ) 1).indicator (deriv f))

/-- The random fit need only have measurable realised loss. -/
theorem comparison_bound (hf : H1Density f) (hn : 0 < n) (hw : 0 < w)
    (hp : 0 ≤ price) (hr : 0 ≤ r) (hnoise : NoiseControl (ext f) A n w)
    {fit : (Fin n → ℝ) → Bins}
    (hm : AEStronglyMeasurable (fun X => histLoss f X (fit X)) (iidLaw (densLaw f) n))
    (hfit : ∀ᵐ X ∂iidLaw (densLaw f) n, NearMax w δ (lsScore X price) (fit X)) :
    let u := 8 * (r*w^2) * h1Energy f + 2 * (r/(n*w)) * (price + w*δ)
    let v := r/(n*w)
    RiskBounds (iidLaw (densLaw f) n) (scaledLoss f fit r) (u + 2*v*A) (2*u^2 + 8*v^2*A) := by
  intro u v
  have := hf.prob
  obtain ⟨K,hK,hall⟩ := hnoise
  rw [hf.law_ext] at hK hall
  have hdom : ∀ᵐ X ∂iidLaw (densLaw f) n,
      0 ≤ scaledLoss f fit r X ∧ scaledLoss f fit r X ≤ u + 2*r * K X := by
    filter_upwards [hall,hfit] with X hX hB
    refine ⟨mul_nonneg hr (histLoss_nonneg _ _ _), ?_⟩
    unfold scaledLoss
    rw [histLoss_ext]
    refine (mul_le_mul_of_nonneg_left (pathwise_bound hf.dens hn hw hp hB hX) hr).trans ?_
    dsimp [u,h1Energy]
    have hn' : 0 < (n:ℝ) := by positivity
    apply le_of_eq
    field_simp
    ring
  have he := moments_of_envelope (hm.const_mul r) (by positivity : 0 ≤ 2*r) hdom hK
  exact he.mono (by dsimp [v]; apply le_of_eq; ring)
    (by dsimp [v]; apply le_of_eq; ring)

end OracleCount.Penalised
