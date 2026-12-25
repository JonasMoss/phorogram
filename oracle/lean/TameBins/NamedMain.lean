module

public import TameBins.NamedGamma
public import TameBins.NamedBeta
public import TameBins.ExampleIndex
import Mathlib.Tactic

/-!
# The count law for named densities

`HasCountLaw f D` says that the number of bins of the best histograms with bins in `D` is about
`κ n^(2/3) ∫ (f |f'|)^(1/3)`, and that their contents follow the Borel law. Here it is proved for
the normal, Cauchy and exponential densities, for `1/(2√x)` on (0,1], and for the tail
`1/(x log² x)`.
The gamma and beta densities are in `NamedGamma.lean` and `NamedBeta.lean`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins

/-- **The normal densities.** -/
theorem normal_countLaw (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    HasCountLaw (gaussianPDFReal μ v) univ := by
  have h := normal_inClass μ hv
  refine hasCountLaw h.1 h.2.2.2 ⟨μ + 1, ?_⟩ (rate_integrable_of_index h.1 (by
    rw [normal_index μ hv]; exact ENNReal.div_lt_top (by norm_num) (by norm_num)))
  have hv' : (0 : ℝ) < v := by positivity
  rw [(normal_deriv μ v _).deriv]
  exact mul_ne_zero (by simpa using hv) (gaussianPDFReal_pos μ v _ hv).ne'

section Cauchy
variable {a : ℝ} {γ : ℝ≥0}

theorem cauchy_sqrt {l : Filter ℝ} (hγ : γ ≠ 0) (hl : l = atTop ∨ l = atBot) :
    IntegrableAtFilter (fun x => √|deriv (cauchyPDFReal a γ) x|) l := by
  have hγ' : (0 : ℝ) < γ := by positivity
  refine integrableAt_of_decay (C := Real.pi⁻¹ * γ * 2 * 8) hl ?_
  filter_upwards [half_le_abs_sub hl a] with x ⟨h1, h2⟩
  have hy : 0 < |x - a| := by linarith
  rw [(cauchy_deriv hγ x).deriv, abs_mul, abs_div, abs_neg, abs_mul 2, abs_two,
    abs_of_pos (by positivity : 0 < Real.pi⁻¹ * (γ : ℝ)),
    abs_of_pos (by positivity : 0 < ((x - a) ^ 2 + (γ : ℝ) ^ 2) ^ 2)]
  calc Real.pi⁻¹ * γ * (2 * |x - a| / ((x - a) ^ 2 + (γ : ℝ) ^ 2) ^ 2)
      ≤ Real.pi⁻¹ * γ * (2 * |x - a| / (|x - a| ^ 2) ^ 2) := by
        gcongr; rw [sq_abs]; nlinarith
    _ = Real.pi⁻¹ * γ * 2 * (|x - a| ^ 3)⁻¹ := by field_simp
    _ ≤ Real.pi⁻¹ * γ * 2 * (8 * |x| ^ (-3 : ℝ)) := by gcongr; exact inv_cube_le h1 h2
    _ = _ := by ring

/-- **The Cauchy densities.** -/
theorem cauchy_countLaw (a : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    HasCountLaw (cauchyPDFReal a γ) univ := by
  have h := cauchy_inClass a hγ
  have hγ' : (0 : ℝ) < γ := by positivity
  refine hasCountLaw h.1 h.2.2.2 ⟨a + 1, ?_⟩ (rate_integrable_of_sqrt h.1
    (cauchy_sqrt hγ (Or.inl rfl)) (cauchy_sqrt hγ (Or.inr rfl)) fun z hz =>
      (notMem_poles_of_continuousAt (cauchy_deriv hγ z).continuousAt hz).elim)
  rw [(cauchy_deriv hγ _).deriv]
  exact mul_ne_zero (by positivity) (div_ne_zero (by simp) (by positivity))

end Cauchy

/-- **The exponential densities**, with bins in the half-line. -/
theorem exponential_countLaw {r : ℝ} (hr : 0 < r) : HasCountLaw (exponentialPDFReal r) (Ici 0) :=
  gamma_countLaw one_pos hr

/-- The exponential densities, with bins on the whole line. -/
theorem exponential_countLaw_line {r : ℝ} (hr : 0 < r) : HasCountLaw (exponentialPDFReal r) univ :=
  gamma_countLaw_line one_pos hr

/-- **A density with a pole**: `1/(2√x)` on (0,1], with bins in [0,1]. -/
theorem rootPole_countLaw : HasCountLaw rootPole (Icc 0 1) := by
  have h := rootPole_inClass
  refine hasCountLaw h.1 h.2.2.2 ⟨1 / 4, ?_⟩ (rate_integrable_of_index h.1 (by
    rw [rootPole_index]; exact ENNReal.div_lt_top (by norm_num) (by norm_num)))
  have eqOn : EqOn rootPole (fun x => 1 / 2 * x ^ (-(1 / 2) : ℝ)) (Ioo 0 1) :=
    fun x hx => rootPole_eq (Ioo_subset_Ioc_self hx)
  rw [deriv_eq_of_eqOn isOpen_Ioo eqOn (fun y hy => rpow_deriv _ _ hy.1) (by norm_num)]
  exact mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).ne'

/-- **A very heavy tail**: `1/(x log² x)` on `[e, ∞)`. No moment of positive order is finite, but
the index is 2, and this is enough. -/
theorem logSq_countLaw : HasCountLaw logSq (Ici (Real.exp 1)) := by
  obtain ⟨h1, -, -, h2, h3⟩ := logSq_inClass
  refine hasCountLaw h1 h2 ?_ (rate_integrable_of_index h1 (by
    rw [logSq_index, ← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]; norm_num))
  by_contra! h0
  have h4 := le_of_tendsto h3 (b := 0) (Eventually.of_forall fun x => by simp [order, h0 x])
  norm_num at h4

/-- **All in one statement.** The constant is the same for all of them. -/
theorem named_countLaw :
    (∀ (μ : ℝ) (v : ℝ≥0), v ≠ 0 → HasCountLaw (gaussianPDFReal μ v) univ) ∧
    (∀ (a : ℝ) (γ : ℝ≥0), γ ≠ 0 → HasCountLaw (cauchyPDFReal a γ) univ) ∧
    (∀ r : ℝ, 0 < r → HasCountLaw (exponentialPDFReal r) (Ici 0)) ∧
    (∀ a r : ℝ, 0 < a → 0 < r → HasCountLaw (gammaPDFReal a r) (Ici 0)) ∧
    (∀ α β : ℝ, 0 < α → 0 < β → (α ≠ 1 ∨ β ≠ 1) → HasCountLaw (betaPDFReal α β) (Icc 0 1)) ∧
    HasCountLaw rootPole (Icc 0 1) ∧ HasCountLaw logSq (Ici (Real.exp 1)) :=
  ⟨fun μ _ hv => normal_countLaw μ hv, fun a _ hγ => cauchy_countLaw a hγ,
    fun _ hr => exponential_countLaw hr, fun _ _ ha hr => gamma_countLaw ha hr,
    fun _ _ hα hβ h => beta_countLaw hα hβ h, rootPole_countLaw, logSq_countLaw⟩

end TameBins
