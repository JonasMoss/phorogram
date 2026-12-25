module

public import TameBins.GapRestMain
public import TameBins.NormalPlainNamed
import Mathlib.Tactic

/-!
# The gap for each density without critical ends

`gapLaw_plain` is the conclusion of `GapLaw` for each density in the class whose curved ends are not
critical. It has no other hypothesis, and the constant is `limitVar`, as in the normal limit. The
condition `GapEnds` is not needed.

`GapTo f D ν`: the gap `(m⁺ - m⁻)/√n` converges in law to `ν`, together with the first two moments.
So the mean and the second moment of the gap converge too (`GapTo.mean`, `GapTo.second`). Without
flat intervals the limit is 0 (`smallGap`). So `E(m⁺ - m⁻)²/n → 0` is a consequence, and not only a
statement in probability. For a step function the gap has the limit `∑ √p_k R_k`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins
open Gap (HasGapLaw)

variable {f : ℝ → ℝ} {D : Set ℝ} {ν : Measure ℝ}

/-- The variance in the windows is `limitVar`: both are the variance in the limit for the standard
normal density. -/
theorem window_limitVar : WindowNormal limitVar := by
  obtain ⟨v, -, hW⟩ := Normal.window_normal
  have hD := isDomain_univ (gaussianPDFReal 0 1)
  have hf := (normal_inClass 0 one_ne_zero).1
  obtain ⟨hc, h0⟩ := normal_plain 0 one_ne_zero
  have h1 := (classicLimit hf hD hc h0).1
  have h2 := ((hasNormalLimit_of_rest hW hf.density hD fun K J hJ =>
    restSmall_plain hf hD hc hJ).classic hf h0).1
  have hsq : ∃ C : ℝ, ∀ z : ℝ, |z ^ 2| ≤ C * (1 + ‖z‖ ^ 2) := ⟨1, fun z => by simp⟩
  have e := tendsto_nhds_unique (h1.2 _ (continuous_pow 2) hsq) (h2.2 _ (continuous_pow 2) hsq)
  rw [(gauss_sq limitVar).2, (gauss_sq v).2] at e
  obtain rfl : limitVar = v := NNReal.coe_injective e
  exact hW

/-- **The gap law** for every density in the class without critical ends. -/
theorem gapLaw_plain (hf : Shape f) (hD : IsDomain f D) (hc : NoCritical f) :
    HasGapLaw limitVar f D := fun K J hJ =>
  Gap.hasGapLaw_of_parts window_limitVar hf hD hJ (hasNormalLimit hf hD hc K J hJ).1
    (hasNormalLimit hf hD hc K J hJ).2 (restSmall_plain hf hD hc hJ).1
    fun _ hδ => Agree.gapRest_plain hf hD hc hJ hδ

/-! ## The gap alone -/

/-- The gap, divided by `√n`, converges to `ν`, with the first two moments. -/
def GapTo (f : ℝ → ℝ) (D : Set ℝ) (ν : Measure ℝ) : Prop :=
  ConvergesTo f (fun n (X : Fin n → ℝ) => ((greatest f D X : ℝ) - least f D X) / √n) ν

theorem GapTo.mean (h : GapTo f D ν) : Tendsto (fun n : ℕ =>
    (∫ X, ((greatest f D X : ℝ) - least f D X) ∂samples f n) / √n) atTop (𝓝 (∫ z, z ∂ν)) :=
  (h.2 _ continuous_id ⟨1, fun z => by
    rw [id, Real.norm_eq_abs, one_mul]; nlinarith [sq_nonneg (|z| - 1), abs_nonneg z]⟩).congr
      fun n => integral_div _ _

theorem GapTo.second (h : GapTo f D ν) : Tendsto (fun n : ℕ =>
    (∫ X, ((greatest f D X : ℝ) - least f D X) ^ 2 ∂samples f n) / n) atTop
      (𝓝 (∫ z, z ^ 2 ∂ν)) :=
  (h.2 _ (continuous_pow 2) ⟨1, fun z => by simp⟩).congr fun n => by
    rw [← integral_div]
    exact integral_congr_ae (.of_forall fun X => by simp [div_pow])

/-- The gap has the limit `∑ √p_k R_k`, with one Rayleigh term for each flat interval. -/
theorem gapTo_sum {v : ℝ≥0} (h : HasGapLaw v f D) {K : ℕ} {J : Fin K → Set ℝ} (hJ : Flats f J) :
    GapTo f D ((Measure.pi fun _ : Fin K => rayleigh).map fun z =>
      ∑ k, √((law f).real (J k)) * z k) := by
  obtain ⟨h1, h2⟩ := h K J hJ
  refine ⟨fun n => (h1 n).snd, fun φ hφ ⟨C, hC⟩ => ?_⟩
  have h3 := h2 (fun z => φ z.2) (by fun_prop) ⟨max C 0, fun z => (hC z.2).trans ?_⟩
  · have e : ((limitLaw (v * (slopeMass f).toNNReal) K).map fun z =>
        (z.1, ∑ k, √((law f).real (J k)) * z.2 k)).map Prod.snd =
        (Measure.pi fun _ : Fin K => rayleigh).map fun z => ∑ k, √((law f).real (J k)) * z k := by
      have e1 : (limitLaw (v * (slopeMass f).toNNReal) K).map Prod.snd =
          Measure.pi fun _ : Fin K => rayleigh := by
        rw [limitLaw, Measure.map_snd_prod, measure_univ, one_smul]
      rw [Measure.map_map (by fun_prop) (by fun_prop), ← e1, Measure.map_map (by fun_prop)
        (by fun_prop)]
      rfl
    rw [← e, integral_map (by fun_prop) hφ.aestronglyMeasurable]
    exact h3
  · have h4 := norm_snd_le z
    gcongr
    exact le_max_left _ _

/-- The gap is of smaller order than `√n`, in law and in `L²`. -/
def SmallGap (f : ℝ → ℝ) (D : Set ℝ) : Prop := GapTo f D (Measure.dirac 0)

/-- **Without flat intervals the gap is small.** -/
theorem smallGap_of_law {v : ℝ≥0} (h : HasGapLaw v f D) (h0 : Flats f fun k : Fin 0 => k.elim0) :
    SmallGap f D := by
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 => rayleigh) := ⟨by simp⟩
  have h := gapTo_sum h h0
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Measure.map_const, measure_univ, one_smul] at h
  exact h

/-- **Without flat intervals and critical ends the gap is small.** -/
theorem smallGap (hf : Shape f) (hD : IsDomain f D) (hc : NoCritical f)
    (h0 : Flats f fun k : Fin 0 => k.elim0) : SmallGap f D := smallGap_of_law (gapLaw_plain hf hD hc) h0

/-- **`E(m⁺ - m⁻)²/n → 0`.** -/
theorem SmallGap.second_moment (h : SmallGap f D) : Tendsto (fun n : ℕ =>
    (∫ X, ((greatest f D X : ℝ) - least f D X) ^ 2 ∂samples f n) / n) atTop (𝓝 0) := by
  simpa using h.second

/-! ## Named densities -/

/-- **The normal densities.** -/
theorem normal_smallGap (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (hD : IsDomain (gaussianPDFReal μ v) D) :
    SmallGap (gaussianPDFReal μ v) D :=
  smallGap (normal_inClass μ hv).1 hD (normal_plain μ hv).1 (normal_plain μ hv).2

/-- **The Cauchy densities.** -/
theorem cauchy_smallGap (a : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) (hD : IsDomain (cauchyPDFReal a γ) D) :
    SmallGap (cauchyPDFReal a γ) D :=
  smallGap (cauchy_inClass a hγ).1 hD (cauchy_plain a hγ).1 (cauchy_plain a hγ).2

/-- **The gamma densities.** -/
theorem gamma_smallGap {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hD : IsDomain (gammaPDFReal a r) D) :
    SmallGap (gammaPDFReal a r) D :=
  smallGap (gamma_inClass ha hr).1 hD (gamma_plain ha hr).1 (gamma_plain ha hr).2

/-- **The exponential densities.** -/
theorem exponential_smallGap {r : ℝ} (hr : 0 < r) (hD : IsDomain (exponentialPDFReal r) D) :
    SmallGap (exponentialPDFReal r) D := gamma_smallGap one_pos hr hD

/-- **The beta densities**, for all parameters but (1,1). -/
theorem beta_smallGap {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (h : α ≠ 1 ∨ β ≠ 1)
    (hD : IsDomain (betaPDFReal α β) D) : SmallGap (betaPDFReal α β) D :=
  smallGap (beta_inClass hα hβ).1 hD (beta_plain hα hβ h).1 (beta_plain hα hβ h).2

/-- **The uniform densities**: the gap has the Rayleigh law in the limit. -/
theorem uniform_gap {a b c : ℝ} (hf : Density f) (hab : a < b) (h1 : ∀ x ∈ Ioo a b, f x = c)
    (h0 : ∀ x ∉ Icc a b, f x = 0) (hD : IsDomain f D) : GapTo f D rayleigh := by
  obtain ⟨hS, hs, hJ, hm⟩ := uniform_facts hf hab h1 h0
  have g := gapTo_sum (gapLaw_plain hS hD hs.noCritical) hJ
  have e : (Measure.pi fun _ : Fin 1 => rayleigh).map (fun z => z 0) = rayleigh :=
    (measurePreserving_eval (fun _ : Fin 1 => rayleigh) 0).map_eq
  rw [← e]
  simpa [hm] using g

theorem uniformOn_gap {a b : ℝ} (hab : a < b) (hD : IsDomain (uniformOn a b) D) :
    GapTo (uniformOn a b) D rayleigh := uniform_gap (uniformOn_density hab) hab
  (fun _ hx => indicator_of_mem (Ioo_subset_Icc_self hx) _) (fun _ hx => indicator_of_notMem hx _) hD

/-- **Two steps**, with the heights 1/2 on [0,1) and 1/4 on [1,3]. -/
theorem twoStep_gap (hD : IsDomain twoStep D) :
    GapTo twoStep D ((rayleigh.prod rayleigh).map fun z => √(1 / 2) * z.1 + √(1 / 2) * z.2) := by
  have hS := twoStep_inClass.1
  have g := gapTo_sum (gapLaw_plain hS hD (isStep_of_local hS {0, 1, 3} fun x hx =>
    twoStep_local hx).noCritical) twoStep_flats
  have e : (Measure.pi fun _ : Fin 2 => rayleigh).map (fun z => (z 0, z 1)) =
      rayleigh.prod rayleigh := (measurePreserving_finTwoArrow rayleigh).map_eq
  rw [← e, Measure.map_map (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def, Fin.sum_univ_two, twoStep_mass.1, twoStep_mass.2] using g

/-- **The gap for named densities**, in one statement. -/
theorem named_gap :
    (∀ (μ : ℝ) (s : ℝ≥0), s ≠ 0 → SmallGap (gaussianPDFReal μ s) univ) ∧
    (∀ (a : ℝ) (γ : ℝ≥0), γ ≠ 0 → SmallGap (cauchyPDFReal a γ) univ) ∧
    (∀ r : ℝ, 0 < r → SmallGap (exponentialPDFReal r) (Ici 0)) ∧
    (∀ a r : ℝ, 0 < a → 0 < r → SmallGap (gammaPDFReal a r) (Ici 0)) ∧
    (∀ α β : ℝ, 0 < α → 0 < β → (α ≠ 1 ∨ β ≠ 1) → SmallGap (betaPDFReal α β) (Icc 0 1)) ∧
    (∀ a b : ℝ, a < b → GapTo (uniformOn a b) (Icc a b) rayleigh) :=
  ⟨fun μ _ hs => normal_smallGap μ hs (isDomain_univ _),
    fun a _ hγ => cauchy_smallGap a hγ (isDomain_univ _),
    fun _ hr => exponential_smallGap hr (gamma_inClass one_pos hr).2.2.2,
    fun _ _ ha hr => gamma_smallGap ha hr (gamma_inClass ha hr).2.2.2,
    fun _ _ hα hβ h => beta_smallGap hα hβ h (beta_inClass hα hβ).2.2.2,
    fun _ _ hab => uniformOn_gap hab
      (isDomain_indicator isClosed_Icc ordConnected_Icc le_rfl)⟩

end TameBins
