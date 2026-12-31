import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! # The regret of a choice from a list, when its errors settle

L i is the loss of member i of a finite list, and K the choice. If the regret of K against i is at
most g K - g i, and these errors g are nearly equal for all members with z i ≥ δ, then the mean
regret is small. Members with z i < δ must have a large loss. -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.CountCurve

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem cut_mean {Y : Ω → ℝ} {A : Set Ω} (hA : MeasurableSet A)
    (hY : Integrable (fun X => Y X^2) μ) {t : ℝ} (ht : 0 < t) (i : Integrable Y μ) :
    ∫ X, A.indicator Y X ∂μ ≤ t*(∫ X, Y X^2 ∂μ) + μ.real A/t := by
  have h1 : Integrable (A.indicator fun _ => 1/t) μ := (integrable_const _).indicator hA
  have := integral_mono (i.indicator hA) ((hY.const_mul t).add h1) fun X => by
    simp only [Pi.add_apply]
    have p0 : 0 ≤ t*Y X^2 := by positivity
    by_cases hX : X ∈ A
    · rw [indicator_of_mem hX, indicator_of_mem hX]
      have : 0 ≤ (t*Y X - 1)^2/t := by positivity
      have e : (t*Y X - 1)^2/t = t*Y X^2 + 1/t - 2*Y X := by field_simp; ring
      linarith [one_div_pos.mpr ht]
    · rw [indicator_of_notMem hX, indicator_of_notMem hX, add_zero]; exact p0
  simp only [Pi.add_apply] at this
  rw [integral_add (hY.const_mul t) h1, integral_const_mul,
    integral_indicator_const (1/t) hA, smul_eq_mul] at this
  exact this.trans_eq (by ring)

theorem list_regret {ι : Type*} [Finite ι] {L g : ι → Ω → ℝ} {K : Ω → ι} {Y : Ω → ℝ} {z : ι → ℝ}
    {s A B M δ t ε q : ℝ} {U : Set Ω} (hs : 0 < s) (ht : 0 ≤ t) (hA : 0 < A) (hB : 0 < B) (hq : 0 < q)
    (hL0 : ∀ i X, 0 ≤ L i X) (iK : Integrable (fun X => L (K X) X) μ)
    (iO : Integrable (fun X => ⨅ i, L i X) μ)
    (hreg : ∀ X o, L (K X) X - L o X ≤ g (K X) X - g o X)
    (hY1 : ∀ X, 1 ≤ Y X) (hYm : Measurable Y) (iY : Integrable Y μ)
    (iY2 : Integrable (fun X => Y X^2) μ) (hM : ∫ X, Y X ∂μ ≤ M) (hM2 : ∫ X, Y X^2 ∂μ ≤ M)
    (hBX : ∀ᵐ X ∂μ, s*L (K X) X ≤ B*Y X) (few : ∀ᵐ X ∂μ, ∀ i, z i < δ → A ≤ s*L i X)
    (hU : μ.real U ≤ ε)
    (hg : ∀ X ∉ U, ∀ i j, δ ≤ z i → δ ≤ z j → |s*(g i X - g j X)| ≤ t) :
    s*(∫ X, L (K X) X ∂μ - ∫ X, ⨅ i, L i X ∂μ) ≤ t + B*(q*M + (ε + B*M/A)/q) := by
  let U' := toMeasurable μ U
  have hU' : μ.real U' ≤ ε := by
    rw [measureReal_def, measure_toMeasurable]; exact hU
  let V := {X | A ≤ B*Y X}
  have hVm : MeasurableSet V := measurableSet_le measurable_const (hYm.const_mul B)
  have hV : μ.real V ≤ B*M/A := by
    have := mul_meas_ge_le_integral_of_nonneg (μ := μ) (ae_of_all _ fun X =>
      mul_nonneg hB.le (zero_le_one.trans (hY1 X))) (iY.const_mul B) A
    rw [integral_const_mul] at this
    rw [le_div_iff₀ hA, mul_comm]
    exact this.trans (by gcongr)
  have hUV : MeasurableSet (U' ∪ V) := (measurableSet_toMeasurable _ _).union hVm
  have main : ∀ᵐ X ∂μ, s*(L (K X) X - ⨅ i, L i X) ≤ t + B*(U' ∪ V).indicator Y X := by
    filter_upwards [hBX, few] with X h1 h2
    have : Nonempty ι := ⟨K X⟩
    obtain ⟨o, ho⟩ := exists_eq_ciInf_of_finite (f := fun i => L i X)
    have hle : ⨅ i, L i X ≤ L (K X) X := ciInf_le ⟨0, forall_mem_range.mpr fun i => hL0 i X⟩ _
    have h0 : 0 ≤ ⨅ i, L i X := by rw [← ho]; exact hL0 _ _
    by_cases hX : X ∈ U' ∪ V
    · rw [indicator_of_mem hX]
      nlinarith
    rw [indicator_of_notMem hX, mul_zero, add_zero]
    have hXU : X ∉ U := fun hx => hX (.inl (subset_toMeasurable _ _ hx))
    have hXV : B*Y X < A := not_le.mp fun hx => hX (.inr hx)
    have many : ∀ i, L i X ≤ L (K X) X → δ ≤ z i := fun i hi => by
      by_contra hlt
      have := h2 i (not_le.mp hlt)
      have := mul_le_mul_of_nonneg_left hi hs.le
      linarith
    have h3 := hg X hXU (K X) o (many _ le_rfl) (many o (ho.trans_le hle))
    have h4 := mul_le_mul_of_nonneg_left (hreg X o) hs.le
    rw [← ho]
    exact h4.trans ((le_abs_self _).trans h3)
  have h1 := integral_mono_ae ((iK.sub iO).const_mul s)
    ((integrable_const t).add ((iY.indicator hUV).const_mul B)) main
  simp only [Pi.sub_apply, Pi.add_apply] at h1
  rw [integral_const_mul, integral_sub iK iO, integral_add (integrable_const _)
    ((iY.indicator hUV).const_mul B), integral_const_mul] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  refine h1.trans ?_
  have h2 := cut_mean hUV iY2 hq iY
  have h4 := (measureReal_union_le (μ := μ) U' V).trans (add_le_add hU' hV)
  gcongr
  refine h2.trans ?_
  gcongr

end OracleCount.CountCurve
