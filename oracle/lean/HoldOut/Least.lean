import CountCurve.Penalty

/-! # The mean of the least of finitely many losses that settle -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.HoldOut
open CountCurve

/-- The mean of the least of finitely many losses, when the losses with z i ≥ δ settle at numbers D i
and all others are large. -/
theorem near_min {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Finite ι]
    {L : ι → Ω → ℝ} {Y : Ω → ℝ} {z D : ι → ℝ} {A M V δ e t : ℝ} {U : Set Ω} {i₀ j : ι} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (he : 0 < e) (he2 : e ≤ 1/2) (ht : 0 < t) (hL : ∀ i X, 0 ≤ L i X) (iV : Integrable (fun X => ⨅ i, L i X) μ)
    (iY : Integrable Y μ) (iY2 : Integrable (fun X => Y X^2) μ) (Y1 : ∀ X, 1 ≤ Y X) (hY : ∫ X, Y X ∂μ ≤ V)
    (hY2 : ∫ X, Y X^2 ∂μ ≤ V) (top : ∀ᵐ X ∂μ, ∀ i, δ ≤ z i → L i X ≤ M*Y X) (hj : δ ≤ z j)
    (hjA : ∀ᵐ X ∂μ, L j X ≤ A*Y X) (few : ∀ i, z i < δ → ∀ X, 2*A*V+2 ≤ L i X) (hUm : MeasurableSet U)
    (hU : μ.real U ≤ e) (near : ∀ X ∉ U, ∀ i, δ ≤ z i → |L i X - D i| ≤ e) (h0 : δ ≤ z i₀)
    (hmin : ∀ i, δ ≤ z i → D i₀ ≤ D i) :
    |∫ X, ⨅ i, L i X ∂μ - D i₀| ≤ e + M*(t*V + e/t) + (2*A*V+2)*e := by
  have V1 : 1 ≤ V := by
    have := integral_mono (integrable_const (1:ℝ)) iY Y1
    simp only [integral_const, probReal_univ, one_smul] at this
    exact this.trans hY
  have hAV : 0 ≤ A*V := mul_nonneg hA (zero_le_one.trans V1)
  -- the size of D i₀
  have d1 : D i₀ ≤ 2*A*V+2 := by
    by_contra! hlt
    have h1 : ∀ᵐ X ∂μ, D i₀*Uᶜ.indicator (fun _ => (1:ℝ)) X ≤ A*Y X + e := by
      filter_upwards [hjA] with X hX
      have y0 := mul_nonneg hA (zero_le_one.trans (Y1 X))
      by_cases hXU : X ∈ U
      · rw [indicator_of_notMem (by simpa using hXU)]; linarith
      · rw [indicator_of_mem (by simpa using hXU)]
        have := (abs_le.mp (near X hXU j hj)).1
        linarith [hmin j hj]
    have h2 := integral_mono_ae (((integrable_const (1:ℝ)).indicator hUm.compl).const_mul (D i₀))
      ((iY.const_mul A).add (integrable_const e)) h1
    simp only [Pi.add_apply] at h2
    rw [integral_const_mul, integral_indicator_const (1:ℝ) hUm.compl, integral_add (iY.const_mul A) (integrable_const e),
      integral_const_mul, probReal_compl_eq_one_sub hUm] at h2
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] at h2
    have h3 : A*∫ X, Y X ∂μ ≤ A*V := by gcongr
    have h4 : D i₀*(1/2) ≤ D i₀*(1-μ.real U) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have d2 : |D i₀| ≤ 2*A*V+2 := by
    rw [abs_le]; refine ⟨?_, d1⟩
    obtain ⟨X, hX⟩ : ∃ X, X ∉ U := by
      by_contra! hall
      have : U = univ := eq_univ_of_forall hall
      rw [this, probReal_univ] at hU; linarith
    have := (abs_le.mp (near X hX i₀ h0)).2
    linarith [hL i₀ X]
  have hpt : ∀ᵐ X ∂μ, |(⨅ i, L i X) - D i₀| ≤ e + (M*U.indicator Y X + (2*A*V+2)*U.indicator (fun _ => (1:ℝ)) X) := by
    filter_upwards [top] with X hX
    have : Nonempty ι := ⟨i₀⟩
    obtain ⟨o, ho⟩ := exists_eq_ciInf_of_finite (f := fun i => L i X)
    have b1 : ⨅ i, L i X ≤ L i₀ X := ciInf_le ⟨0, forall_mem_range.mpr fun i => hL i X⟩ i₀
    by_cases hXU : X ∈ U
    · rw [indicator_of_mem hXU, indicator_of_mem hXU, mul_one]
      have b2 := hX i₀ h0
      have b3 := hL o X
      have b4 := abs_le.mp d2
      rw [abs_le]
      constructor <;> linarith [b4.1, b4.2]
    · rw [indicator_of_notMem hXU, indicator_of_notMem hXU, mul_zero, mul_zero, add_zero, add_zero]
      have b2 := abs_le.mp (near X hXU i₀ h0)
      rw [abs_le]
      refine ⟨?_, by linarith [b2.2]⟩
      rw [← ho]
      rcases lt_or_ge (z o) δ with h | h
      · linarith [few o h X]
      · linarith [(abs_le.mp (near X hXU o h)).1, hmin o h]
  have i1 : Integrable (U.indicator Y) μ := iY.indicator hUm
  have i2 : Integrable (U.indicator fun _ => (1:ℝ)) μ := (integrable_const _).indicator hUm
  have h1 := norm_integral_le_of_norm_le (f := fun X => (⨅ i, L i X) - D i₀) ((integrable_const (μ := μ) e).add
    ((i1.const_mul M).add (i2.const_mul (2*A*V+2)))) hpt
  simp only [Pi.add_apply] at h1
  rw [integral_sub iV (integrable_const _), integral_add (integrable_const _) (by fun_prop),
    integral_add (i1.const_mul M) (i2.const_mul _), integral_const_mul, integral_const_mul,
    integral_indicator_const (1:ℝ) hUm] at h1
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] at h1
  have h2 := cut_mean hUm iY2 ht iY
  have h3 : ∫ X, U.indicator Y X ∂μ ≤ t*V + e/t := h2.trans (by gcongr)
  have h4 : M*∫ X, U.indicator Y X ∂μ ≤ M*(t*V + e/t) := by gcongr
  have h5 : (2*A*V+2)*μ.real U ≤ (2*A*V+2)*e := by gcongr
  exact h1.trans (by linarith)

end OracleCount.HoldOut
