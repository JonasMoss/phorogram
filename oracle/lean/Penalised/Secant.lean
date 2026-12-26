module

public import Penalised.Identity
import Mathlib.Tactic

/-! Secant bounds for values of approximate optimisers. No minimiser
selection, derivative of finite optima, or uniform convergence is required. -/

open Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

private theorem slope_at_zero {H : ℝ → ℝ} {c : ℝ} :
    HasDerivAt H c 0 ↔ Tendsto (fun q => (H q - H 0) / q) (𝓝[≠] 0) (𝓝 c) := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, smul_eq_mul, div_eq_inv_mul]

private theorem small_tilt : ∀ᶠ q : ℝ in 𝓝 0, |q| ≤ 1/2 :=
  (continuous_abs.continuousAt.tendsto.eventually_lt_const
    (show |(0 : ℝ)| < 1/2 by norm_num)).mono fun _ h => h.le

/-- A pointwise limit of tilted values plus differentiability at zero
identifies any sequence of near-optimal untilted losses. -/
theorem secant_limit {F : ℕ → ℝ → ℝ} {H : ℝ → ℝ} {c : ℝ} {L d : ℕ → ℝ}
    (hF : ∀ q : ℝ, |q| ≤ 1/2 → Tendsto (fun n => F n q) atTop (𝓝 (H q)))
    (hH : HasDerivAt H c 0) (hd : Tendsto d atTop (𝓝 0))
    (hL : ∀ n (q : ℝ), |q| ≤ 1/2 → F n q ≤ F n 0 + d n + q * L n) :
    Tendsto L atTop (𝓝 c) := by
  have hs := slope_at_zero.mp hH
  have ht (q : ℝ) (hq : |q| ≤ 1/2) :
      Tendsto (fun n => F n q - F n 0 - d n) atTop (𝓝 (H q - H 0)) := by
    simpa using ((hF q hq).sub (hF 0 (by norm_num))).sub hd
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro x hx
    have hq : ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q := self_mem_nhdsWithin
    obtain ⟨q, hp, hb, h⟩ := (hq.and ((small_tilt.filter_mono nhdsWithin_le_nhds).and
      ((hs.mono_left (nhdsGT_le_nhdsNE 0)).eventually_const_lt hx))).exists
    filter_upwards [(ht q hb).eventually_const_lt ((lt_div_iff₀ hp).mp h)] with n hn
    exact (mul_lt_mul_iff_left₀ hp).mp (show x*q < L n*q by linarith [hL n q hb])
  · intro x hx
    have hq : ∀ᶠ q : ℝ in 𝓝[<] 0, q < 0 := self_mem_nhdsWithin
    obtain ⟨q, hp, hb, h⟩ := (hq.and ((small_tilt.filter_mono nhdsWithin_le_nhds).and
      ((hs.mono_left (nhdsLT_le_nhdsNE 0)).eventually_lt_const hx))).exists
    filter_upwards [(ht q hb).eventually_const_lt ((div_lt_iff_of_neg hp).mp h)] with n hn
    exact (mul_lt_mul_iff_left₀ (neg_pos.mpr hp)).mp (show L n*(-q) < x*(-q) by linarith [hL n q hb])

/-- A quadratic pointwise error transfers the derivative of a surrogate
value back to the original value. -/
theorem hasDerivAt_of_quadratic_gap {H J : ℝ → ℝ} {c K : ℝ}
    (hJ : HasDerivAt J c 0)
    (hgap : ∀ᶠ q in 𝓝 (0:ℝ), |H q - J q| ≤ K * q^2) : HasDerivAt H c 0 := by
  have hzero : H 0 = J 0 := by
    have h := hgap.self_of_nhds
    simpa [sub_eq_zero] using h
  have hsmall : Tendsto (fun q : ℝ => K * |q|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_abs.tendsto (0:ℝ)).const_mul K).mono_left
      (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  have he : Tendsto (fun q => (H q - J q)/q) (𝓝[≠] 0) (𝓝 0) := by
    have hbound : ∀ᶠ q in 𝓝[≠] (0:ℝ), |(H q - J q)/q| ≤ K * |q| := by
      filter_upwards [hgap.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q h hn
      rw [abs_div, div_le_iff₀ (abs_pos.mpr (show q ≠ 0 from hn)), mul_assoc, ← sq, sq_abs]
      exact h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hsmall.neg) hsmall
    · exact hbound.mono fun _ h => (abs_le.mp h).1
    · exact hbound.mono fun _ h => (abs_le.mp h).2
  apply slope_at_zero.mpr
  simpa [hzero, ← add_div] using he.add (slope_at_zero.mp hJ)

end OracleCount.Penalised.Local
