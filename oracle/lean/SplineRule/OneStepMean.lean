import SplineRule.Noise

/-! # Proposition 6: the pilot is better than the spline

Whoever can estimate f^(s) in the mean can beat the rate n^(-2s/(2s+1)) of splines of order `s`, with one linear
step after the pilot. Proposition 6 of splines/learning.md.

* `oneStep_mean`: for every n and K, the mean loss is at most K^(-2s) E‖g^(s) - f^(s)‖² + s²K/n.
* `oneStep_rate`: if E‖g^(s) - f^(s)‖² → 0, there are K with n^(2s/(2s+1)) E‖h - f‖² → 0.

The pilot may depend on the sample in any way, also one that is not measurable. Means are lower integrals `∫⁻`,
which are the usual means if the integrand is measurable. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace SplineRule
variable {n s K : ℕ} {f : Fun}

/-- **Proposition 6 for fixed n and K.** -/
theorem oneStep_mean (hs : 1 ≤ s) (hK : 0 < K) (hn : 0 < n) (hd : Density f) (hf : Hs s f)
    {g : (Fin n → ℝ) → Fun} (hg : ∀ X, (∀ i, X i ∈ Ico (0:ℝ) 1) → Hs s (g X)) :
    ∫⁻ X, ENNReal.ofReal (loss f (oneStep (pieces s (equalCuts K)) X (g X))) ∂sampling f n ≤
      ENNReal.ofReal ((1 / (K:ℝ)) ^ (2 * s)) *
        ∫⁻ X, ENNReal.ofReal (loss (iteratedDeriv s f) (iteratedDeriv s (g X))) ∂sampling f n +
      ENNReal.ofReal ((s:ℝ) ^ 2 * K / n) := by
  have hfs := hf.continuousOn.square
  obtain ⟨h1, h2⟩ := noise_mean hd hfs hn (FitSpace.pieces s (equalCuts K)) (B := (s:ℝ) ^ 2 * K) (by positivity)
    fun v hv x hx => pieces_le hs hK hv hx
  set A : (Fin n → ℝ) → ℝ := fun X =>
    pair (noise (pieces s (equalCuts K)) X f) (noise (pieces s (equalCuts K)) X f)
  have hA (X) : 0 ≤ A X := intervalIntegral.integral_nonneg zero_le_one fun _ _ => mul_self_nonneg _
  calc _ ≤ ∫⁻ X, ENNReal.ofReal ((1 / (K:ℝ)) ^ (2 * s)) *
          ENNReal.ofReal (loss (iteratedDeriv s f) (iteratedDeriv s (g X))) + ENNReal.ofReal (A X)
            ∂sampling f n := by
        refine lintegral_mono_ae ?_
        filter_upwards [sampling_ae hd hfs] with X hX
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (mul_nonneg (by positivity) (loss_nonneg _ _)) (hA X)]
        exact ENNReal.ofReal_le_ofReal (oneStep_bound hs hK hX hf (hg X hX))
    _ = _ := by
        rw [lintegral_add_right' _ h1.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
        gcongr
        rw [← ofReal_integral_eq_lintegral_ofReal h1 (.of_forall hA)]
        exact ENNReal.ofReal_le_ofReal h2

/-- The choice of `K`: for d → 0 both parts of the bound are o(n^(-2s/(2s+1))). -/
theorem exists_cells (hs : 1 ≤ s) {d : ℕ → ℝ} (h0 : ∀ n, 0 ≤ d n) (hd : Tendsto d atTop (𝓝 0)) :
    ∃ K : ℕ → ℕ, (∀ n, 0 < K n) ∧ Tendsto (fun n : ℕ => (n:ℝ) ^ (2 * s / (2 * s + 1) : ℝ) *
      ((1 / (K n : ℝ)) ^ (2 * s) * d n + (s:ℝ) ^ 2 * K n / n)) atTop (𝓝 0) := by
  let q : ℕ → ℝ := fun n => √(d n + 1 / n)
  let ε : ℕ → ℝ := fun n => q n ^ (((2 * s : ℕ) : ℝ)⁻¹)
  let N : ℕ → ℝ := fun n => (n:ℝ) ^ (((2 * s + 1 : ℕ) : ℝ)⁻¹)
  have hq : Tendsto q atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => d n + 1 / (n:ℝ)) atTop (𝓝 0) := by
      simpa using hd.add tendsto_one_div_atTop_nhds_zero_nat
    simpa [Function.comp_def, q] using (Real.continuous_sqrt.tendsto 0).comp h1
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h1 : (0:ℝ) < ((2 * s : ℕ) : ℝ)⁻¹ := by positivity
    have h2 := (Real.continuousAt_rpow_const 0 _ (.inr h1.le)).tendsto.comp hq
    rwa [Real.zero_rpow h1.ne'] at h2
  have hN : Tendsto N atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun n => √(d n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hd
  have hlim : Tendsto (fun n => √(d n) + (s:ℝ) ^ 2 * (ε n + (N n)⁻¹)) atTop (𝓝 0) := by
    simpa using hsq.add ((hε.add hN.inv_tendsto_atTop).const_mul ((s:ℝ) ^ 2))
  refine ⟨fun n => ⌊ε n * N n⌋₊ + 1, fun n => Nat.succ_pos _, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun n => by have := h0 n; positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hd0 := h0 n
  have hq0 : 0 < q n := Real.sqrt_pos.mpr (by positivity)
  have hε0 : 0 < ε n := by positivity
  have hN0 : 0 < N n := by positivity
  set k : ℝ := ((⌊ε n * N n⌋₊ + 1 : ℕ) : ℝ) with hk
  have hk1 : ε n * N n < k := by rw [hk]; push_cast; exact Nat.lt_floor_add_one _
  have hk2 : k ≤ ε n * N n + 1 := by
    rw [hk]; push_cast; linarith [Nat.floor_le (mul_pos hε0 hN0).le]
  have hk0 : 0 < k := (mul_pos hε0 hN0).trans hk1
  have e1 : (n:ℝ) ^ (2 * s / (2 * s + 1) : ℝ) = N n ^ (2 * s) := by
    simp only [N]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    congr 1; push_cast; ring
  have e2 : N n ^ (2 * s) * N n = n := by
    rw [← pow_succ]; exact Real.rpow_inv_natCast_pow hn0.le (by omega)
  have e3 : ε n ^ (2 * s) = q n := Real.rpow_inv_natCast_pow hq0.le (by omega)
  have b1 : N n ^ (2 * s) * ((1 / k) ^ (2 * s) * d n) ≤ √(d n) := by
    have h1 : (N n * (1 / k)) ^ (2 * s) ≤ (1 / ε n) ^ (2 * s) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [mul_one_div, div_le_div_iff₀ hk0 hε0]; linarith
    have h2 : d n ≤ √(d n) * q n := by
      calc d n = √(d n) * √(d n) := (Real.mul_self_sqrt hd0).symm
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
          have : 0 < 1 / (n:ℝ) := by positivity
          linarith
    calc _ = (N n * (1 / k)) ^ (2 * s) * d n := by rw [mul_pow]; ring
      _ ≤ (1 / ε n) ^ (2 * s) * d n := by gcongr
      _ = d n / q n := by rw [one_div, inv_pow, e3]; ring
      _ ≤ _ := (div_le_iff₀ hq0).mpr h2
  have b2 : N n ^ (2 * s) * ((s:ℝ) ^ 2 * k / n) ≤ (s:ℝ) ^ 2 * (ε n + (N n)⁻¹) := by
    have h1 : N n ^ (2 * s) * ((s:ℝ) ^ 2 * k / n) = (s:ℝ) ^ 2 * (k / N n) := by
      rw [← e2]; field_simp
    rw [h1]
    gcongr
    rw [div_le_iff₀ hN0, add_mul, inv_mul_cancel₀ hN0.ne']; exact hk2
  rw [e1, mul_add]
  exact add_le_add b1 b2

/-- **Proposition 6.** Let `f` be a density in H^s and `g n X` in H^s a pilot made from the sample `X`, with
E‖g^(s) - f^(s)‖² → 0. Then there are numbers `K n` of equal cells such that the corrected pilot
h = g + ĝ - Pg has n^(2s/(2s+1)) E‖h - f‖² → 0. -/
theorem oneStep_rate (hs : 1 ≤ s) (hd : Density f) (hf : Hs s f) {g : (n : ℕ) → (Fin n → ℝ) → Fun}
    (hg : ∀ n X, (∀ i, X i ∈ Ico (0:ℝ) 1) → Hs s (g n X))
    (h : Tendsto (fun n => ∫⁻ X, ENNReal.ofReal (loss (iteratedDeriv s f) (iteratedDeriv s (g n X)))
      ∂sampling f n) atTop (𝓝 0)) :
    ∃ K : ℕ → ℕ, (∀ n, 0 < K n) ∧ Tendsto (fun n : ℕ => ENNReal.ofReal ((n:ℝ) ^ (2 * s / (2 * s + 1) : ℝ)) *
      ∫⁻ X, ENNReal.ofReal (loss f (oneStep (pieces s (equalCuts (K n))) X (g n X))) ∂sampling f n)
        atTop (𝓝 0) := by
  set δ : ℕ → ℝ≥0∞ := fun n => ∫⁻ X, ENNReal.ofReal (loss (iteratedDeriv s f) (iteratedDeriv s (g n X)))
    ∂sampling f n
  have h1 : Tendsto (fun n => (δ n).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  obtain ⟨K, hK, h2⟩ := exists_cells hs (fun n => ENNReal.toReal_nonneg) h1
  refine ⟨K, hK, ?_⟩
  have h3 := ENNReal.tendsto_ofReal h2
  rw [ENNReal.ofReal_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0, h.eventually_lt_const ENNReal.zero_lt_top] with n hn hfin
  rw [ENNReal.ofReal_mul (by positivity)]
  gcongr
  refine (oneStep_mean hs (hK n) hn hd hf (hg n)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hfin.ne]

end SplineRule
