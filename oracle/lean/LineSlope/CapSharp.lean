module

public import LineSlope.DataCap

/-! # One rule for all densities on the line

`line_data_cap`: with the bound from the data, all minimizers of the criterion with a consistent
slope have the risk of the oracle, for every density in H¹(ℝ).

`exists_line_rule`: a measurable rule for every measurable slope. `line_rule`: one rule, written
down without f, that is sharp for every density in H¹(ℝ). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineSlope
open GeneralPilot SharpRisk LineRisk FrequencyRule
variable {f : ℝ → ℝ} {n : ℕ}

/-! ### Means -/

private theorem env_linear (a T κ δ ε c J R r ω t o y v' v e N d : ℝ) :
    lineEnv a T κ δ ε c J R r ω t o y v' v e N d = lineEnv a T κ δ ε c J R r ω t 0 0 0 0 0 0 0 +
      ((1 + κ) * T ^ 2 * o + (1 + κ) * κ * y + 4 * (1 + κ) * v' + 16 * δ * a * v +
        ((1 + κ) * (3 * c / κ) + 18 / δ * (1 + 1 / ε)) * e +
        ((1 + κ) * (3 * c / κ) + 18 / δ * (1 + 1 / ε) + 6 / δ * (1 + √T)) * N +
        ((1 + κ) * (c / κ) / √T + 6 / δ * ε) * d) := by
  unfold lineEnv; ring

private theorem env_mean {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    {o y v' v e N d : (Fin n → ℝ) → ℝ} (i1 : Integrable o μ) (i2 : Integrable y μ)
    (i3 : Integrable v' μ) (i4 : Integrable v μ) (i5 : Integrable e μ) (i6 : Integrable N μ)
    (i7 : Integrable d μ) (a T κ δ ε c J R r ω t : ℝ) :
    Integrable (fun X => lineEnv a T κ δ ε c J R r ω t (o X) (y X) (v' X) (v X) (e X) (N X) (d X)) μ ∧
      ∫ X, lineEnv a T κ δ ε c J R r ω t (o X) (y X) (v' X) (v X) (e X) (N X) (d X) ∂μ =
        lineEnv a T κ δ ε c J R r ω t (∫ X, o X ∂μ) (∫ X, y X ∂μ) (∫ X, v' X ∂μ) (∫ X, v X ∂μ)
          (∫ X, e X ∂μ) (∫ X, N X ∂μ) (∫ X, d X ∂μ) := by
  simp_rw [env_linear a T κ δ ε c J R r ω t (o _),
    env_linear a T κ δ ε c J R r ω t (∫ X, o X ∂μ)]
  set a1 := (1 + κ) * T ^ 2
  set a2 := (1 + κ) * κ
  set a3 := 4 * (1 + κ)
  set a4 := 16 * δ * a
  set a5 := (1 + κ) * (3 * c / κ) + 18 / δ * (1 + 1 / ε)
  set a6 := a5 + 6 / δ * (1 + √T)
  set a7 := (1 + κ) * (c / κ) / √T + 6 / δ * ε
  have j1 : Integrable (fun X => a1 * o X) μ := i1.const_mul _
  have j2 : Integrable (fun X => a2 * y X) μ := i2.const_mul _
  have j3 : Integrable (fun X => a3 * v' X) μ := i3.const_mul _
  have j4 : Integrable (fun X => a4 * v X) μ := i4.const_mul _
  have j5 : Integrable (fun X => a5 * e X) μ := i5.const_mul _
  have j6 : Integrable (fun X => a6 * N X) μ := i6.const_mul _
  have j7 : Integrable (fun X => a7 * d X) μ := i7.const_mul _
  have l2 : Integrable (fun X => a1 * o X + a2 * y X) μ := j1.add j2
  have l3 : Integrable (fun X => a1 * o X + a2 * y X + a3 * v' X) μ := l2.add j3
  have l4 : Integrable (fun X => a1 * o X + a2 * y X + a3 * v' X + a4 * v X) μ := l3.add j4
  have l5 : Integrable (fun X => a1 * o X + a2 * y X + a3 * v' X + a4 * v X + a5 * e X) μ :=
    l4.add j5
  have l6 : Integrable (fun X => a1 * o X + a2 * y X + a3 * v' X + a4 * v X + a5 * e X +
    a6 * N X) μ := l5.add j6
  have l7 : Integrable (fun X => a1 * o X + a2 * y X + a3 * v' X + a4 * v X + a5 * e X +
    a6 * N X + a7 * d X) μ := l6.add j7
  refine ⟨(integrable_const _).add l7, ?_⟩
  rw [integral_add (integrable_const _) l7, integral_add l6 j7, integral_add l5 j6,
    integral_add l4 j5, integral_add l3 j4, integral_add l2 j3, integral_add j1 j2]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]

/-- v and v' bound the scaled count errors at all lengths a 2^j n^{-1/3} at once, v' only those with
j ≥ T₀. -/
def LevelFamily (f : ℝ → ℝ) (a A : ℝ) (n T₀ : ℕ) (v v' : (Fin n → ℝ) → ℝ) : Prop :=
  Integrable v (sampleLaw n (tailLaw f)) ∧ Integrable v' (sampleLaw n (tailLaw f)) ∧
  (∫ X, v X ∂sampleLaw n (tailLaw f)) ≤ 2 * A ∧
  (∫ X, v' X ∂sampleLaw n (tailLaw f)) ≤ 2 * A * (1/2) ^ T₀ ∧
  ∀ᵐ X ∂sampleLaw n (tailLaw f), 0 ≤ v' X ∧ ∀ j : ℕ, (2:ℝ) ^ j ≤ √(cbrt n) →
    ∃ (S : ℝ) (D : ℝ → ℝ), 0 ≤ S ∧ ErrBound f X (a * 2 ^ j * (1 / cbrt n)) S D ∧
      cbrt n ^ 3 * (S / 2 ^ j) ≤ v X ∧ (T₀ ≤ j → cbrt n ^ 3 * (S / 2 ^ j) ≤ v' X)

/-- The count errors at all lengths a 2^j n^{-1/3} at once, with weights 2^{-j}. -/
theorem level_family (h : LineH1 f) {a : ℝ} (ha : 1 ≤ a) : ∃ A : ℝ, 0 < A ∧
    ∀ᶠ n : ℕ in atTop, ∀ T₀ : ℕ, ∃ v v' : (Fin n → ℝ) → ℝ, LevelFamily f a A n T₀ v v' := by
  obtain ⟨A, hA, hO⟩ := line_sup
  have := h.density.prob
  have hprob (n : ℕ) : IsProbabilityMeasure (sampleLaw n (tailLaw f)) := by
    unfold sampleLaw; infer_instance
  refine ⟨A, hA, ?_⟩
  have hsm : Tendsto (fun n : ℕ => 3 * (a / √(cbrt n)) * ((∫ x, f x ^ 2) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => a / √(cbrt n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp FrequencyRule.cbrt_tendsto)
    simpa using (h1.const_mul 3).mul_const ((∫ x, f x ^ 2) + 1)
  filter_upwards [eventually_ge_atTop 2, hsm.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)]
    with n hn hw T₀
  have hT := cbrt_ge_one (by omega : 1 ≤ n)
  have hc := cbrt_cube n
  set T := cbrt n
  have hT0 : 0 < T := by linarith
  have hx : 0 < √T := by positivity
  have hxx : √T * √T = T := Real.mul_self_sqrt hT0.le
  have hG : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hex (j : ℕ) : ∃ S : (Fin n → ℝ) → ℝ, Integrable S (sampleLaw n (tailLaw f)) ∧
      (∀ X, 0 ≤ S X) ∧ (∫ X, S X ∂sampleLaw n (tailLaw f)) ≤ A / n ∧
      ∀ᵐ X ∂sampleLaw n (tailLaw f), (2:ℝ) ^ j ≤ √T →
        ∃ D, ErrBound f X (a * 2 ^ j * (1 / T)) (S X) D := by
    by_cases hj : (2:ℝ) ^ j ≤ √T
    · obtain ⟨S, h1, h2, h3, h4⟩ := hO h n hn (a * 2 ^ j * (1 / T)) (by positivity) (by
        refine le_trans ?_ hw.le
        have : a * 2 ^ j * (1 / T) ≤ a / √T := by
          rw [mul_one_div, div_le_div_iff₀ hT0 hx]
          calc a * 2 ^ j * √T ≤ a * √T * √T := by gcongr
            _ = a * T := by rw [mul_assoc, hxx]
        gcongr)
      exact ⟨S, h1, h2, h3, h4.mono fun X hX _ => hX⟩
    · refine ⟨fun _ => 0, integrable_const _, fun _ => le_rfl, ?_, ae_of_all _ fun X h => (hj h).elim⟩
      rw [integral_zero]; positivity
  choose S h1 h2 h3 h4 using hex
  set K := Nat.log 2 ⌊√T⌋₊ + 1
  have mean (s : Finset ℕ) : Integrable (fun X => T ^ 3 * ∑ j ∈ s, S j X / 2 ^ j)
      (sampleLaw n (tailLaw f)) ∧ ∫ X, T ^ 3 * ∑ j ∈ s, S j X / 2 ^ j ∂sampleLaw n (tailLaw f) ≤
        A * ∑ j ∈ s, (1/2 : ℝ) ^ j := by
    have hi := integrable_finsetSum s fun j _ => (h1 j).div_const ((2:ℝ) ^ j)
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul, integral_finsetSum _ fun j _ => (h1 j).div_const _, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [integral_div]
    have h5 := h3 j
    rw [hc] at h5
    calc _ ≤ T ^ 3 * (A / T ^ 3 / 2 ^ j) := by gcongr
      _ = _ := by rw [one_div, inv_pow]; field_simp
  have hK (j : ℕ) (hj : (2:ℝ) ^ j ≤ √T) : j < K := by
    refine Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) (Nat.le_floor ?_))
    exact_mod_cast hj
  have hterm (X : Fin n → ℝ) (j : ℕ) : 0 ≤ S j X / 2 ^ j := div_nonneg (h2 j X) (by positivity)
  refine ⟨fun X => T ^ 3 * ∑ j ∈ Finset.range K, S j X / 2 ^ j,
    fun X => T ^ 3 * ∑ j ∈ Finset.Ico T₀ K, S j X / 2 ^ j, (mean _).1, (mean _).1, ?_, ?_, ?_⟩
  · refine (mean _).2.trans ?_
    have := mul_le_mul_of_nonneg_left (sum_geometric_two_le K) hA.le
    linarith
  · refine (mean _).2.trans ?_
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [pow_add]
    rw [← Finset.mul_sum]
    calc _ ≤ A * ((1/2) ^ T₀ * 2) := by gcongr; exact sum_geometric_two_le _
      _ = _ := by ring
  filter_upwards [ae_all_iff.mpr h4] with X hX
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hterm X j), fun j hj => ?_⟩
  obtain ⟨D, hD⟩ := hX j hj
  refine ⟨S j X, D, h2 j X, hD, ?_, fun hjT => ?_⟩
  · exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => S j X / 2 ^ j)
      (fun j _ => hterm X j) (Finset.mem_range.mpr (hK j hj))) (by positivity)
  · exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => S j X / 2 ^ j)
      (fun j _ => hterm X j) (Finset.mem_Ico.mpr ⟨hjT, hK j hj⟩)) (by positivity)

/-! ### The limit -/

theorem rootT_tendsto : Tendsto (fun n : ℕ => √(cbrt n)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp FrequencyRule.cbrt_tendsto

theorem pilotWidth_tendsto : Tendsto pilotWidth atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop rootT_tendsto

theorem fineWidth_tendsto : Tendsto fineWidth atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop FrequencyRule.cbrt_tendsto

/-- The mean of the noise of the pilot, times 1 + n^{1/6}, tends to zero. -/
theorem pilot_noise (h : LineH1 f) (hn : 1 ≤ n) :
    Integrable (fun X : Fin n → ℝ => ∫ x, (gaussSlope (pilotWidth n) X x -
      smoothed (pilotWidth n) (deriv f) x) ^ 2) (sampleLaw n (tailLaw f)) ∧
    ∫ X, (∫ x, (gaussSlope (pilotWidth n) X x - smoothed (pilotWidth n) (deriv f) x) ^ 2)
      ∂sampleLaw n (tailLaw f) ≤ slopeConst / √(cbrt n) ^ 3 := by
  have hT := cbrt_ge_one hn
  have hx : 0 < √(cbrt n) := by positivity
  obtain ⟨h1, h2⟩ := slope_noise h (by omega : 0 < n) (by unfold pilotWidth; positivity)
    (b := pilotWidth n)
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  have h3 : √(cbrt n) ^ 2 = cbrt n := Real.sq_sqrt (by linarith)
  have h4 : (n:ℝ) = √(cbrt n) ^ 6 := by
    rw [show 6 = 2 * 3 by norm_num, pow_mul, h3]; exact cbrt_cube n
  rw [pilotWidth]
  nth_rw 1 [h4]
  field_simp

/-- The scaled error of the energy has bounded mean. -/
theorem band_noise (h : LineH1 f) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    Integrable (fun X : Fin n → ℝ => cbrt n * (lineEnergy (pilotWidth n) (fineWidth n) X -
      bandEnergy (pilotWidth n) (fineWidth n) f) ^ 2) (sampleLaw n (tailLaw f)) ∧
    ∫ X : Fin n → ℝ, cbrt n * (lineEnergy (pilotWidth n) (fineWidth n) X -
      bandEnergy (pilotWidth n) (fineWidth n) f) ^ 2 ∂sampleLaw n (tailLaw f) ≤ C := by
  obtain ⟨C, hC, H⟩ := energy_error h
  refine ⟨2 * C, by positivity, fun n hn => ?_⟩
  have hT := cbrt_ge_one (by omega : 1 ≤ n)
  have hx : 1 ≤ √(cbrt n) := Real.one_le_sqrt.mpr hT
  have hxx : √(cbrt n) * √(cbrt n) = cbrt n := Real.mul_self_sqrt (by linarith)
  obtain ⟨h1, h2⟩ := H n hn (pilotWidth n) (fineWidth n) (by unfold fineWidth; positivity) (by
    unfold pilotWidth fineWidth
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith))
  refine ⟨h1.const_mul _, ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h2 (by linarith)).trans (le_of_eq ?_)
  have hT0 : 0 < cbrt n := by linarith
  rw [fineWidth, cbrt_cube n]
  set T := cbrt n
  field_simp; ring

/-- For small κ the mean of the scaled loss is at most the limit plus O(κ). -/
theorem line_cap_upper {a : ℝ} (ha : 1 ≤ a) (h : LineH1 f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ n X, MemLp (s n X) 2 volume) {E : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (he : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw n (tailLaw f), ∫ x, (s n X x - deriv f x) ^ 2 ≤ E n X)
    (hi : ∀ᶠ n in atTop, Integrable (E n) (sampleLaw n (tailLaw f)))
    (hl : Tendsto (fun n => ∫ X, E n X ∂sampleLaw n (tailLaw f)) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ Y : ℝ, ∀ κ : ℝ, 0 < κ → ∃ U : ∀ n : ℕ, (Fin n → ℝ) → ℝ,
      (∀ᶠ n in atTop, Integrable (U n) (sampleLaw n (tailLaw f))) ∧
      (∀ᶠ n in atTop, ∫ X, U n X ∂sampleLaw n (tailLaw f) ≤
        (1 + κ) * (lineLimit f + κ + κ + κ * Y) + 3 * κ) ∧
      ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw n (tailLaw f), ∀ B : Bins,
        LineSlopeRat X (lineWidth a X (s n X)) (s n X) (τ n) B →
        (1 - κ) * (cbrt n ^ 2 * lineLoss f X B) ≤ U n X := by
  have := h.density.prob
  have hprob (n : ℕ) : IsProbabilityMeasure (sampleLaw n (tailLaw f)) := by
    unfold sampleLaw; infer_instance
  obtain ⟨Y, hY0, hY⟩ := grid_second h
  obtain ⟨A, hA, hF⟩ := level_family h ha
  obtain ⟨C, hC, hd⟩ := band_noise h
  obtain ⟨ρ, ρ0, ρ1, ρ2⟩ := smoothed_near h
  set J := ∫ x, deriv f x ^ 2
  have hJ : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  have ha0 : 0 < a := by linarith
  refine ⟨Y, fun κ hκ => ?_⟩
  -- The constants.
  obtain ⟨T₀, hT₀⟩ := exists_pow_lt_of_lt_one (show 0 < κ / (8 * A) by positivity)
    (by norm_num : (1/2:ℝ) < 1)
  set M := a * (2 * A) + a ^ 4 * J
  have hM : 0 < M := by positivity
  set δ := κ / (16 * M)
  have hδ : 0 < δ := by positivity
  have hδM : 16 * δ * M = κ := by simp only [δ]; field_simp
  set ε := κ * δ / (6 * (3 + C))
  have hε : 0 < ε := by positivity
  have hεC : 2 / δ * (3 * (ε * (3 + C))) = κ := by simp only [ε]; field_simp; ring
  set c : ℝ := (2 ^ T₀) ^ 8
  have hc : 0 < c := by positivity
  let R (n : ℕ) := ∫ x, (smoothed (pilotWidth n) (deriv f) x - deriv f x) ^ 2
  let R' (n : ℕ) := ∫ x, (smoothed (fineWidth n) (deriv f) x - deriv f x) ^ 2
  let r (n : ℕ) := ∫ x, (smoothed (fineWidth n) f x - f x) ^ 2
  let ω (n : ℕ) := bandEnergy (pilotWidth n) (fineWidth n) f
  let e (n : ℕ) := ∫ X, E n X ∂sampleLaw n (tailLaw f)
  let N (n : ℕ) := slopeConst / √(cbrt n) ^ 3
  have hex (n : ℕ) : ∃ v v' : (Fin n → ℝ) → ℝ, (∀ T₀ : ℕ, ∃ v v' : (Fin n → ℝ) → ℝ,
      LevelFamily f a A n T₀ v v') → LevelFamily f a A n T₀ v v' := by
    by_cases hc : ∀ T₀ : ℕ, ∃ v v' : (Fin n → ℝ) → ℝ, LevelFamily f a A n T₀ v v'
    · obtain ⟨v, v', hv⟩ := hc T₀
      exact ⟨v, v', fun _ => hv⟩
    · exact ⟨0, 0, fun h' => (hc h').elim⟩
  choose v v' hv using hex
  let U (n : ℕ) (X : Fin n → ℝ) : ℝ := lineEnv a (cbrt n) κ δ ε c J (R n) (r n) (ω n) (τ n)
    (lineOracle f X) (cbrt n ^ 4 * lineLoss f X (cellBins (gridWidth n : ℝ) X) ^ 2) (v' n X)
    (v n X) (E n X)
    (∫ x, (gaussSlope (pilotWidth n) X x - smoothed (pilotWidth n) (deriv f) x) ^ 2)
    (cbrt n * (lineEnergy (pilotWidth n) (fineWidth n) X - ω n) ^ 2)
  let Z (n : ℕ) : ℝ := (1 + κ) * ((3 * (e n + N n + R n) + ω n + (2 + C) / √(cbrt n)) * c / κ) +
    2 / κ * (cbrt n ^ 2 * r n) + cbrt n ^ 2 * τ n +
    2 / δ * (3 * ((1 + 1 / ε) * (3 * (e n + N n + R n) + ω n) + (1 + √(cbrt n)) * N n))
  have hU : ∀ᶠ n in atTop, Integrable (U n) (sampleLaw n (tailLaw f)) ∧
      ∫ X, U n X ∂sampleLaw n (tailLaw f) ≤
        (1 + κ) * (cbrt n ^ 2 * (∫ X, lineOracle f X ∂sampleLaw n (tailLaw f)) + κ + κ * Y) +
          2 * κ + Z n := by
    filter_upwards [eventually_ge_atTop 2, hi, hF] with n hn hE hFn
    have hT := cbrt_ge_one (by omega : 1 ≤ n)
    have hT0 : 0 < cbrt n := by linarith
    obtain ⟨a1, a2, a3, a4, -⟩ := hv n hFn
    obtain ⟨b1, b2⟩ := hY n hn
    obtain ⟨c1, c2⟩ := pilot_noise h (by omega : 1 ≤ n)
    obtain ⟨d1, d2⟩ := hd n hn
    obtain ⟨m1, m2⟩ := env_mean (lineOracle_integrable h n) b1 a2 a1 hE c1 d1 a (cbrt n) κ δ ε c J
      (R n) (r n) (ω n) (τ n)
    refine ⟨m1, m2.trans_le ?_⟩
    have a5 : 4 * (2 * A * (1/2) ^ T₀) ≤ κ := by
      have := mul_le_mul_of_nonneg_left hT₀.le (by positivity : 0 ≤ 8 * A)
      rw [mul_div_cancel₀ _ (by positivity : (8 * A) ≠ 0)] at this
      linarith
    set o := ∫ X, lineOracle f X ∂sampleLaw n (tailLaw f)
    calc _ ≤ lineEnv a (cbrt n) κ δ ε c J (R n) (r n) (ω n) (τ n) o Y
          (2 * A * (1/2) ^ T₀) (2 * A) (e n) (N n) C := by
          unfold lineEnv; gcongr
      _ = (1 + κ) * (cbrt n ^ 2 * o + 4 * (2 * A * (1/2) ^ T₀) + κ * Y) + 16 * δ * M +
          2 / δ * (3 * (ε * (3 + C))) + Z n := by
          simp only [lineEnv, Z, M]; ring
      _ ≤ (1 + κ) * (cbrt n ^ 2 * o + κ + κ * Y) + κ + κ + Z n := by
          rw [hδM, hεC]; gcongr
      _ = _ := by ring
  have hZ : Tendsto Z atTop (𝓝 0) := by
    have zx := rootT_tendsto
    have zR : Tendsto R atTop (𝓝 0) := by
      have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        ((slopeBias_tendsto (measurable_deriv f) (deriv_memLp h)).comp pilotWidth_tendsto)
      rw [ENNReal.toReal_zero] at h1
      refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun _ => sq_nonneg _) ?_ h1
      filter_upwards [zx.eventually_gt_atTop 0] with n hn
      exact smoothed_slope_near h (by unfold pilotWidth; positivity)
    have zR' : Tendsto R' atTop (𝓝 0) := by
      have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        ((slopeBias_tendsto (measurable_deriv f) (deriv_memLp h)).comp fineWidth_tendsto)
      rw [ENNReal.toReal_zero] at h1
      refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun _ => sq_nonneg _) ?_ h1
      filter_upwards [FrequencyRule.cbrt_tendsto.eventually_gt_atTop 0] with n hn
      exact smoothed_slope_near h (by unfold fineWidth; positivity)
    have zω : Tendsto ω atTop (𝓝 0) := by
      have h1 := ((zR.add zR').const_mul 3)
      rw [add_zero, mul_zero] at h1
      refine squeeze_zero' (Eventually.of_forall fun n => bandEnergy_nonneg _ _ _) ?_ h1
      filter_upwards [zx.eventually_gt_atTop 0, FrequencyRule.cbrt_tendsto.eventually_gt_atTop 0] with n h2 h3
      have hd := deriv_memLp h
      have m1 := (smoothed_memLp (b := pilotWidth n) (by unfold pilotWidth; positivity)
        (measurable_deriv f) hd).1
      have m2 := (smoothed_memLp (b := fineWidth n) (by unfold fineWidth; positivity)
        (measurable_deriv f) hd).1
      have h4 := dist_three m1 hd hd m2
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero,
        add_zero] at h4
      rw [dist_comm (deriv f)] at h4
      exact h4
    have zr : Tendsto (fun n => cbrt n ^ 2 * r n) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (sq_nonneg _)
        (integral_nonneg fun _ => sq_nonneg _)) ?_ (ρ1.comp fineWidth_tendsto)
      filter_upwards [FrequencyRule.cbrt_tendsto.eventually_gt_atTop 0] with n hn
      have h1 := mul_le_mul_of_nonneg_left (ρ2 (fineWidth n) (by unfold fineWidth; positivity))
        (sq_nonneg (cbrt n))
      refine h1.trans (le_of_eq ?_)
      rw [Function.comp, ← mul_assoc, ← mul_pow, fineWidth, mul_one_div, div_self hn.ne', one_pow,
        one_mul]
    have zi : Tendsto (fun n : ℕ => 1 / √(cbrt n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop zx
    have zN : Tendsto N atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp zx)
    have zN' : Tendsto (fun n => (1 + √(cbrt n)) * N n) atTop (𝓝 0) := by
      have h1 := zN.add ((zi.pow 2).const_mul slopeConst)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [zx.eventually_gt_atTop 0] with n hn
      simp only [N]; field_simp
    have zt : Tendsto (fun n => cbrt n ^ 2 * τ n) atTop (𝓝 0) := by simpa only [cbrt_sq] using hτ
    have z1 := (((hl.add zN).add zR).const_mul 3).add zω
    have z2 := z1.add (zi.const_mul (2 + C))
    have z3 := ((((((z2.mul_const c).div_const κ).const_mul (1 + κ)).add
      (zr.const_mul (2 / κ))).add zt).add (((z1.const_mul (1 + 1 / ε)).add zN').const_mul 3
        |>.const_mul (2 / δ)))
    simp only [mul_zero, add_zero, zero_mul, zero_div] at z3
    refine z3.congr fun n => ?_
    simp only [Z, e, mul_one_div]
  refine ⟨U, hU.mono fun n hn => hn.1, ?_, ?_⟩
  · have ho := (line_sharp_risk h).2.2.2
    filter_upwards [hU, hZ.eventually_lt_const hκ,
      ho.eventually_lt_const (show lineLimit f < lineLimit f + κ by linarith)] with n h1 h2 h3
    rw [cbrt_sq] at h3
    have h4 := mul_le_mul_of_nonneg_left h3.le (by positivity : 0 ≤ 1 + κ)
    refine h1.2.trans ?_
    linarith
  filter_upwards [eventually_ge_atTop 2, he, hF] with n hn hEn hFn
  obtain ⟨-, -, -, -, hvn⟩ := hv n hFn
  filter_upwards [hEn, hvn] with X hE hX B hB
  obtain ⟨S, D, s1, s2, s3, s4⟩ := hX.2 (lineLevel X (s n X))
    ((le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num)).trans
      (lineLevel_root (by omega) X (s n X)))
  exact line_cap_sample ha h hn (hs n X) s1 s2 hκ hδ hε hE s3 hX.1 s4 hB

/-- **The oracle's constant with a bound from the data**, for every density in H¹(ℝ), every
consistent slope and every rule that picks a minimizer. The rule does not depend on f. -/
theorem line_data_cap {a : ℝ} (ha : 1 ≤ a) (h : LineH1 f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ n X, MemLp (s n X) 2 volume) {E : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (he : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw n (tailLaw f), ∫ x, (s n X x - deriv f x) ^ 2 ≤ E n X)
    (hi : ∀ᶠ n in atTop, Integrable (E n) (sampleLaw n (tailLaw f)))
    (hl : Tendsto (fun n => ∫ X, E n X ∂sampleLaw n (tailLaw f)) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hm : ∀ n, Measurable fun X => lineLoss f X (B n X))
    (hB : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw n (tailLaw f),
      LineSlopeRat X (lineWidth a X (s n X)) (s n X) (τ n) (B n X)) :
    (∀ᶠ n : ℕ in atTop, Integrable (fun X => lineLoss f X (B n X)) (sampleLaw n (tailLaw f))) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, lineLoss f X (B n X) ∂sampleLaw n (tailLaw f))
        atTop (𝓝 (lineLimit f)) := by
  obtain ⟨Y, H⟩ := line_cap_upper ha h hs he hi hl hτ
  have key {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) : ∀ᶠ n : ℕ in atTop,
      Integrable (fun X => lineLoss f X (B n X)) (sampleLaw n (tailLaw f)) ∧
      (1 - κ) * ((n:ℝ)^(2/3:ℝ) * ∫ X, lineLoss f X (B n X) ∂sampleLaw n (tailLaw f)) ≤
        (1 + κ) * (lineLimit f + κ + κ + κ * Y) + 3 * κ := by
    obtain ⟨U, u1, u2, u3⟩ := H κ hκ
    filter_upwards [u1, u2, u3, hB, eventually_ge_atTop 1] with n h1 h2 h3 h4 hn
    have hT := cbrt_ge_one hn
    have hc : 0 < (1 - κ) * cbrt n ^ 2 := mul_pos (by linarith) (by positivity)
    have h6 : ∀ᵐ X ∂sampleLaw n (tailLaw f), (1 - κ) * cbrt n ^ 2 * lineLoss f X (B n X) ≤ U n X := by
      filter_upwards [h3, h4] with X hX hX'
      rw [mul_assoc]; exact hX _ hX'
    have i1 : Integrable (fun X => (1 - κ) * cbrt n ^ 2 * lineLoss f X (B n X))
        (sampleLaw n (tailLaw f)) :=
      h1.mono' ((hm n).const_mul _).aestronglyMeasurable (h6.mono fun X hX => by
        rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc.le (lineLoss_nonneg _ _ _))])
    have hint : Integrable (fun X => lineLoss f X (B n X)) (sampleLaw n (tailLaw f)) := by
      refine (i1.const_mul ((1 - κ) * cbrt n ^ 2)⁻¹).congr (ae_of_all _ fun X => ?_)
      dsimp only
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    refine ⟨hint, le_trans ?_ h2⟩
    have h7 := integral_mono_ae i1 h1 h6
    rw [integral_const_mul] at h7
    rw [cbrt_sq, ← mul_assoc]
    exact h7
  refine ⟨(key (by norm_num : (0:ℝ) < 1/2) (by norm_num)).mono fun n hn => hn.1,
    tendsto_order.mpr ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
  · filter_upwards [(line_sharp_risk h).2.2.2.eventually_const_lt hc, hB,
      key (by norm_num : (0:ℝ) < 1/2) (by norm_num)] with n h1 h2 h3
    refine h1.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact integral_mono_ae (lineOracle_integrable h n) h3.1
      (h2.mono fun X hX => lineOracle_le f hX.1.1)
  · have h1 : ∀ᶠ κ : ℝ in 𝓝 0, (1 + κ) * (lineLimit f + κ + κ + κ * Y) + 3 * κ < (1 - κ) * c := by
      have g1 : Continuous fun κ : ℝ => (1 + κ) * (lineLimit f + κ + κ + κ * Y) + 3 * κ := by
        fun_prop
      have g2 : Continuous fun κ : ℝ => (1 - κ) * c := by fun_prop
      exact (g1.tendsto 0).eventually_lt (g2.tendsto 0) (by simpa using hc)
    have h2 : ∀ᶠ κ : ℝ in 𝓝[>] 0, κ < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
    have h3 : ∀ᶠ κ : ℝ in 𝓝[>] 0, (1 + κ) * (lineLimit f + κ + κ + κ * Y) + 3 * κ < (1 - κ) * c :=
      nhdsWithin_le_nhds h1
    have h4 : ∀ᶠ κ : ℝ in 𝓝[>] 0, 0 < κ := self_mem_nhdsWithin
    obtain ⟨κ, ⟨a1, a2⟩, a3⟩ := ((h3.and h2).and h4).exists
    filter_upwards [key a3 a2] with n hn
    exact lt_of_mul_lt_mul_left (hn.2.trans_lt a1) (by linarith)

/-! ### Rules -/

theorem measurable_pairs {k : ℝ → ℝ} (hk : Measurable k) :
    Measurable fun X : Fin n → ℝ => pairMean (fun s t => ∫ x, k (x - s) * k (x - t)) X := by
  have h1 : Measurable fun z : ℝ × ℝ => ∫ x, k (x - z.1) * k (x - z.2) := by
    have h2 : Measurable fun z : (ℝ × ℝ) × ℝ => k (z.2 - z.1.1) * k (z.2 - z.1.2) :=
      (hk.comp (measurable_snd.sub measurable_fst.fst)).mul
        (hk.comp (measurable_snd.sub measurable_fst.snd))
    exact (h2.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  unfold pairMean
  refine (Finset.measurable_fun_sum _ fun p _ => ?_).div_const _
  have h3 : Measurable fun X : Fin n → ℝ => (X p.1, X p.2) :=
    (measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2)
  exact h1.comp h3

theorem measurable_lineEnergy (n : ℕ) (p h : ℝ) : Measurable fun X : Fin n → ℝ => lineEnergy p h X := by
  have hc : Continuous fun u => bandKernel p h u := (slopeKernel_cont p).sub (slopeKernel_cont h)
  exact measurable_pairs hc.measurable

theorem measurable_lineLevel {s : (Fin n → ℝ) → ℝ → ℝ}
    (hs : Measurable fun p : (Fin n → ℝ) × ℝ => s p.1 p.2) :
    Measurable fun X => lineLevel X (s X) := by
  have h1 : Measurable fun X => lineScore X (s X) := by
    unfold lineScore
    exact ((((hs.sub (gaussSlope_joint _)).pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable.add ((measurable_lineEnergy n _ _).max measurable_const)).add_const _
  exact (Measurable.of_discrete (f := Nat.log 2)).comp
    (Nat.measurable_floor.comp (h1.pow_const (-(1/8):ℝ)))

/-- A rule may depend on a measurable level. -/
theorem measurable_switch {L : (Fin n → ℝ) → ℕ} (hL : Measurable L)
    {F : ℕ → (Fin n → ℝ) → ℝ} (hF : ∀ j, Measurable (F j)) : Measurable fun X => F (L X) X := by
  have h : Measurable fun q : ℕ × (Fin n → ℝ) => F q.1 q.2 := measurable_from_prod_countable_right hF
  exact h.comp (hL.prodMk measurable_id)

/-- **A measurable rule** with the bound from the data. -/
theorem exists_line_rule {a τ : ℝ} (ha : 1 ≤ a) (hn : 1 ≤ n) {s : (Fin n → ℝ) → ℝ → ℝ}
    (hs : Measurable fun p : (Fin n → ℝ) × ℝ => s p.1 p.2) (hL : ∀ X, MemLp (s X) 2 volume)
    (hτ : 0 < τ) :
    ∃ B : (Fin n → ℝ) → Bins, (∀ X, LineSlopeRat X (lineWidth a X (s X)) (s X) τ (B X)) ∧
      ∀ f : ℝ → ℝ, Integrable f → (Integrable fun x => f x ^ 2) →
        Measurable fun X => lineLoss f X (B X) := by
  have hT := cbrt_ge_one hn
  choose B hB hm using fun j : ℕ => exists_slope_rule hs hL
    (show 0 < a * 2 ^ j * (1 / cbrt n) by positivity) hτ
  refine ⟨fun X => B (lineLevel X (s X)) X, fun X => hB _ X, fun f hf hf2 => ?_⟩
  exact measurable_switch (F := fun j X => lineLoss f X (B j X)) (measurable_lineLevel hs)
    fun j => hm j f hf hf2

/-- **One rule for all densities.** The slope is the derivative of a normal kernel estimate with
bandwidth b n, b n → 0 and n (b n)³ → ∞, and the bins have length at most `lineWidth`. A measurable
rule B of this kind exists, and it attains the constant of the oracle for every density in H¹(ℝ). -/
theorem line_rule {a : ℝ} (ha : 1 ≤ a) {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (hb0 : Tendsto b atTop (𝓝 0)) (hb3 : Tendsto (fun n : ℕ => n * b n ^ 3) atTop atTop)
    {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
      (∀ n ≥ 1, ∀ X, LineSlopeRat X (lineWidth a X (gaussSlope (b n) X)) (gaussSlope (b n) X)
        (τ n) (B n X)) ∧
      ∀ f : ℝ → ℝ, LineH1 f →
        (∀ᶠ n : ℕ in atTop, Integrable (fun X => lineLoss f X (B n X))
          (sampleLaw n (tailLaw f))) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
          ∫ X, lineLoss f X (B n X) ∂sampleLaw n (tailLaw f)) atTop (𝓝 (lineLimit f)) := by
  have hex (n : ℕ) : ∃ B : (Fin n → ℝ) → Bins, (n ≥ 1 → ∀ X, LineSlopeRat X
      (lineWidth a X (gaussSlope (b n) X)) (gaussSlope (b n) X) (τ n) (B X)) ∧
      ∀ f : ℝ → ℝ, Integrable f → (Integrable fun x => f x ^ 2) →
        Measurable fun X => lineLoss f X (B X) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun _ => ∅, fun h => absurd h (by norm_num), fun _ _ _ => measurable_of_finite _⟩
    · obtain ⟨B, h1, h2⟩ := exists_line_rule ha hn (gaussSlope_joint (b n))
        (gaussSlope_memLp (hb n)) (hτ0 n)
      exact ⟨B, fun _ => h1, h2⟩
  choose B h1 h2 using hex
  refine ⟨B, h1, fun f h => ?_⟩
  exact line_data_cap ha h (fun n X => gaussSlope_memLp (hb n) X)
    (Eventually.of_forall fun n => ae_of_all _ fun X => le_rfl)
    ((eventually_gt_atTop 0).mono fun n hn => (slope_risk h hn (hb n)).1)
    (slope_consistent h hb hb0 hb3) hτ (fun n => h2 n f h.density.integrable h.density.sq)
    ((eventually_ge_atTop 1).mono fun n hn => ae_of_all _ (h1 n hn))

end OracleCount.LineSlope
