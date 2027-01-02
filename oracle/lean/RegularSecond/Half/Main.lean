module

public import RegularSecond.Half.Noise
public import RegularSecond.Shared.Slope

/-! # The upper bound in $H^{3/2}$

A log-moment of order 1/6 caps the gain at the scale $n^{-5/6}\sqrt{\log n}$. The last shell is at
log-distance about $n^{6/7}$. -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ}

/-- The number of shells. -/
theorem exists_shells {n : ℕ} (hn : 81 ≤ n) : ∃ K : ℕ, (n:ℝ) ^ (6/7 : ℝ) ≤ 2 ^ K ∧
    (2:ℝ) ^ K ≤ 2 * (n:ℝ) ^ (6/7 : ℝ) ∧ (K:ℝ) ≤ 3 * log n := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨m, h1, h2⟩ := exists_nat_pow_near (one_le_rpow hn1 (show (0:ℝ) ≤ 6/7 by norm_num))
    (one_lt_two (α := ℝ))
  refine ⟨m + 1, h2.le, by rw [pow_succ]; linarith, ?_⟩
  have h3 : (2:ℝ) ^ m ≤ n := h1.trans (rpow_le_self_of_one_le hn1 (by norm_num))
  have h4 := log_le_log (by positivity) h3
  rw [log_pow] at h4
  have h5 : 1 ≤ log n := by
    rw [← log_exp 1]
    refine log_le_log (exp_pos _) (exp_one_lt_d9.le.trans ?_)
    have : (81:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  push_cast
  nlinarith [log_two_gt_d9, (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

/-- All terms of the noise bound are of order $n^{-5/6}\sqrt{\log n}$. -/
theorem rate_le {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) {n K : ℕ} (hn : 81 ≤ n)
    (hlog : log n ≤ (n:ℝ) ^ (1/98 : ℝ)) (h1 : (n:ℝ) ^ (6/7 : ℝ) ≤ 2 ^ K)
    (h2 : (2:ℝ) ^ K ≤ 2 * (n:ℝ) ^ (6/7 : ℝ)) :
    C * √(log n) / (n * √(c * (n:ℝ) ^ (-(1/3) : ℝ))) +
      C * (log n * (2 ^ K * log n) ^ (1/6 : ℝ)) / n +
      C * 2 ^ K / (n ^ 3 * (c * (n:ℝ) ^ (-(1/3) : ℝ))) + C / 2 ^ K +
      C * 2 ^ K / n ^ 4 * (1 / (n * (c * (n:ℝ) ^ (-(1/3) : ℝ)))) + 2 / n ≤
      (C / √c + 2 * C + 2 * C / c + C + 2 * C / c + 2) * scale n := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0:ℝ) < n := by linarith
  have hL1 : 1 ≤ log n := by
    rw [← log_exp 1]
    refine log_le_log (exp_pos _) (exp_one_lt_d9.le.trans ?_)
    have : (81:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hL : 0 < log n := by linarith
  have hsL : 1 ≤ √(log n) := one_le_sqrt.mpr hL1
  set x := (n:ℝ) ^ (-(5/6) : ℝ)
  have hx : 0 < x := by positivity
  have hxs : x ≤ scale n := le_mul_of_one_le_right hx.le hsL
  have p (a : ℝ) (ha : a ≤ -(5/6)) : (n:ℝ) ^ a ≤ x := rpow_le_rpow_of_exponent_le hn1 ha
  have h2' : (2:ℝ) ^ K ≤ 2 * n :=
    h2.trans (by gcongr; exact rpow_le_self_of_one_le hn1 (by norm_num))
  have hs : 0 < √c := sqrt_pos.mpr hc
  have t1 : C * √(log n) / (n * √(c * (n:ℝ) ^ (-(1/3) : ℝ))) = C / √c * scale n := by
    have e : (n:ℝ) * √((n:ℝ) ^ (-(1/3) : ℝ)) * x = 1 := by
      rw [sqrt_eq_rpow, ← rpow_mul hn0.le]
      nth_rewrite 1 [← rpow_one (n:ℝ)]
      rw [← rpow_add hn0, ← rpow_add hn0]; norm_num
    rw [sqrt_mul hc.le, scale]
    have h3 : 0 < √((n:ℝ) ^ (-(1/3) : ℝ)) := by positivity
    change _ = C / √c * (x * _)
    rw [div_eq_iff (by positivity)]
    calc _ = C * √(log n) * (n * √((n:ℝ) ^ (-(1/3) : ℝ)) * x) := by rw [e, mul_one]
      _ = _ := by field_simp
  have t2 : C * (log n * (2 ^ K * log n) ^ (1/6 : ℝ)) / n ≤ 2 * C * scale n := by
    have e1 : (2 ^ K * log n) ^ (1/6 : ℝ) ≤ 2 * (n:ℝ) ^ (13/84 - 1/98 : ℝ) := by
      calc _ ≤ (2 * (n:ℝ) ^ (6/7 : ℝ) * (n:ℝ) ^ (1/98 : ℝ)) ^ (1/6 : ℝ) := by gcongr
        _ = 2 ^ (1/6 : ℝ) * (n:ℝ) ^ (13/84 - 1/98 : ℝ) := by
          rw [mul_assoc, ← rpow_add hn0, mul_rpow (by norm_num) (by positivity),
            ← rpow_mul hn0.le]
          norm_num
        _ ≤ _ := by
          gcongr
          exact rpow_le_self_of_one_le (by norm_num) (by norm_num)
    have e2 : log n * (2 ^ K * log n) ^ (1/6 : ℝ) / n ≤ 2 * x := by
      calc _ ≤ (n:ℝ) ^ (1/98 : ℝ) * (2 * (n:ℝ) ^ (13/84 - 1/98 : ℝ)) / n := by gcongr
        _ = 2 * (n:ℝ) ^ (13/84 - 1 : ℝ) := by
          have : (n:ℝ) ^ (13/84 - 1 : ℝ) =
              (n:ℝ) ^ (1/98 : ℝ) * (n:ℝ) ^ (13/84 - 1/98 : ℝ) / n := by
            rw [← rpow_add hn0, ← rpow_sub_one hn0.ne']; norm_num
          rw [this]; ring
        _ ≤ _ := by gcongr; exact p _ (by norm_num)
    calc _ = C * (log n * (2 ^ K * log n) ^ (1/6 : ℝ) / n) := by ring
      _ ≤ C * (2 * scale n) := by gcongr; linarith
      _ = _ := by ring
  have g1 : 1 / ((n:ℝ) * (c * (n:ℝ) ^ (-(1/3) : ℝ))) = 1 / c * (n:ℝ) ^ (-(2/3) : ℝ) := by
    have : (n:ℝ) * (n:ℝ) ^ (-(1/3) : ℝ) * (n:ℝ) ^ (-(2/3) : ℝ) = 1 := by
      nth_rewrite 1 [← rpow_one (n:ℝ)]
      rw [← rpow_add hn0, ← rpow_add hn0]; norm_num
    rw [div_eq_iff (by positivity)]
    calc (1:ℝ) = (n:ℝ) * (n:ℝ) ^ (-(1/3) : ℝ) * (n:ℝ) ^ (-(2/3) : ℝ) := this.symm
      _ = _ := by field_simp
  have g2 : 1 / (n:ℝ) * (n:ℝ) ^ (-(2/3) : ℝ) ≤ scale n := by
    refine le_trans (le_of_eq ?_) ((p (-(5/3)) (by norm_num)).trans hxs)
    rw [one_div, ← rpow_neg_one, ← rpow_add hn0]; norm_num
  have t3 : C * 2 ^ K / (n ^ 3 * (c * (n:ℝ) ^ (-(1/3) : ℝ))) ≤ 2 * C / c * scale n := by
    calc _ = C * 2 ^ K / n ^ 2 * (1 / (n * (c * (n:ℝ) ^ (-(1/3) : ℝ)))) := by field_simp
      _ ≤ C * (2 * n) / n ^ 2 * (1 / c * (n:ℝ) ^ (-(2/3) : ℝ)) := by rw [g1]; gcongr
      _ = 2 * C / c * (1 / n * (n:ℝ) ^ (-(2/3) : ℝ)) := by field_simp
      _ ≤ _ := by gcongr
  have t4 : C / 2 ^ K ≤ C * scale n := by
    calc _ ≤ C / (n:ℝ) ^ (6/7 : ℝ) := by gcongr
      _ = C * (n:ℝ) ^ (-(6/7) : ℝ) := by rw [rpow_neg hn0.le]; rfl
      _ ≤ _ := by gcongr; exact (p _ (by norm_num)).trans hxs
  have t5 : C * 2 ^ K / n ^ 4 * (1 / (n * (c * (n:ℝ) ^ (-(1/3) : ℝ)))) ≤
      2 * C / c * scale n := by
    calc _ ≤ C * (2 * n) / n ^ 2 * (1 / c * (n:ℝ) ^ (-(2/3) : ℝ)) := by
          rw [g1]; gcongr; norm_num [hn1]
      _ = 2 * C / c * (1 / n * (n:ℝ) ^ (-(2/3) : ℝ)) := by field_simp
      _ ≤ _ := by gcongr
  have t6 : 2 / (n:ℝ) ≤ 2 * scale n := by
    have := (p (-1) (by norm_num)).trans hxs
    rw [rpow_neg_one] at this
    rw [div_eq_mul_inv]; linarith
  rw [t1]
  linarith

theorem gain_half (hf : DensityHalf f f') (hlog : LogMoment f (1/6)) : ∃ C : ℝ,
    ∀ᶠ n : ℕ in atTop, ∀ 𝒢 ∈ ({freeGrids, fixedGrids} : Set (Set (ℝ × ℝ))),
      gain 𝒢 f n ≤ C * scale n := by
  obtain ⟨C, hC, HN⟩ := noise_bound hf hlog
  set A := ∫ t, f' t ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  let c := 1 / (2 * (A + 1))
  have hc : 0 < c := by positivity
  have hc2 : c ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨C / √c + 2 * C + 2 * C / c + C + 2 * C / c + 2, ?_⟩
  have ev1 : ∀ᶠ n : ℕ in atTop, log n ≤ (n:ℝ) ^ (1/98 : ℝ) := by
    have h1 := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/98 by norm_num)).bound one_pos
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h1] with n hn
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity :
      (0:ℝ) ≤ (n:ℝ) ^ (1/98 : ℝ))] at hn
    exact (le_abs_self _).trans hn
  have ev2 : ∀ᶠ n : ℕ in atTop, 16 / c ^ 2 ≤ (n:ℝ) ^ (1/3 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [ev1, ev2, eventually_ge_atTop 81] with n n1 n2 hn 𝒢 h𝒢
  have hs' := hf.isProbability_sample n
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0:ℝ) < n := by linarith
  obtain ⟨K, k1, k2, k3⟩ := exists_shells hn
  set H := c * (n:ℝ) ^ (-(1/3) : ℝ)
  have hH : 0 < H := by positivity
  have hH2 : 16 ≤ n * H ^ 2 := by
    have : (n:ℝ) * H ^ 2 = c ^ 2 * (n:ℝ) ^ (1/3 : ℝ) := by
      have e : (n:ℝ) ^ (1/3 : ℝ) = n * ((n:ℝ) ^ (-(1/3) : ℝ)) ^ 2 := by
        nth_rewrite 2 [← rpow_one (n:ℝ)]
        rw [← rpow_natCast, ← rpow_mul hn0.le, ← rpow_add hn0]; norm_num
      rw [e]; simp only [H]; ring
    rw [this]
    rw [div_le_iff₀ (by positivity)] at n2
    linarith
  have hnH : 1 / (n:ℝ) ≤ H := by
    rw [div_le_iff₀ hn0]
    refine abs_le_of_sq_le_sq' (a := 1) ?_ (by positivity) |>.2
    nlinarith
  have hH1 : 2 * H ≤ 1 := by
    have : (n:ℝ) ^ (-(1/3) : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    have := mul_le_mul hc2 this (by positivity) (by norm_num)
    linarith
  obtain ⟨E, e1, V, v1, v2, v3, e2⟩ := HN (n := n) (K := K) (H := H) hn hnH hH2 k3
  set R := C * √(log n) / (n * √H) + C * (log n * (2 ^ K * log n) ^ (1/6 : ℝ)) / n +
    C * 2 ^ K / (n ^ 3 * H)
  have hR : 0 ≤ R := by have := log_nonneg hn1; positivity
  set E' := toMeasurable (sampleLaw f n) E
  have hE' : MeasurableSet E' := measurableSet_toMeasurable _ _
  have hPE : (sampleLaw f n).real E' = (sampleLaw f n).real E := by
    rw [measureReal_def, measureReal_def, measure_toMeasurable]
  let ξ : (Fin n → ℝ) → ℝ := fun X => R + V X + E'.indicator (fun _ => 1 / (n * H)) X
  have i1 : Integrable (fun X => R + V X) (sampleLaw f n) := (integrable_const R).add v2
  have i2 : Integrable (E'.indicator fun _ : Fin n → ℝ => 1 / (n * H)) (sampleLaw f n) :=
    (integrable_const _).indicator hE'
  have h0 (X : Fin n → ℝ) : 0 ≤ E'.indicator (fun _ => 1 / (n * H)) X :=
    indicator_nonneg (fun _ _ => by positivity) _
  have hg := gain_le hf.toDensity (by omega) h𝒢 hH hH1 (by
    refine (bestRisk_upper hf.toDensity h𝒢 (by omega)).trans (le_of_eq ?_)
    rw [eq_div_iff (by positivity)]
    have e : (n:ℝ) ^ (-(2/3) : ℝ) * (n * (n:ℝ) ^ (-(1/3) : ℝ)) = 1 := by
      nth_rewrite 2 [← rpow_one (n:ℝ)]
      rw [← rpow_add hn0, ← rpow_add hn0]; norm_num
    calc _ = (A + 1) * (2 * c) * ((n:ℝ) ^ (-(2/3) : ℝ) * (n * (n:ℝ) ^ (-(1/3) : ℝ))) := by
          simp only [H]; ring
      _ = 1 := by rw [e]; simp only [c]; field_simp) (ξ := ξ)
    (fun X => add_nonneg (add_nonneg hR (v1 X)) (h0 X)) (i1.add i2) (fun X h a h1 h2 => by
      have hh : 0 < h := hH.trans_le h1
      by_cases hX : X ∈ E'
      · have := noise_nonneg f h a X
        have h3 : 1 / (n * h) ≤ 1 / (n * H) := by gcongr
        simp only [ξ, indicator_of_mem hX]
        have := v1 X
        linarith
      · refine (e2 X (fun h => hX (subset_toMeasurable _ _ h)) h a h1 h2).trans ?_
        simp only [ξ, indicator_of_notMem hX, add_zero, R]
        have := log_nonneg hn1
        gcongr)
  refine hg.trans (le_trans ?_ (rate_le hc hC hn n1 k1 k2))
  have hI : ∫ X, ξ X ∂sampleLaw f n = R + ∫ X, V X ∂sampleLaw f n +
      (sampleLaw f n).real E * (1 / (n * H)) := by
    simp only [ξ]
    rw [integral_add i1 i2, integral_add (integrable_const R) v2, integral_const, probReal_univ,
      one_smul, integral_indicator_const _ hE', hPE, smul_eq_mul]
  rw [hI, mul_one]
  have h4 : (sampleLaw f n).real E * (1 / (n * H)) ≤ C * 2 ^ K / n ^ 4 * (1 / (n * H)) := by
    gcongr
  simp only [R] at *
  linarith

/-- **The threshold in $H^{3/2}$, upper half.** -/
theorem threshold_upper_half : ThresholdUpperHalf := by
  intro f f' hf hlog 𝒢 h𝒢
  refine ⟨aemeasurable_bestLoss hf.toDensity h𝒢, ?_⟩
  obtain ⟨C, hC⟩ := gain_half hf hlog
  exact ⟨C, hC.mono fun n hn => hn 𝒢 h𝒢⟩

end OracleCount.RegularSecond
