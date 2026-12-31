module

public import WeakTrend.Upper
public import WeakTrend.Lower
public import WeakTrend.Ratio
import Mathlib.Tactic

/-! # Weak trends: the ratio tends to five

For the densities 1 ± b_n(x-1/2) with √n b_n → 0 the free oracle has the risk (1/60+o(1)) b_n²
(`oracle_limit`), one bin has the risk b_n²/12 (`one_risk`) and no estimator does better for both
signs (`two_point`). So the best worst ratio of the risks tends to five (`ratio_five`), by
`ratio_tendsto`, which holds for any shape. -/

open MeasureTheory Set Finset Filter OracleCount.GeneralPilot
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

variable {b : ℕ → ℝ}

/-- The mean loss of the best free partition for the sample. -/
def oracleRisk (f : ℝ → ℝ) (n : ℕ) : ℝ := ∫ X, oracleLoss f X ∂sampleLaw f n

/-! ### Bounds for one sample size -/

theorem oracleRisk_le {n : ℕ} {b : ℝ} (hb : |b| < 2) (hn : 0 < n) :
    oracleRisk (wline b) n ≤ b^2/12 * (1/(1-|b|/2)^3 * (cubes n/(W n * (n:ℝ)^3))) := by
  obtain ⟨C, _, hC⟩ := oracle_risk (wline_h1 hb)
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have hW := (W_pos n).ne'
  have hc : 1-|b|/2 ≠ 0 := by linarith
  calc oracleRisk (wline b) n ≤ ∫ X, b^2/12 * (1/((1-|b|/2)^3 * (n:ℝ)^3)) * gapCubes n (lst b hn X)
        ∂sampleLaw (wline b) n := by
        refine integral_mono_ae (hC n hn).1 ((integrable_lst hb hn (gapCubes n)).const_mul _) ?_
        filter_upwards [inside_ae hb n] with X hX using oracle_upper hb hn hX
    _ = _ := by
        rw [integral_const_mul, mean_lst hb hn, tot_gapCubes]; field_simp

theorem oracleRisk_ge {n K : ℕ} {b : ℝ} (hb : |b| < 2) (hn : 0 < n) (hK : n*|b| + 1 ≤ K) :
    b^2/12 * (1/(1+|b|/2)^3 * (tot n n (nearGaps n K)/(W n * (n:ℝ)^3))) ≤ oracleRisk (wline b) n := by
  obtain ⟨C, _, hC⟩ := oracle_risk (wline_h1 hb)
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have hW := (W_pos n).ne'
  have hc : 1+|b|/2 ≠ 0 := by positivity
  calc _ = ∫ X, b^2/12 * (1/((1+|b|/2)^3 * (n:ℝ)^3)) * nearGaps n K (lst b hn X)
        ∂sampleLaw (wline b) n := by
        rw [integral_const_mul, mean_lst hb hn]; field_simp
    _ ≤ _ := by
        refine integral_mono_ae ((integrable_lst hb hn (nearGaps n K)).const_mul _) (hC n hn).1 ?_
        filter_upwards [inside_ae hb n] with X hX using oracle_lower hb hn hX hK

/-! ### Limits -/

/-- **The risk of the oracle.** -/
theorem oracle_limit (h0 : ∀ n, b n ≠ 0) (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0)) :
    Tendsto (fun n => oracleRisk (wline (b n)) n / b n ^ 2) atTop (𝓝 (1/60)) := by
  have hz := weak_zero hb
  have h2 : ∀ᶠ n in atTop, |b n| < 2 := hz.eventually_lt_const (by norm_num)
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · -- the lower bound
    let K (n : ℕ) : ℕ := ⌈n*|b n|⌉₊ + 1
    have hK1 (n : ℕ) : n*|b n| + 1 ≤ K n := by
      simp only [K]; push_cast; linarith [Nat.le_ceil (n*|b n|)]
    have hK : Tendsto (fun n : ℕ => (K n:ℝ)^2/n) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ => 2*((n:ℝ) * b n ^ 2) + 8*(n:ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using ((weak_sq hb).const_mul 2).add
          ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 8)
      refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h3
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (0:ℝ) < n := by exact_mod_cast hn
      have h4 : (K n:ℝ) ≤ n*|b n| + 2 := by
        simp only [K]; push_cast
        linarith [Nat.ceil_lt_add_one (show 0 ≤ n*|b n| by positivity)]
      rw [div_le_iff₀ hn0]
      calc (K n:ℝ)^2 ≤ (n*|b n| + 2)^2 := by gcongr
        _ ≤ 2*(n*|b n|)^2 + 8 := by nlinarith [sq_nonneg (n*|b n| - 2)]
        _ = _ := by rw [mul_pow, sq_abs]; field_simp
    have h5 : Tendsto (fun n => 1/12 * (1/(1+|b n|/2)^3 * (1/5 - (1/60-a)))) atTop
        (𝓝 (1/12 * (1/(1+0/2)^3 * (1/5 - (1/60-a))))) := by
      refine tendsto_const_nhds.mul (Tendsto.mul ?_ tendsto_const_nhds)
      exact tendsto_const_nhds.div (((hz.div_const 2).const_add 1).pow 3) (by norm_num)
    have h6 : a < 1/12 * (1/(1+0/2)^3 * (1/5 - (1/60-a))) := by norm_num; linarith
    filter_upwards [h5.eventually_const_lt h6, nearGaps_lower hK (sub_pos.mpr ha), h2,
      eventually_gt_atTop 0] with n h7 h8 h9 hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hW := W_pos n
    have hb2 : 0 < b n ^ 2 := by have := h0 n; positivity
    rw [lt_div_iff₀ hb2]
    refine lt_of_lt_of_le ?_ (oracleRisk_ge h9 hn (hK1 n))
    rw [← le_div_iff₀ (by positivity)] at h8
    have h10 : 1/(1+|b n|/2)^3 * (1/5 - (1/60-a)) ≤
        1/(1+|b n|/2)^3 * (tot n n (nearGaps n (K n))/(W n * (n:ℝ)^3)) := by gcongr
    have h11 := mul_lt_mul_of_pos_right h7 hb2
    have h12 := mul_le_mul_of_nonneg_left h10 (show 0 ≤ b n ^ 2/12 by positivity)
    linarith
  · -- the upper bound
    have h5 : Tendsto (fun n => 1/12 * (1/(1-|b n|/2)^3 * (cubes n/(W n * (n:ℝ)^3)))) atTop
        (𝓝 (1/12 * (1/(1-0/2)^3 * (1/5)))) := by
      refine tendsto_const_nhds.mul (Tendsto.mul ?_ cubes_tendsto)
      exact tendsto_const_nhds.div (((hz.div_const 2).const_sub 1).pow 3) (by norm_num)
    have h6 : 1/12 * (1/(1-0/2)^3 * (1/5)) < a := by norm_num at ha ⊢; linarith
    filter_upwards [h5.eventually_lt_const h6, h2, eventually_gt_atTop 0] with n h7 h9 hn
    have hb2 : 0 < b n ^ 2 := by have := h0 n; positivity
    rw [div_lt_iff₀ hb2]
    refine (oracleRisk_le h9 hn).trans_lt ?_
    have h11 := mul_lt_mul_of_pos_right h7 hb2
    linarith

/-! ### The theorem -/

/-- The line x - 1/2 as a shape. -/
theorem line_shape : Shape 1 fun x : ℝ => x - 1/2 :=
  ⟨fun x y => by rw [one_mul]; exact le_of_eq (by congr 1; ring), by
    have h := wline_int 1 0 1
    rw [wcdf_one, wcdf_zero] at h
    have e : ∫ x in (0:ℝ)..1, wline 1 x = 1 + ∫ x in (0:ℝ)..1, (x-1/2) := by
      unfold wline
      rw [intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop)]
      simp
    linarith⟩

theorem wline_tilt (b : ℝ) : tilt (fun x : ℝ => x - 1/2) b = wline b := rfl

theorem line_power : power (fun x : ℝ => x - 1/2) = 1/12 := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x-1/2)^3/3) ((x-1/2)^2) x := fun x => by
    refine ((((hasDerivAt_id' x).sub_const (1/2)).pow 3).div_const 3).congr_deriv ?_
    norm_num
  rw [power, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h1 x)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

/-- The worst ratio of the risk of an estimator to the risk of the oracle, over both signs. -/
def worstRatio {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (b : ℝ) {n : ℕ}
    (q : (Fin n → ℝ) → Ω → ℝ → ℝ) : ℝ≥0∞ :=
  max (estRisk P (wline b) q / ENNReal.ofReal (oracleRisk (wline b) n))
    (estRisk P (wline (-b)) q / ENNReal.ofReal (oracleRisk (wline (-b)) n))

theorem oracle_limit_neg (h0 : ∀ n, b n ≠ 0)
    (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0)) :
    Tendsto (fun n => oracleRisk (wline (-b n)) n / b n ^ 2) atTop (𝓝 (1/60)) := by
  have h2 := oracle_limit (b := fun n => -b n) (fun n => neg_ne_zero.mpr (h0 n)) (by
    simpa using hb.neg)
  simpa only [neg_sq] using h2

theorem five_eq : power (fun x : ℝ => x - 1/2)/(1/60) = 5 := by rw [line_power]; norm_num

/-- **No estimator has a worst ratio below 5 - ε.** The bound is uniform over all estimators and
seeds. -/
theorem ratio_lower (h0 : ∀ n, b n ≠ 0) (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (q : (Fin n → ℝ) → Ω → ℝ → ℝ), Est q →
      ENNReal.ofReal (5-ε) ≤ worstRatio P (b n) q := by
  have h := worst_lower line_shape (by rw [line_power]; norm_num) (by norm_num) h0 hb
    (oracle_limit h0 hb) (oracle_limit_neg h0 hb) hε
  rwa [five_eq] at h

/-- **One bin has a worst ratio at most 5 + ε.** -/
theorem ratio_upper (h0 : ∀ n, b n ≠ 0) (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P],
      worstRatio P (b n) (fun (_ : Fin n → ℝ) _ _ => 1) ≤ ENNReal.ofReal (5+ε) := by
  have h := worst_upper line_shape (by rw [line_power]; norm_num) (by norm_num) h0 hb
    (oracle_limit h0 hb) (oracle_limit_neg h0 hb) hε
  rwa [five_eq] at h

/-- **Weak trends.** The best worst ratio over all estimators tends to five. -/
theorem ratio_five (h0 : ∀ n, b n ≠ 0) (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    Tendsto (fun n => ⨅ q : {q : (Fin n → ℝ) → Ω → ℝ → ℝ // Est q}, worstRatio P (b n) q.1)
      atTop (𝓝 5) := by
  have h := ratio_tendsto line_shape (by rw [line_power]; norm_num) (by norm_num) h0 hb
    (oracle_limit h0 hb) (oracle_limit_neg h0 hb) P
  rw [five_eq, show ENNReal.ofReal 5 = 5 by norm_num] at h
  exact h

end OracleCount.WeakTrend
