module

public import WeakTrend.Upper
public import WeakTrend.Lower
public import WeakTrend.TwoPoint
import Mathlib.Tactic

/-! # Weak trends: the ratio tends to five

For the densities 1 ± b_n(x-1/2) with √n b_n → 0 the free oracle has the risk (1/60+o(1)) b_n²
(`oracle_limit`), one bin has the risk b_n²/12 (`one_risk`) and no estimator does better for both
signs (`two_point`). So the best worst ratio of the risks tends to five (`ratio_five`). -/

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

theorem weak_zero (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0)) :
    Tendsto (fun n => |b n|) atTop (𝓝 0) := by
  have h := hb.abs
  rw [abs_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ h
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_sqrt.mpr (by exact_mod_cast hn))

theorem weak_sq (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ) * b n ^ 2) atTop (𝓝 0) := by
  have h := hb.pow 2
  rw [zero_pow two_ne_zero] at h
  exact h.congr fun n => by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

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

/-- The error in the comparison of the two signs. -/
theorem sep_zero (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (1+b n ^ 2/12)^n - 1) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.exp ((n:ℝ) * b n ^ 2) - 1) atTop (𝓝 0) := by
    have := (Real.continuous_exp.tendsto 0).comp (weak_sq hb)
    simpa using this.sub_const 1
  refine squeeze_zero (fun n => sub_nonneg.mpr (one_le_pow₀ (by
    linarith [sq_nonneg (b n)]))) (fun n => ?_) h1
  have h2 : 1 + b n ^ 2/12 ≤ Real.exp (b n ^ 2) := by
    linarith [Real.add_one_le_exp (b n ^ 2), sq_nonneg (b n)]
  rw [Real.exp_natCast_mul]
  gcongr

/-! ### The theorem -/

/-- The worst ratio of the risk of an estimator to the risk of the oracle, over both signs. -/
def worstRatio {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (b : ℝ) {n : ℕ}
    (q : (Fin n → ℝ) → Ω → ℝ → ℝ) : ℝ≥0∞ :=
  max (estRisk P (wline b) q / ENNReal.ofReal (oracleRisk (wline b) n))
    (estRisk P (wline (-b)) q / ENNReal.ofReal (oracleRisk (wline (-b)) n))

/-- The risk of the oracle for both signs, with a relative error. -/
theorem both_signs (h0 : ∀ n, b n ≠ 0) (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop, ∀ s ∈ ({b n, -b n} : Set ℝ),
      (1/60-η)*b n ^ 2 < oracleRisk (wline s) n ∧ oracleRisk (wline s) n < (1/60+η)*b n ^ 2 := by
  have h1 := oracle_limit h0 hb
  have h2 := oracle_limit (b := fun n => -b n) (fun n => neg_ne_zero.mpr (h0 n)) (by
    simpa using hb.neg)
  filter_upwards [h1.eventually_const_lt (show 1/60-η < 1/60 by linarith),
    h1.eventually_lt_const (show 1/60 < 1/60+η by linarith),
    h2.eventually_const_lt (show 1/60-η < 1/60 by linarith),
    h2.eventually_lt_const (show 1/60 < 1/60+η by linarith)] with n a1 a2 a3 a4
  have hb2 : 0 < b n ^ 2 := by have := h0 n; positivity
  rw [neg_sq] at a3 a4
  rw [lt_div_iff₀ hb2] at a1 a3
  rw [div_lt_iff₀ hb2] at a2 a4
  rintro s (rfl | rfl)
  · exact ⟨a1, a2⟩
  · exact ⟨a3, a4⟩

/-- **No estimator has a worst ratio below 5 - ε.** The bound is uniform over all estimators and
seeds. -/
theorem ratio_lower (h0 : ∀ n, b n ≠ 0) (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (q : (Fin n → ℝ) → Ω → ℝ → ℝ), Est q →
      ENNReal.ofReal (5-ε) ≤ worstRatio P (b n) q := by
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1/4 ∧ 400*η ≤ ε :=
    ⟨min (1/4) (ε/400), by positivity, min_le_left _ _, by
      have := min_le_right (1/4:ℝ) (ε/400); linarith⟩
  filter_upwards [both_signs h0 hb hη0, (sep_zero hb).eventually_lt_const (sq_pos_of_pos hη0),
    (weak_zero hb).eventually_lt_const (show (0:ℝ) < 2 by norm_num)] with n h1 h2 h3
  intro Ω _ P _ q hq
  have hb2 : 0 < b n ^ 2 := by have := h0 n; positivity
  have h4 := two_point (P := P) h3 hq hη0
  have h5 : ((1+b n ^ 2/12)^n - 1)/η ≤ η := by rw [div_le_iff₀ hη0, ← sq]; exact h2.le
  have key (s : ℝ) (hs : s ∈ ({b n, -b n} : Set ℝ))
      (h : ENNReal.ofReal (b n ^ 2/12*(1 - (((1+b n ^ 2/12)^n - 1)/η + η))) ≤ estRisk P (wline s) q) :
      ENNReal.ofReal (5-ε) ≤ estRisk P (wline s) q / ENNReal.ofReal (oracleRisk (wline s) n) := by
    obtain ⟨a1, a2⟩ := h1 s hs
    by_cases hR : 0 < oracleRisk (wline s) n
    · rw [ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hR).ne') (.inl ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_mul' hR.le]
      refine (ENNReal.ofReal_le_ofReal ?_).trans h
      have a3 : b n ^ 2/12*(1-2*η) ≤ b n ^ 2/12*(1 - (((1+b n ^ 2/12)^n - 1)/η + η)) := by
        gcongr; linarith
      refine le_trans ?_ a3
      rcases le_total (5-ε) 0 with h6 | h6
      · exact (mul_nonpos_of_nonpos_of_nonneg h6 hR.le).trans
          (mul_nonneg (by positivity) (by linarith))
      · calc (5-ε)*oracleRisk (wline s) n ≤ (5-ε)*((1/60+η)*b n ^ 2) := by gcongr
          _ = b n ^ 2*((5-ε)*(1/60+η)) := by ring
          _ ≤ b n ^ 2*((1-2*η)/12) := by
            gcongr
            nlinarith [mul_pos hε hη0]
          _ = _ := by ring
    · rw [ENNReal.ofReal_of_nonpos (not_lt.mp hR)]
      have h7 : 0 < estRisk P (wline s) q := by
        refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos (by positivity) ?_)) h
        linarith
      rw [ENNReal.div_zero h7.ne']; exact le_top
  rcases le_max_iff.mp h4 with h | h
  · exact (key _ (by simp) h).trans (le_max_left _ _)
  · exact (key _ (by simp) h).trans (le_max_right _ _)

/-- **One bin has a worst ratio at most 5 + ε.** -/
theorem ratio_upper (h0 : ∀ n, b n ≠ 0) (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P],
      worstRatio P (b n) (fun (_ : Fin n → ℝ) _ _ => 1) ≤ ENNReal.ofReal (5+ε) := by
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1/120 ∧ 1200*η ≤ ε :=
    ⟨min (1/120) (ε/1200), by positivity, min_le_left _ _, by
      have := min_le_right (1/120:ℝ) (ε/1200); linarith⟩
  filter_upwards [both_signs h0 hb hη0,
    (weak_zero hb).eventually_lt_const (show (0:ℝ) < 2 by norm_num)] with n h1 h3
  intro Ω _ P _
  have hb2 : 0 < b n ^ 2 := by have := h0 n; positivity
  have key (s : ℝ) (hs : s ∈ ({b n, -b n} : Set ℝ)) (h : |s| < 2) (hs2 : s^2 = b n ^ 2) :
      estRisk P (wline s) (fun (_ : Fin n → ℝ) _ _ => 1) / ENNReal.ofReal (oracleRisk (wline s) n) ≤
        ENNReal.ofReal (5+ε) := by
    obtain ⟨a1, a2⟩ := h1 s hs
    have hR : 0 < oracleRisk (wline s) n := lt_trans (mul_pos (by linarith) hb2) a1
    rw [one_risk h, ← ENNReal.ofReal_div_of_pos hR, hs2]
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hR).mpr ?_)
    calc b n ^ 2/12 ≤ b n ^ 2*((5+ε)*(1/60-η)) := by
          rw [div_eq_mul_one_div]; gcongr; nlinarith
      _ = (5+ε)*((1/60-η)*b n ^ 2) := by ring
      _ ≤ _ := by gcongr
  exact max_le (key _ (by simp) h3 rfl) (key _ (by simp) (by rwa [abs_neg]) (neg_sq _))

/-- **Weak trends.** The best worst ratio over all estimators tends to five. -/
theorem ratio_five (h0 : ∀ n, b n ≠ 0) (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    Tendsto (fun n => ⨅ q : {q : (Fin n → ℝ) → Ω → ℝ → ℝ // Est q}, worstRatio P (b n) q.1)
      atTop (𝓝 5) := by
  have e5 : (5:ℝ≥0∞) = ENNReal.ofReal 5 := by norm_num
  have hc : Tendsto (fun ε : ℝ => ENNReal.ofReal (5-ε)) (𝓝 0) (𝓝 5) := by
    rw [e5]
    exact ENNReal.tendsto_ofReal (by simpa using (tendsto_id (x := 𝓝 (0:ℝ))).const_sub 5)
  have hc' : Tendsto (fun ε : ℝ => ENNReal.ofReal (5+ε)) (𝓝 0) (𝓝 5) := by
    rw [e5]
    exact ENNReal.tendsto_ofReal (by simpa using (tendsto_id (x := 𝓝 (0:ℝ))).const_add 5)
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨ε, h1, h2⟩ := (((hc.mono_left nhdsWithin_le_nhds).eventually_const_lt ha).and hp).exists
    filter_upwards [ratio_lower h0 hb h2] with n h3
    exact h1.trans_le (le_iInf fun q => h3 Ω P q.1 q.2)
  · obtain ⟨ε, h1, h2⟩ := (((hc'.mono_left nhdsWithin_le_nhds).eventually_lt_const ha).and hp).exists
    filter_upwards [ratio_upper h0 hb h2] with n h3
    exact ((iInf_le _ ⟨fun _ _ _ => 1, measurable_const⟩).trans (h3 Ω P)).trans_lt h1

end OracleCount.WeakTrend
