module

public import SlopeBudget.Strings
public import SharpCount.UpsLimitLoss
import Mathlib.Tactic

/-! # In mean without a guard

A slope can be useless on a rare event. There the loss of a histogram on a grid with mesh at least
1/n is at most 2n + 2∫f², so an event with probability O(n^{-2}) costs o(n^{-2/3}).
`fit_mean_to`: the rule attains its limit in mean if, off such an event, the error of the slope is
at most a variable whose mean tends to zero (`MeanConsistent`).
`string_mean`: the slope of the taut string is of this kind.
`cosine_mean`: so is the cosine slope with the level from the data, since the square of its noise has
a bounded mean (`noise_second`). `average_mean`: so is the mean of the two. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeBudget
open GeneralPilot SharpRisk OracleCount.Budget FrequencyRule SlopeRule StringSlope
variable {f : ℝ → ℝ} {l a : ℝ} {b : ℕ → ℕ}

/-! ### A bound for all histograms -/

/-- The loss of any histogram with bins of length at least 1/m. -/
theorem crude_loss (h : H1Density f) {n m : ℕ} (hn : 0 < n) {X : Fin n → ℝ}
    (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) {B : Bins} (hB : FreePartition B) (hm : 0 < m)
    (hw : ∀ e ∈ B, 1/(m:ℝ) ≤ e.2 - e.1) : histLoss f X B ≤ 2 * m + 2 * sqDist 0 f := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h1 : ∫ x in (0:ℝ)..1, histogram X B x = ∑ e ∈ B, sampleMass X e.1 e.2 := by
    rw [(hB.integrate X (fun c _ => c) fun _ => continuous_const).2]
    refine Finset.sum_congr rfl fun e he => ?_
    have := sub_pos.mpr (hB.proper e he).2.1
    rw [intervalIntegral.integral_const, smul_eq_mul, sampleHeight]; field_simp
  rw [histogram_one hn hX hB] at h1
  have h2 : sqDist (histogram X B) 0 ≤ m := by
    simp only [sqDist, Pi.zero_apply, sub_zero]
    rw [histogram_sq hB]
    calc _ ≤ ∑ e ∈ B, m * sampleMass X e.1 e.2 := by
          refine Finset.sum_le_sum fun e he => ?_
          have p0 : 0 ≤ sampleMass X e.1 e.2 :=
            div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)
          have p1 : sampleMass X e.1 e.2 ≤ 1 := by
            refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
            refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => by split_ifs <;> norm_num).trans ?_
            simp
          have hw' := hw e he
          have w0 : 0 < e.2 - e.1 := lt_of_lt_of_le (by positivity) hw'
          rw [div_le_iff₀ hm'] at hw'
          rw [div_le_iff₀ w0]
          nlinarith [mul_le_mul_of_nonneg_left hw' p0]
      _ = m := by rw [← Finset.mul_sum, ← h1, mul_one]
  have h3 := sqDist_tri (histogram_memLp X B) (MemLp.zero (ε := ℝ)) (h1_memLp h)
  rw [histLoss_eq_sqDist]
  linarith

/-! ### Slopes that are consistent in mean off a rare event -/

/-- Off an event with probability O(n^{-2}) the squared error of s is at most E, and the mean of E
tends to zero. -/
def MeanConsistent (f : ℝ → ℝ) (s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) : Prop :=
  ∃ E : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ n X, 0 ≤ E n X) ∧
    (∀ᶠ n in atTop, Integrable (E n) (sampleLaw f n)) ∧
    Tendsto (fun n => ∫ X, E n X ∂sampleLaw f n) atTop (𝓝 0) ∧
    Rare f fun n X => MemLp (s n X) 2 unitVol ∧ sqDist (s n X) (deriv f) ≤ E n X

/-- **The rule in mean, without a guard**, for any family of partitions with mesh at least 1/n and
any limit ℓ. O is a lower bound for the losses with the same limit. -/
theorem fit_mean_to {𝒜 : ℕ → Bins → Prop} {ℓ : ℝ} {vn : ℕ → ℝ} (hA : RichTo f ℓ vn 𝒜)
    (ha : 1 ≤ a) {Wd : ∀ n : ℕ, (Fin n → ℝ) → (ℝ → ℝ) → ℝ} (hWd : WidthOk a vn Wd)
    (h : H1Density f) {O : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hO : ∀ᶠ n in atTop, Integrable (O n) (sampleLaw f n))
    (hOl : ∀ κ : ℝ, 0 < κ → ∀ᶠ n : ℕ in atTop,
      ℓ - κ ≤ (n:ℝ)^(2/3:ℝ) * ∫ X, O n X ∂sampleLaw f n)
    (hOA : ∀ᶠ n in atTop, ∀ (X : Fin n → ℝ) (B : Bins), FreePartition B → 𝒜 n B →
      O n X ≤ histLoss f X B)
    (hmesh : ∀ᶠ n : ℕ in atTop, ∀ B, 𝒜 n B → ∀ e ∈ B, 1/(n:ℝ) ≤ e.2 - e.1)
    (hex : ∀ᶠ n : ℕ in atTop, ∀ (X : Fin n → ℝ) (s : ℝ → ℝ), ∃ B, FitOn (𝒜 n) X (Wd n X s) s 0 B)
    {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hs : MeanConsistent f s)
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hm : ∀ n, Measurable fun X => histLoss f X (B n X))
    (hB : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n,
      𝒜 n (B n X) ∧ FitOn (𝒜 n) X (Wd n X (s n X)) (s n X) (τ n) (B n X)) :
    (∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop (𝓝 ℓ) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, (histLoss f X (B n X) - O n X) ∂sampleLaw f n) atTop (𝓝 0) := by
  classical
  have hprob := sampleLaw_prob h
  obtain ⟨E, E0, E1, E2, C, hC, hbad⟩ := hs
  let P (n : ℕ) (X : Fin n → ℝ) : Prop :=
    MemLp (s n X) 2 unitVol ∧ sqDist (s n X) (deriv f) ≤ E n X
  -- the true slope on the rare event
  let r (n : ℕ) (X : Fin n → ℝ) : ℝ → ℝ := if P n X then s n X else deriv f
  have hr (n X) : MemLp (r n X) 2 unitVol := by
    simp only [r]; split_ifs with hP
    · exact hP.1
    · exact deriv_memLp h
  have hrE (n X) : sqDist (r n X) (deriv f) ≤ E n X := by
    simp only [r]; split_ifs with hP
    · exact hP.2
    · refine le_of_eq_of_le ?_ (E0 n X); simp [sqDist]
  let A (n : ℕ) : Set (Fin n → ℝ) := toMeasurable (sampleLaw f n) {X | ¬ P n X}
  have hAm (n : ℕ) : MeasurableSet (A n) := measurableSet_toMeasurable _ _
  have hAp (n : ℕ) : (sampleLaw f n).real (A n) = (sampleLaw f n).real {X | ¬ P n X} := by
    simp only [A, measureReal_def, measure_toMeasurable]
  set D := 2 * sqDist 0 f
  have hD : 0 ≤ D := mul_nonneg zero_le_two (sqDist_nonneg _ _)
  -- the cost of the rare event
  have hcost : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ((2 * n + D) * (sampleLaw f n).real (A n))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => (2 + D) * C * (cbrt n)⁻¹) atTop (𝓝 0) := by
      simpa using FrequencyRule.cbrt_tendsto.inv_tendsto_atTop.const_mul ((2 + D) * C)
    refine squeeze_zero' (.of_forall fun n => by positivity) ?_ hlim
    filter_upwards [hbad, eventually_ge_atTop 1] with n h1 hn
    have hT := cbrt_ge_one hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [hAp, cbrt_sq]
    calc _ ≤ cbrt n ^ 2 * ((2 * n + D * n) * (C / (n:ℝ)^2)) := by
          gcongr
          exact le_mul_of_one_le_right hD hn'
      _ = (2 + D) * C * (cbrt n ^ 2 / n) := by field_simp
      _ = (2 + D) * C * (cbrt n ^ 2 / cbrt n ^ 3) := by rw [← cbrt_cube n]
      _ = _ := by field_simp
  have hτ' : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * |τ n|) atTop (𝓝 0) := by
    have := hτ.abs
    rw [abs_zero] at this
    refine this.congr fun n => ?_
    rw [abs_mul, abs_of_nonneg (by positivity)]
  have key {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop,
      Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n) ∧
        |(n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n - ℓ| ≤ η ∧
        0 ≤ (n:ℝ)^(2/3:ℝ) * ∫ X, (histLoss f X (B n X) - O n X) ∂sampleLaw f n ∧
        (n:ℝ)^(2/3:ℝ) * ∫ X, (histLoss f X (B n X) - O n X) ∂sampleLaw f n ≤ 2 * η := by
    obtain ⟨U, u1, u2, u3⟩ := fits_to hA ha hWd h (s := r) hr (.of_forall hrE) E1 E2 hτ'
      (half_pos hη)
    filter_upwards [u1, u2, u3, hB, hOl _ hη, hO, hOA, hmesh, hex,
      hcost.eventually_lt_const (half_pos hη), eventually_ge_atTop 1]
      with n h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have iA : Integrable ((A n).indicator fun _ => 2 * (n:ℝ) + D) (sampleLaw f n) :=
      (integrable_const _).indicator (hAm n)
    have h11 : ∀ᵐ X ∂sampleLaw f n, histLoss f X (B n X) ≤
        U n X + (A n).indicator (fun _ => 2 * (n:ℝ) + D) X := by
      filter_upwards [h3, h4, SharpCount.sample_regular h n] with X k1 k2 k3
      have hU : 0 ≤ U n X := by
        obtain ⟨Q, hQ⟩ := h9 X (r n X)
        exact (histLoss_nonneg _ _ _).trans (k1 Q (hQ.mono (abs_nonneg _)))
      have hI : 0 ≤ (A n).indicator (fun _ => 2 * (n:ℝ) + D) X :=
        indicator_nonneg (fun _ _ => by positivity) X
      by_cases hP : P n X
      · have e : r n X = s n X := ite_eq_left hP
        have := k1 (B n X) (by rw [e]; exact k2.2.mono (le_abs_self _))
        linarith
      · have hXA : X ∈ A n := subset_toMeasurable _ _ hP
        have := crude_loss h hn (fun i => Ioo_subset_Ico_self (k3.1.mem i)) k2.2.1.1 hn
          (h8 _ k2.1)
        rw [indicator_of_mem hXA]
        linarith
    have hint : Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n) :=
      (h1.add iA).mono' (hm n).aestronglyMeasurable (h11.mono fun X hX => by
        rwa [Real.norm_eq_abs, abs_of_nonneg (histLoss_nonneg _ _ _)])
    have hT0 : (0:ℝ) ≤ (n:ℝ)^(2/3:ℝ) := by positivity
    have hle : ∀ᵐ X ∂sampleLaw f n, O n X ≤ histLoss f X (B n X) :=
      h4.mono fun X hX => h7 X _ hX.2.1.1 hX.1
    have lo := mul_le_mul_of_nonneg_left (integral_mono_ae h6 hint hle) hT0
    have up := mul_le_mul_of_nonneg_left (integral_mono_ae hint (h1.add iA) h11) hT0
    simp only [Pi.add_apply] at up
    rw [integral_add h1 iA, integral_indicator (hAm n), setIntegral_const, smul_eq_mul, mul_add,
      mul_comm ((sampleLaw f n).real (A n))] at up
    refine ⟨hint, abs_le.mpr ⟨by linarith, by linarith⟩, ?_, ?_⟩ <;>
      rw [integral_sub hint h6, mul_sub] <;> linarith
  refine ⟨(key one_pos).mono fun n hn => hn.1, ?_, ?_⟩
  · refine Metric.tendsto_atTop.mpr fun ε hε => eventually_atTop.mp ?_
    filter_upwards [key (half_pos hε)] with n hn
    rw [Real.dist_eq]
    exact hn.2.1.trans_lt (half_lt_self hε)
  · refine Metric.tendsto_atTop.mpr fun ε hε => eventually_atTop.mp ?_
    filter_upwards [key (show 0 < ε/4 by positivity)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hn.2.2.1]
    linarith [hn.2.2.2]

/-! ### The slope of the taut string -/

theorem string_mean (h : H1Density f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hs : IsString f s) :
    MeanConsistent f s := by
  classical
  have hprob := sampleLaw_prob h
  -- one sequence of bounds for all samples in the event
  let p (n : ℕ) (η : ℝ) : ℝ := if ∀ X : Fin n → ℝ, Nice f n (sixth n) X → ∀ S m t w,
    TautString.Taut (TautString.upCdf X) (TautString.loCdf X) S (1/2/√n) m t w →
      sqDist (stringSlope X (sixth n) 1 m t w) (deriv f) ≤ η then 0 else 1
  obtain ⟨η, h0, hη, hle⟩ := exists_diagonal (p := p)
    (fun n η => by simp only [p]; split_ifs <;> norm_num) fun η hη => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nice_small h zero_le_one (by norm_num : (0:ℝ) < 1/2) window_ok.1
        window_ok.2 hη] with n hn
      simp only [p]
      exact (ite_eq_left hn).symm
  obtain ⟨C, hC, hN⟩ := nice_rare h window_ok.1
  refine ⟨fun n _ => η n, fun n _ => (h0 n).le, .of_forall fun n => integrable_const _,
    by simpa using hη, C, hC, ?_⟩
  filter_upwards [hN, hs, hη.eventually_lt_const one_pos] with n h1 h2 h3
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) h1
  filter_upwards [h2] with X hX hbad hnice
  refine hbad ?_
  obtain ⟨S, m, t, w, T, e⟩ := hX
  refine ⟨by rw [e]; exact stringSlope_memLp X _ _ m t w, ?_⟩
  have h4 := (hle n).trans_lt h3
  simp only [p] at h4
  split_ifs at h4 with h5
  · rw [e]; exact h5 X hnice S m t w T
  · exact absurd h4 (lt_irrefl _)

/-! ### The cosine slope -/

/-- The noise of the cosine slope up to the frequency n^{1/3} has a bounded second moment. -/
theorem noise_second (h : H1Density f) {n m : ℕ} (hn : 1 ≤ n) (hm : (m:ℝ) ≤ cbrt n) :
    Integrable (fun X : Fin n → ℝ => slopeNoise m f X ^ 2) (sampleLaw f n) ∧
      ∫ X : Fin n → ℝ, slopeNoise m f X ^ 2 ∂sampleLaw f n ≤ 14745600 := by
  have := h.prob
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hc (k : ℕ) : |coef f k| ≤ 2 := by
    have e : ∫ x, cosB k x ∂densLaw f = coef f k := law_int h
    rw [← e]
    refine (abs_integral_le_integral_abs).trans ?_
    have := integral_mono (cosB_law h k |>.integrable one_le_two).abs
      (integrable_const (μ := densLaw f) (2:ℝ)) fun x => cosB_abs k x
    simpa using this
  -- one frequency
  have h1 (k : ℕ) : Integrable (fun X : Fin n → ℝ => (empCoef X k - coef f k) ^ 4)
      (sampleLaw f n) ∧
      ∫ X : Fin n → ℝ, (empCoef X k - coef f k) ^ 4 ∂sampleLaw f n ≤ 147456 / (n:ℝ)^2 := by
    let Y (x : ℝ) := (cosB k x - coef f k) / 4
    have hY : Measurable Y := by
      have := (cosB_cont k).measurable
      fun_prop
    have hY1 (x : ℝ) : |Y x| ≤ 1 := by
      simp only [Y]
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4), div_le_one (by norm_num)]
      linarith [abs_sub (cosB k x) (coef f k), cosB_abs k x, hc k]
    have hY0 : ∫ x, Y x ∂densLaw f = 0 := by
      simp only [Y]; rw [integral_div, (dev_law h k).1, zero_div]
    have hYv : ∫ x, Y x ^ 2 ∂densLaw f ≤ 1 := by
      have i1 : Integrable (fun x => Y x ^ 2) (densLaw f) :=
        (integrable_const (1:ℝ)).mono' (hY.pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun x => by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_one₀ (abs_nonneg _) (hY1 x))
      have := integral_mono i1 (integrable_const (1:ℝ)) fun x => by
        dsimp only
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hY1 x)
      simpa using this
    obtain ⟨i2, m2⟩ := SharpCount.sum_fourth hY hY1 hY0 hYv zero_le_one n
    have e (X : Fin n → ℝ) : (empCoef X k - coef f k) ^ 4 =
        256 / (n:ℝ)^4 * (∑ i, Y (X i)) ^ 4 := by
      have : empCoef X k - coef f k = 4 / n * ∑ i, Y (X i) := by
        simp only [Y, empCoef]
        rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp
      rw [this, mul_pow, div_pow]; norm_num
    simp only [e]
    refine ⟨i2.const_mul _, ?_⟩
    rw [integral_const_mul]
    calc _ ≤ 256 / (n:ℝ)^4 * (144 * (n + n * 1)^2) := by
          gcongr
          exact m2.trans (by gcongr)
      _ = _ := by field_simp; ring
  let R (X : Fin n → ℝ) : ℝ := (m:ℝ) * ∑ k ∈ Finset.Icc 1 m,
    100 * (m:ℝ)^4 * (empCoef X k - coef f k) ^ 4
  have iR' : ∀ k ∈ Finset.Icc 1 m, Integrable (fun X : Fin n → ℝ =>
      100 * (m:ℝ)^4 * (empCoef X k - coef f k) ^ 4) (sampleLaw f n) :=
    fun k _ => (h1 k).1.const_mul _
  have iR : Integrable R (sampleLaw f n) := (integrable_finsetSum _ iR').const_mul _
  have hle (X : Fin n → ℝ) : slopeNoise m f X ^ 2 ≤ R X := by
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 m)
      (f := fun k => (Real.pi * k) ^ 2 * (empCoef X k - coef f k) ^ 2)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by positivity))
    have h3 : (k:ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    have h4 : (Real.pi * k) ^ 2 ≤ 10 * m ^ 2 := by
      have hp : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
      rw [mul_pow]; gcongr
    calc _ = ((Real.pi * k) ^ 2) ^ 2 * (empCoef X k - coef f k) ^ 4 := by ring
      _ ≤ (10 * (m:ℝ)^2) ^ 2 * (empCoef X k - coef f k) ^ 4 := by gcongr
      _ = _ := by ring
  have hmeas : Measurable fun X : Fin n → ℝ => slopeNoise m f X ^ 2 := by
    have (k : ℕ) := (cosB_cont k).measurable
    simp only [slopeNoise, empCoef]
    fun_prop
  have hi : Integrable (fun X : Fin n → ℝ => slopeNoise m f X ^ 2) (sampleLaw f n) :=
    iR.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle X)
  refine ⟨hi, (integral_mono hi iR hle).trans ?_⟩
  simp only [R]
  rw [integral_const_mul, integral_finsetSum _ iR']
  have h5 : ∀ k ∈ Finset.Icc 1 m, ∫ X : Fin n → ℝ,
      100 * (m:ℝ)^4 * (empCoef X k - coef f k) ^ 4 ∂sampleLaw f n ≤
        100 * (m:ℝ)^4 * (147456 / (n:ℝ)^2) := fun k _ => by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h1 k).2 (by positivity)
  have h6 := Finset.sum_le_card_nsmul _ _ _ h5
  rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h6
  have h7 : (m:ℝ)^3 ≤ n := by
    rw [cbrt_cube n]; gcongr
  calc _ ≤ (m:ℝ) * (m * (100 * (m:ℝ)^4 * (147456 / (n:ℝ)^2))) := by gcongr
    _ = 14745600 * ((m:ℝ)^3)^2 / (n:ℝ)^2 := by ring
    _ ≤ 14745600 * (n:ℝ)^2 / (n:ℝ)^2 := by gcongr
    _ = _ := by field_simp

/-- **The cosine slope with the level from the data is consistent in mean.** -/
theorem cosine_mean (h : H1Density f) {m : ∀ n : ℕ, (Fin n → ℝ) → ℕ} (hm : IsLevel f m) :
    MeanConsistent f fun n X => cosSlope (m n X) X := by
  have hprob := sampleLaw_prob h
  obtain ⟨η, h0, hη, hle⟩ := exists_diagonal
    (p := fun n η => (sampleLaw f n).real {X | η < sqDist (cosSlope (m n X) X) (deriv f)})
    (fun n η => measureReal_le_one) (fun η hη => level_consistent h hm hη)
  let A (n : ℕ) : Set (Fin n → ℝ) :=
    toMeasurable (sampleLaw f n) {X | η n < sqDist (cosSlope (m n X) X) (deriv f)}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_toMeasurable _ _
  have hAp (n : ℕ) : (sampleLaw f n).real (A n) ≤ η n := by
    refine le_of_eq_of_le ?_ (hle n)
    simp only [A, measureReal_def, measure_toMeasurable]
  obtain ⟨D, hD⟩ := (lowSlope_tendsto h).bddAbove_range
  have hD' (q : ℕ) : sqDist (lowSlope q f) (deriv f) ≤ D := hD ⟨q, rfl⟩
  have hD0 : 0 ≤ D := (sqDist_nonneg _ _).trans (hD' 0)
  let N (n : ℕ) (X : Fin n → ℝ) : ℝ := slopeNoise ⌊cbrt n⌋₊ f X
  have hs0 (n : ℕ) : 0 < √(η n) := Real.sqrt_pos.mpr (h0 n)
  -- y ≤ t y² + 1/t on the event
  let E (n : ℕ) (X : Fin n → ℝ) : ℝ := η n + 2 * √(η n) * N n X ^ 2 +
    (A n).indicator (fun _ => 2 / √(η n) + 2 * D) X
  have hI (n X) : 0 ≤ (A n).indicator (fun _ => 2 / √(η n) + 2 * D) X :=
    indicator_nonneg (fun _ _ => by have := hs0 n; positivity) X
  have hfl (n : ℕ) : ((⌊cbrt n⌋₊ : ℕ):ℝ) ≤ cbrt n :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have iI (n : ℕ) : Integrable ((A n).indicator fun _ => 2 / √(η n) + 2 * D) (sampleLaw f n) :=
    (integrable_const _).indicator (hA n)
  have i1 {n : ℕ} (hn : 1 ≤ n) : Integrable (fun X => η n + 2 * √(η n) * N n X ^ 2)
      (sampleLaw f n) := (integrable_const _).add ((noise_second h hn (hfl n)).1.const_mul _)
  have E0 (n X) : 0 ≤ E n X := by
    have := hI n X; have := h0 n; have := hs0 n
    simp only [E]; positivity
  refine ⟨E, E0, ?_, ?_, 0, le_rfl, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn using (i1 hn).add (iI n)
  · have hsq : Tendsto (fun n => √(η n)) atTop (𝓝 0) := by
      have h1 := (Real.continuous_sqrt.tendsto 0).comp hη
      rwa [Real.sqrt_zero] at h1
    have hl : Tendsto (fun n => η n + 2 * √(η n) * 14745600 + (2 * √(η n) + 2 * D * η n)) atTop
        (𝓝 0) := by
      simpa using (hη.add ((hsq.const_mul 2).mul_const 14745600)).add
        ((hsq.const_mul 2).add (hη.const_mul (2 * D)))
    refine squeeze_zero' (.of_forall fun n => integral_nonneg fun X => E0 n X) ?_ hl
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨j1, j2⟩ := noise_second h hn (hfl n)
    simp only [E]
    rw [integral_add (i1 hn) (iI n), integral_add (integrable_const _) (j1.const_mul _),
      integral_const_mul, integral_indicator (hA n), setIntegral_const]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hs := hs0 n
    refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left j2 (by positivity))) ?_
    calc _ ≤ η n * (2 / √(η n) + 2 * D) := mul_le_mul_of_nonneg_right (hAp n) (by positivity)
      _ = _ := by
        have e : η n = √(η n) * √(η n) := (Real.mul_self_sqrt (h0 n).le).symm
        have : η n * (2 / √(η n)) = 2 * √(η n) := by
          rw [mul_div_assoc', div_eq_iff hs.ne']; linear_combination 2 * e
        rw [mul_add, this]; ring
  · filter_upwards [hm] with n hn
    refine le_of_eq ?_
    rw [zero_div, measureReal_def]
    have : sampleLaw f n {X | ¬ (MemLp (cosSlope (m n X) X) 2 unitVol ∧
        sqDist (cosSlope (m n X) X) (deriv f) ≤ E n X)} = 0 := by
      refine ae_iff.mp ?_
      filter_upwards [hn] with X hX
      refine ⟨sinePoly_memLp _ _, ?_⟩
      have hs := hs0 n
      have k1 : 0 ≤ 2 * √(η n) * N n X ^ 2 := by positivity
      by_cases hXA : X ∈ A n
      · set q := m n X
        have t1 := sqDist_tri (sinePoly_memLp q fun k => -(Real.pi * k) * empCoef X k)
          (sinePoly_memLp q fun k => -(Real.pi * k) * coef f k) (deriv_memLp h)
        change sqDist (cosSlope q X) _ ≤ 2 * sqDist (cosSlope q X) (lowSlope q f) +
          2 * sqDist (lowSlope q f) _ at t1
        have t2 : midTrue q q f = 0 := by simp [midTrue]
        rw [cosSlope_dist le_rfl, t2, add_zero] at t1
        have t3 : slopeNoise q f X ≤ N n X :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hX.1)
            fun _ _ _ => by positivity
        have t4 : N n X ≤ √(η n) * N n X ^ 2 + 1 / √(η n) := by
          rw [← sub_nonneg]
          have e : √(η n) * N n X ^ 2 + 1 / √(η n) - N n X =
              ((√(η n) * N n X - 1/2)^2 + 3/4) / √(η n) := by field_simp; ring
          rw [e]; positivity
        simp only [E]
        rw [indicator_of_mem hXA]
        have e2 : 2 / √(η n) = 2 * (1 / √(η n)) := by ring
        rw [e2]
        linarith [hD' q, h0 n]
      · have : sqDist (cosSlope (m n X) X) (deriv f) ≤ η n := by
          by_contra hlt
          exact hXA (subset_toMeasurable _ _ (not_le.mp hlt))
        have := hI n X
        simp only [E]; linarith
    rw [this]; rfl

/-! ### Their mean -/

/-- The mean of the string slope and the cosine slope is consistent in mean, off a rare event. -/
theorem average_mean (h : H1Density f) {u : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    {m : ∀ n : ℕ, (Fin n → ℝ) → ℕ} (hu : IsString f u) (hm : IsLevel f m) :
    MeanConsistent f fun n X x => (u n X x + cosSlope (m n X) X x) / 2 := by
  obtain ⟨E, E0, E1, E2, E3⟩ := string_mean h hu
  obtain ⟨F, F0, F1, F2, F3⟩ := cosine_mean h hm
  refine ⟨fun n X => E n X + F n X, fun n X => add_nonneg (E0 n X) (F0 n X), ?_, ?_, ?_⟩
  · filter_upwards [E1, F1] with n h1 h2 using h1.add h2
  · have := E2.add F2
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [E1, F1] with n h1 h2 using (integral_add h1 h2).symm
  · have hprob := sampleLaw_prob h
    obtain ⟨C, hC, h1⟩ := E3.and h F3
    refine ⟨C, hC, h1.mono fun n hn => (measureReal_mono ?_).trans hn⟩
    intro X hX hgood
    refine hX ?_
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hgood
    constructor
    · refine (memLp_congr_ae (ae_of_all _ fun x => ?_)).mp ((a1.add b1).const_mul (1/2:ℝ))
      simp only [Pi.add_apply]; ring
    · refine (sqDist_between a1 b1 (deriv_memLp h) fun x => ?_).trans (add_le_add a2 b2)
      rw [mem_uIcc]
      rcases le_total (u n X x) (cosSlope (m n X) X x) with h | h
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩

/-! ### The rules -/

theorem grid_mesh {G n : ℕ} {B : Bins} (hB : PartitionOn (OnGrid G) B) (hG : G ≤ n) :
    ∀ e ∈ B, 1/(n:ℝ) ≤ e.2 - e.1 := by
  intro e he
  obtain ⟨⟨i, hi, h1⟩, j, hj, h2⟩ := hB.knots e he
  have h3 := (hB.proper e he).2.1
  rw [h1, h2] at h3 ⊢
  have hG0 : (0:ℝ) < G := by
    rcases Nat.eq_zero_or_pos G with rfl | h
    · simp at h3
    · exact_mod_cast h
  have hij : i + 1 ≤ j := by
    rw [div_lt_div_iff_of_pos_right hG0] at h3; exact_mod_cast h3
  have hij' : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
  have hGn : (G:ℝ) ≤ n := by exact_mod_cast hG
  calc 1/(n:ℝ) ≤ 1/G := one_div_le_one_div_of_le hG0 hGn
    _ ≤ (j - i)/G := by gcongr; linarith
    _ = _ := by ring

/-- **The budget curve in mean, without a guard.** -/
theorem budget_free (h : H1Density f) (hl : 0 < l) (ha : 1 ≤ a)
    (hG : Tendsto (fun n : ℕ => ((2 ^ b n : ℕ):ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop)
    (hGn : ∀ᶠ n : ℕ in atTop, 2 ^ b n ≤ n)
    {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hs : MeanConsistent f s)
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hm : ∀ n, Measurable fun X => histLoss f X (B n X))
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      BudgetFit a l (fun n => 2 ^ b n) X (s n X) (τ n) (B n X)) :
    (∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
        (𝓝 (budgetG f l)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, (histLoss f X (B n X) - budgetLoss f X (cap l n)) ∂sampleLaw f n) atTop (𝓝 0) :=
  fit_mean_to (capped_rich h hl hG) (ha.trans (le_max_left _ _)) (budgetWidth_ok ha hl) h
    ((eventually_gt_atTop 0).mono fun _ hn => budget_integrable h hn _)
    (fun _ hκ => ((budget_tendsto h hl).1.eventually_const_lt (sub_lt_self _ hκ)).mono
      fun _ hn => hn.le)
    (.of_forall fun _ X _ hB hc => budgetLoss_le f X hB hc.2)
    (hGn.mono fun _ hn _ hB => grid_mesh hB.1 hn)
    ((exists_budgetFit hl hG).mono fun _ hn X s => (hn X s).imp fun _ hB => hB.2) hs hτ hm hB

/-- **The oracle's constant in mean, without a guard and without a cap.** -/
theorem oracle_free (h : H1Density f) (ha : 1 ≤ a)
    (hG : Tendsto (fun n : ℕ => ((2 ^ b n : ℕ):ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop)
    (hGn : ∀ᶠ n : ℕ in atTop, 2 ^ b n ≤ n)
    {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hs : MeanConsistent f s)
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hm : ∀ n, Measurable fun X => histLoss f X (B n X))
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, PartitionOn (OnGrid (2 ^ b n)) (B n X) ∧
      FitOn (PartitionOn (OnGrid (2 ^ b n))) X (dataWidth a X (s n X)) (s n X) (τ n) (B n X)) :
    (∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
        (𝓝 (limitRisk f)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, (histLoss f X (B n X) - oracleLoss f X) ∂sampleLaw f n) atTop (𝓝 0) := by
  have hA := (Rich.grid h hG).to
  obtain ⟨C, -, hC⟩ := oracle_risk h
  refine fit_mean_to hA ha (dataWidth_ok ha) h
    ((eventually_ge_atTop 1).mono fun n hn => (hC n hn).1)
    (fun κ hκ => (oracle_lower h hκ).mono fun n hn => hn)
    (.of_forall fun _ X _ hB _ => oracleLoss_le f X hB)
    (hGn.mono fun _ hn _ hB => grid_mesh hB hn) ?_ hs hτ hm hB
  obtain ⟨_, _, Q, hQ⟩ := hA.cheap
  filter_upwards [hQ, dataWidth_ok ha] with n h1 h2 X s
  have hfin : {B | PartitionOn (OnGrid (2 ^ b n)) B}.Finite :=
    (gridPartitions (2 ^ b n)).finite_toSet.subset fun B hB => mem_gridPartitions.mpr hB
  obtain ⟨B, ⟨b1, b2⟩, b3⟩ := Set.exists_min_image
    {B | PartitionOn (OnGrid (2 ^ b n)) B ∧ Short (dataWidth a X s) B} (slopeCrit X s)
    (hfin.subset fun B hB => hB.1) ⟨Q n, h1.1, h1.2.1.mono (h2 X s).2.1⟩
  exact ⟨B, b2, fun C hC hC' => by linarith [b3 C ⟨hC, hC'⟩]⟩

theorem gridExp_le : ∀ᶠ n : ℕ in atTop, 2 ^ gridExp n ≤ n := by
  filter_upwards [eventually_ge_atTop 5000] with n hn
  have hn' : (5000:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) ≤ n := by linarith
  have h1 : 70 ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have h2 := Real.sq_sqrt h0
  have h3 : (⌈32 * √(n:ℝ)⌉₊:ℝ) < 32 * √(n:ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h4 : 1 < ⌈32 * √(n:ℝ)⌉₊ := by
    have : (1:ℝ) < ⌈32 * √(n:ℝ)⌉₊ := lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
    exact_mod_cast this
  have h5 := Nat.pow_pred_clog_lt_self 2 h4
  have h6 : 2 ^ gridExp n ≤ 2 * ⌈32 * √(n:ℝ)⌉₊ := by
    have hp : 0 < gridExp n := Nat.clog_pos (by norm_num) h4
    have : 2 ^ gridExp n = 2 * 2 ^ (gridExp n).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hp]
    rw [this]
    exact Nat.mul_le_mul_left 2 h5.le
  have h7 : ((2 ^ gridExp n : ℕ):ℝ) ≤ n := by
    have : ((2 ^ gridExp n : ℕ):ℝ) ≤ 2 * ⌈32 * √(n:ℝ)⌉₊ := by exact_mod_cast h6
    nlinarith
  exact_mod_cast h7

/-- **The three slopes of the simulations**, on the grid of the program: string, cosine, and their
mean. The mean loss has the limit G(l), and its excess over the best histogram with at most
l n^{1/3} bins for the same sample is o(n^{-2/3}). No guard. -/
theorem slopes_free (h : H1Density f) (hl : 0 < l) (ha : 1 ≤ a)
    {u : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} {m : ∀ n : ℕ, (Fin n → ℝ) → ℕ} (hu : IsString f u)
    (hv : IsLevel f m) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : s = u ∨ (s = fun n X => cosSlope (m n X) X) ∨
      s = fun n X x => (u n X x + cosSlope (m n X) X x) / 2)
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hm : ∀ n, Measurable fun X => histLoss f X (B n X))
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      BudgetFit a l (fun n => 2 ^ gridExp n) X (s n X) 0 (B n X)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
        (𝓝 (budgetG f l)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, (histLoss f X (B n X) - budgetLoss f X (cap l n)) ∂sampleLaw f n) atTop (𝓝 0) := by
  have hc : MeanConsistent f s := by
    rcases hs with rfl | rfl | rfl
    · exact string_mean h hu
    · exact cosine_mean h hv
    · exact average_mean h hu hv
  exact (budget_free h hl ha gridExp_ok gridExp_le hc (τ := fun _ => 0) (by simp) hm hB).2

end OracleCount.SlopeBudget
