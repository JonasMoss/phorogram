module

public import SlopeRule.Guard
public import SlopeRule.Grid
public import SlopeRule.Path

/-! # The rule without a guard

`fit_prob`: if the squared error of the slope tends to zero in probability, the loss of the rule
minus the loss of the oracle on the same sample is of smaller order than n^{-2/3} in probability.
There is no guard and no condition of measurability. The partitions can be restricted to any `Rich`
family, such as a fine grid. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeRule
open GeneralPilot SharpRisk FrequencyRule
variable {f s : ℝ → ℝ} {n : ℕ}

theorem exists_fitOn (hn : 0 < n) {X : Fin n → ℝ} (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    (hs : MemLp s 2 unitVol) {w τ : ℝ} (hτ : 0 < τ) {𝒜 : Bins → Prop} (hw : ∃ B, 𝒜 B ∧ Short w B) :
    ∃ B, 𝒜 B ∧ FitOn 𝒜 X w s τ B := by
  let S := (slopeCrit X s) '' {B | 𝒜 B ∧ Short w B}
  obtain ⟨B₀, h0⟩ := hw
  obtain ⟨A, hA⟩ := exists_slopeFit hn hX hs one_pos ⟨B₀, h0.2⟩
  have hb : BddBelow S := by
    refine ⟨slopeCrit X s A - 1, ?_⟩
    rintro _ ⟨B, hB, rfl⟩
    linarith [hA.2 B hB.2]
  obtain ⟨_, ⟨B, hB, rfl⟩, h⟩ := exists_lt_of_csInf_lt (s := S) ⟨_, B₀, h0, rfl⟩
    (lt_add_of_pos_right (sInf S) hτ)
  exact ⟨B, hB.1, hB.2, fun C hC hC' => by linarith [csInf_le hb ⟨C, ⟨hC, hC'⟩, rfl⟩]⟩

theorem FitOn.mono {𝒜 : Bins → Prop} {X : Fin n → ℝ} {w τ τ' : ℝ} {B : Bins}
    (h : FitOn 𝒜 X w s τ B) (hτ : τ ≤ τ') : FitOn 𝒜 X w s τ' B :=
  ⟨h.1, fun C hC hC' => (h.2 C hC hC').trans (by linarith)⟩

/-- **The rule without a guard, for any limit ℓ.** O n X is a lower bound for the losses in the family
whose scaled mean is close to ℓ. The loss of the rule minus O is of smaller order than n^{-2/3} in
probability. -/
theorem fit_prob_to {𝒜 : ℕ → Bins → Prop} {ℓ : ℝ} {vn : ℕ → ℝ} (hA : RichTo f ℓ vn 𝒜) {a : ℝ}
    (ha : 1 ≤ a) {Wd : ∀ n : ℕ, (Fin n → ℝ) → (ℝ → ℝ) → ℝ} (hWd : WidthOk a vn Wd)
    (h : H1Density f) {O : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hO : ∀ᶠ n in atTop, Integrable (O n) (sampleLaw f n))
    (hOl : ∀ κ : ℝ, 0 < κ → ∀ᶠ n : ℕ in atTop,
      ℓ - κ ≤ (n:ℝ)^(2/3:ℝ) * ∫ X, O n X ∂sampleLaw f n)
    (hOA : ∀ᶠ n in atTop, ∀ (X : Fin n → ℝ) (B : Bins), FreePartition B → 𝒜 n B →
      O n X ≤ histLoss f X B)
    {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hs : ∀ n X, MemLp (s n X) 2 unitVol)
    (hp : ∀ η : ℝ, 0 < η → Tendsto (fun n =>
      (sampleLaw f n).real {X | η < sqDist (s n X) (deriv f)}) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hB : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n,
      FitOn (𝒜 n) X (Wd n X (s n X)) (s n X) (τ n) (B n X)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | η < (n:ℝ)^(2/3:ℝ) * (histLoss f X (B n X) - O n X)}) atTop (𝓝 0) := by
  have hprob := sampleLaw_prob h
  obtain ⟨E, e1, e2, e3⟩ := guard_consistent h hs hp
  obtain ⟨D, d1, d2, d3⟩ := cosSlope_consistent h
  have hgs (n : ℕ) (X : Fin n → ℝ) : MemLp (guard X (s n X)) 2 unitVol := by
    unfold guard; split_ifs
    · exact hs n X
    · exact sinePoly_memLp _ _
  -- A positive tolerance.
  let σ (n : ℕ) : ℝ := |τ n| + 1/((n:ℝ)+1)
  have hσ0 (n : ℕ) : 0 < σ n := by positivity
  have hσ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * σ n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (1/((n:ℝ)+1))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
      refine squeeze_zero' (.of_forall fun n => by positivity) ?_ h2
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (0:ℝ) < n := by exact_mod_cast hn
      calc (n:ℝ)^(2/3:ℝ) * (1/((n:ℝ)+1)) ≤ (n:ℝ)^(2/3:ℝ) * (1/(n:ℝ)) := by gcongr; linarith
        _ = (n:ℝ)^(2/3:ℝ) * (n:ℝ)^(-1:ℝ) := by rw [Real.rpow_neg_one, one_div]
        _ = _ := by rw [← Real.rpow_add hn0]; norm_num
    have h3 := (hτ.abs.congr fun n => by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)^(2/3:ℝ))]).add h1
    rw [abs_zero, add_zero] at h3
    exact h3.congr fun n => by simp only [σ]; ring
  obtain ⟨C₂, -, Q, hQ⟩ := hA.cheap
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hκ : 0 < δ * η / 8 := by positivity
  obtain ⟨U, u1, u2, u3⟩ := fits_to hA ha hWd h hgs e1 e2 e3 hσ hκ
  have hq : (0:ℝ) < 1/4 := by norm_num
  refine eventually_atTop.mp ?_
  filter_upwards [u1, u2, u3, hB, hQ, hOl _ hκ, hO, hOA, hWd, eventually_ge_atTop 1, d1, d2,
    (hp _ hq).eventually_lt_const (show 0 < δ/4 by positivity),
    d3.eventually_lt_const (show 0 < δ/16 by positivity)]
    with n h1 h2 h3 h4 h5 h6 hOi hOn hWn hn h7 h8 h9 h10
  have hT := cbrt_ge_one hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr := h.dens.reg n
  rw [h.law_ext] at hr
  set μ := sampleLaw f n
  set t := (n:ℝ)^(2/3:ℝ) with ht
  have ht0 : 0 < t := by positivity
  have hUO : ∀ᵐ X ∂μ, 0 ≤ t * (U n X - O n X) := by
    filter_upwards [h3, hr] with X hX hR
    have hw : ∃ A, 𝒜 n A ∧ Short (Wd n X (guard X (s n X))) A := by
      exact ⟨Q n, h5.1, h5.2.1.mono (hWn X _).2.1⟩
    obtain ⟨A, hAA, hA'⟩ := exists_fitOn hn (fun i => Ioo_subset_Ico_self (hR.mem i)) (hgs n X)
      (hσ0 n) hw
    have := (hOn X A hA'.1.1 hAA).trans (hX A hA')
    exact mul_nonneg ht0.le (by linarith)
  have hi : Integrable (fun X => t * (U n X - O n X)) μ :=
    (h1.sub hOi).const_mul _
  have hmean : ∫ X, t * (U n X - O n X) ∂μ ≤ δ * η / 4 := by
    rw [integral_const_mul, integral_sub h1 hOi, mul_sub]
    linarith
  have m1 : μ.real {X | η ≤ t * (U n X - O n X)} ≤ δ/4 := by
    have := mul_meas_ge_le_integral_of_nonneg hUO hi η
    have h11 : η * μ.real {X | η ≤ t * (U n X - O n X)} ≤ η * (δ/4) := by linarith
    exact le_of_mul_le_mul_left h11 hη
  have m2 : μ.real {X | 1/4 ≤ D n X} ≤ δ/4 := by
    have := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun X => (sqDist_nonneg _ _).trans (h7 X)) h8 (1/4)
    linarith
  have hsub : μ.real {X | η < t * (histLoss f X (B n X) - O n X)} ≤
      μ.real ({X | η ≤ t * (U n X - O n X)} ∪ {X | 1/4 ≤ D n X} ∪
        {X | 1/4 < sqDist (s n X) (deriv f)}) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [h3, h4] with X hX hF hlt
    change η < t * (histLoss f X (B n X) - O n X) at hlt
    by_cases c1 : 1/4 ≤ D n X
    · exact Or.inl (Or.inr c1)
    by_cases c2 : 1/4 < sqDist (s n X) (deriv f)
    · exact Or.inr c2
    refine Or.inl (Or.inl ?_)
    have hc : MemLp (cosSlope (lowFreq n) X) 2 unitVol := sinePoly_memLp _ _
    have k1 := sqDist_tri (hs n X) (deriv_memLp h) hc
    rw [sqDist_comm (deriv f)] at k1
    have k2 := h7 X
    have eg : guard X (s n X) = s n X := by
      unfold guard; exact ite_eq_left (by linarith [not_le.mp c1, not_lt.mp c2])
    rw [eg] at hX
    have k3 := hX _ (hF.mono (show τ n ≤ σ n from (le_abs_self _).trans
      (le_add_of_nonneg_right (by positivity))))
    exact hlt.le.trans (by gcongr)
  have m3 := measureReal_union_le (μ := μ) ({X | η ≤ t * (U n X - O n X)} ∪
    {X | 1/4 ≤ D n X}) {X | 1/4 < sqDist (s n X) (deriv f)}
  have m4 := measureReal_union_le (μ := μ) {X | η ≤ t * (U n X - O n X)}
    {X | 1/4 ≤ D n X}
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

/-- **The rule without a guard has the loss of the oracle to first order, in probability.** -/
theorem fit_prob {𝒜 : ℕ → Bins → Prop} (hA : Rich f 𝒜) {a : ℝ} (ha : 1 ≤ a) (h : H1Density f)
    {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hs : ∀ n X, MemLp (s n X) 2 unitVol)
    (hp : ∀ η : ℝ, 0 < η → Tendsto (fun n =>
      (sampleLaw f n).real {X | η < sqDist (s n X) (deriv f)}) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hB : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n,
      FitOn (𝒜 n) X (dataWidth a X (s n X)) (s n X) (τ n) (B n X)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | η < (n:ℝ)^(2/3:ℝ) * (histLoss f X (B n X) - oracleLoss f X)}) atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := oracle_risk h
  refine fit_prob_to hA.to ha (dataWidth_ok ha) h
    ((eventually_ge_atTop 1).mono fun n hn => (hC n hn).1) (fun κ hκ => ?_)
    (.of_forall fun n X B hB _ => oracleLoss_le f X hB) hs hp hτ hB hη
  exact (oracle_lower h hκ).mono fun n hn => hn

end OracleCount.SlopeRule
