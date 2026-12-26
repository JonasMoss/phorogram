module

public import KernelSlope.Blocks
public import KernelSlope.Risk

/-! # The noise for all bandwidths of a range at once

ξ_b is the slope of the kernel estimate minus its mean. For b in [b₁,b₂]

  |ξ_b(x)| ≤ `noiseSup` x = |ξ_{b₂}(x)| + ∫_{b₁}^{b₂} |∂_β ξ_β(x)| dβ,

and the mean of the squared block suprema of the right side is at most
C (1/(n b₁³) + 1/(J² n b₁⁵)), see `noiseSup_mean`. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot FrequencyRule SlopeRule
variable {f : ℝ → ℝ} {b b₁ b₂ x y : ℝ} {n k J : ℕ}

/-- The coefficients of ∂_b ξ_b. -/
def rateCoef {n : ℕ} (f : ℝ → ℝ) (b : ℝ) (X : Fin n → ℝ) (k : ℕ) : ℝ :=
  -((Real.pi * k) ^ 2 * b) * noiseCoef f b X k

/-- **The bound for the noise of all bandwidths in [b₁,b₂].** -/
def noiseSup {n : ℕ} (f : ℝ → ℝ) (b₁ b₂ : ℝ) (X : Fin n → ℝ) (x : ℝ) : ℝ :=
  |slopeSum (noiseCoef f b₂ X) x| + ∫ y in b₁..b₂, |slopeSum (rateCoef f y X) x|

theorem rate_fast (h : H1Density f) (hb : 0 < b) (X : Fin n → ℝ) : Fast (rateCoef f b X) := by
  intro p
  refine ((noise_fast h hb X (p+2)).mul_left b).congr fun k => ?_
  have : 0 ≤ (Real.pi * k) ^ 2 * b := by positivity
  rw [rateCoef, abs_mul, abs_neg, abs_of_nonneg this, pow_add]; ring

theorem weight_deriv (k : ℕ) (b : ℝ) :
    HasDerivAt (fun b => weight b k) (-((Real.pi * k) ^ 2 * b) * weight b k) b := by
  have h : HasDerivAt (fun b : ℝ => -(Real.pi * k * b) ^ 2 / 2)
      (-(2 * (Real.pi * k * b) ^ (2-1) * (Real.pi * k * 1)) / 2) b :=
    ((((hasDerivAt_id' b).const_mul (Real.pi * k)).pow 2).neg).div_const 2
  refine h.exp.congr_deriv ?_
  rw [weight]; norm_num; ring

/-- The terms of ∂_b ξ_b are bounded by a summable sequence, uniformly for b ≤ y ≤ B. -/
theorem rate_term (h : H1Density f) (hb : 0 < b) {B : ℝ} (X : Fin n → ℝ) (x : ℝ) (k : ℕ)
    (hy : b ≤ y) (hyB : y ≤ B) :
    ‖-(Real.pi * k * rateCoef f y X k) * sinB k x‖ ≤ 8 * B * ((Real.pi * k) ^ 3 * weight b k) := by
  have h0 : 0 ≤ Real.pi * k := by positivity
  have hy0 : 0 < y := hb.trans_le hy
  have hq : 0 ≤ (Real.pi * k) ^ 2 * y := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_nonneg h0, rateCoef, abs_mul, abs_neg,
    abs_of_nonneg hq, noiseCoef, abs_mul, abs_of_pos (weight_pos y k)]
  have h1 := weight_anti hb.le hy k
  have h2 := weight_pos y k
  calc _ ≤ Real.pi * k * ((Real.pi * k) ^ 2 * B * (weight b k * 4)) * 2 := by
        have : 0 < B := hy0.trans_le hyB
        have hw := (weight_pos b k).le
        have h3 := dev_abs h X k
        have h4 := sinB_abs k x
        gcongr
    _ = _ := by ring

/-- The noise is differentiable in the bandwidth. -/
theorem noise_param (h : H1Density f) (hb : 0 < b) (X : Fin n → ℝ) (x : ℝ) :
    HasDerivAt (fun b => slopeSum (noiseCoef f b X) x) (slopeSum (rateCoef f b X) x) b := by
  have h1 := ((noise_fast h hb X).shift 1).summable_term sinB_abs x
  simp only [pow_one] at h1
  refine hasDerivAt_tsum_of_isPreconnected (t := Ioo (b/2) (2*b)) (y₀ := b)
    (g := fun k b => -(Real.pi * k * noiseCoef f b X k) * sinB k x)
    (g' := fun k b => -(Real.pi * k * rateCoef f b X k) * sinB k x)
    (u := fun k => 8 * (2*b) * ((Real.pi * k) ^ 3 * weight (b/2) k))
    ((weight_summable (half_pos hb) 3).mul_left _) isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => ?_) (fun k y hy => rate_term h (half_pos hb) X x k hy.1.le hy.2.le)
    ⟨by linarith, by linarith⟩ h1 ⟨by linarith, by linarith⟩
  have h2 := (weight_deriv k y).mul_const (-(Real.pi * k * (empCoef X k - coef f k)) * sinB k x)
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  · simp only [rateCoef, noiseCoef]; ring
  · simp only [noiseCoef]; ring

theorem rate_cont (h : H1Density f) (hb : 0 < b₁) (X : Fin n → ℝ) (x : ℝ) :
    ContinuousOn (fun b => slopeSum (rateCoef f b X) x) (Icc b₁ b₂) :=
  continuousOn_tsum (u := fun k => 8 * b₂ * ((Real.pi * k) ^ 3 * weight b₁ k))
    (fun k => by unfold rateCoef noiseCoef weight; fun_prop)
    ((weight_summable hb 3).mul_left _) fun k _ hy => rate_term h hb X x k hy.1 hy.2

theorem rate_int (h : H1Density f) (hb : 0 < b₁) (hb' : b₁ ≤ b₂) (X : Fin n → ℝ) (x : ℝ) :
    IntervalIntegrable (fun b => slopeSum (rateCoef f b X) x) volume b₁ b₂ := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hb']; exact rate_cont h hb X x

/-- **The noise of every bandwidth in the range is at most `noiseSup`.** -/
theorem noise_le_sup (h : H1Density f) (hb : 0 < b₁) (hb1 : b₁ ≤ b) (hb2 : b ≤ b₂) (X : Fin n → ℝ)
    (x : ℝ) : |slopeSum (noiseCoef f b X) x| ≤ noiseSup f b₁ b₂ X x := by
  have hi := rate_int h hb (hb1.trans hb2) X x
  have h1 : ∫ y in b..b₂, slopeSum (rateCoef f y X) x =
      slopeSum (noiseCoef f b₂ X) x - slopeSum (noiseCoef f b X) x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => by
      rw [uIcc_of_le hb2] at hy
      exact noise_param h (hb.trans_le (hb1.trans hy.1)) X x)
      (rate_int h (hb.trans_le hb1) hb2 X x)
  have h2 : |∫ y in b..b₂, slopeSum (rateCoef f y X) x| ≤
      ∫ y in b₁..b₂, |slopeSum (rateCoef f y X) x| :=
    (intervalIntegral.abs_integral_le_integral_abs hb2).trans
      (intervalIntegral.integral_mono_interval hb1 hb2 le_rfl (ae_of_all _ fun _ => abs_nonneg _) hi.abs)
  have e : slopeSum (noiseCoef f b X) x = slopeSum (noiseCoef f b₂ X) x -
      ∫ y in b..b₂, slopeSum (rateCoef f y X) x := by rw [h1]; ring
  rw [e, noiseSup]
  exact (abs_sub _ _).trans (by gcongr)

theorem noiseSup_nonneg (hb : b₁ ≤ b₂) (X : Fin n → ℝ) (x : ℝ) : 0 ≤ noiseSup f b₁ b₂ X x :=
  add_nonneg (abs_nonneg _) (intervalIntegral.integral_nonneg hb fun _ _ => abs_nonneg _)

theorem inv_sq_int (hb : 0 < b₁) (hb' : b₁ ≤ b₂) :
    IntervalIntegrable (fun y : ℝ => (y ^ 2)⁻¹) volume b₁ b₂ ∧
    ∫ y in b₁..b₂, (y ^ 2)⁻¹ ≤ 1 / b₁ := by
  have hne : ∀ y ∈ uIcc b₁ b₂, y ≠ 0 := fun y hy => by
    rw [uIcc_of_le hb'] at hy; exact (hb.trans_le hy.1).ne'
  have hi : IntervalIntegrable (fun y : ℝ => (y ^ 2)⁻¹) volume b₁ b₂ :=
    ContinuousOn.intervalIntegrable ((continuousOn_id.pow 2).inv₀ fun y hy => pow_ne_zero 2 (hne y hy))
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => -y⁻¹) (fun y hy => by
    exact (hasDerivAt_inv (hne y hy)).fun_neg.congr_deriv (neg_neg _)) hi]
  have : 0 ≤ b₂⁻¹ := inv_nonneg.2 (hb.le.trans hb')
  rw [one_div]; linarith

/-- Cauchy's inequality with the weight β. -/
theorem weighted_cauchy {φ : ℝ → ℝ} (hb : 0 < b₁) (hb' : b₁ ≤ b₂) (hφ : ContinuousOn φ (Icc b₁ b₂)) :
    (∫ y in b₁..b₂, |φ y|) ^ 2 ≤ 1 / b₁ * ∫ y in b₁..b₂, y ^ 2 * φ y ^ 2 := by
  rw [← uIcc_of_le hb'] at hφ
  have h1 : IntervalIntegrable (fun y => |φ y|) volume b₁ b₂ := hφ.abs.intervalIntegrable
  have h2 : IntervalIntegrable (fun y => y ^ 2 * φ y ^ 2) volume b₁ b₂ :=
    ((continuousOn_id.pow 2).mul (hφ.pow 2)).intervalIntegrable
  obtain ⟨h3, h4⟩ := inv_sq_int hb hb'
  set I := ∫ y in b₁..b₂, |φ y|
  set c := I * b₁ with hc
  have h5 : 2 * c * I - c ^ 2 * (1 / b₁) ≤ ∫ y in b₁..b₂, y ^ 2 * φ y ^ 2 := by
    calc 2 * c * I - c ^ 2 * (1 / b₁) ≤ 2 * c * I - c ^ 2 * ∫ y in b₁..b₂, (y ^ 2)⁻¹ := by gcongr
      _ = ∫ y in b₁..b₂, (2 * c * |φ y| - c ^ 2 * (y ^ 2)⁻¹) := by
          rw [intervalIntegral.integral_sub (h1.const_mul _) (h3.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ _ := by
          refine intervalIntegral.integral_mono_on hb' ((h1.const_mul _).sub (h3.const_mul _)) h2
            fun y hy => ?_
          have hy0 : y ≠ 0 := (hb.trans_le hy.1).ne'
          have := sq_nonneg (y * |φ y| - c * y⁻¹)
          have e : (y * |φ y| - c * y⁻¹) ^ 2 =
              y ^ 2 * φ y ^ 2 - 2 * c * |φ y| + c ^ 2 * (y ^ 2)⁻¹ := by
            rw [sub_sq, mul_pow, sq_abs]; field_simp
          linarith
  have e : 2 * c * I - c ^ 2 * (1 / b₁) = b₁ * I ^ 2 := by rw [hc]; field_simp; ring
  rw [e] at h5
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hb]; linarith

/-! ### Energies -/

/-- The weight of frequency k in the block bound. -/
def lev (J k : ℕ) : ℝ := 2 * (Real.pi * k) ^ 2 + 2 / J ^ 2 * ((Real.pi * k) ^ 2) ^ 2

theorem lev_nonneg (J k : ℕ) : 0 ≤ lev J k := by unfold lev; positivity

/-- The two norms in the block bound. -/
def twoNorms (J : ℕ) (c : ℕ → ℝ) : ℝ := 2 * (∫ x in (0:ℝ)..1, slopeSum c x ^ 2) +
  2 / J ^ 2 * ∫ x in (0:ℝ)..1, deriv (slopeSum c) x ^ 2

theorem twoNorms_eq {c : ℕ → ℝ} (hc : Fast c) (J : ℕ) :
    HasSum (fun k => lev J k * c k ^ 2) (twoNorms J c) :=
  ((hc.slope_energy.mul_left 2).add (hc.bend_energy.mul_left (2 / (J:ℝ) ^ 2))).congr_fun fun k => by
    rw [lev]; ring

theorem fast_block {c : ℕ → ℝ} (hc : Fast c) (hJ : 0 < J) :
    (∀ j : ℕ, ∀ x ∈ Icc ((j:ℝ)/J) (((j:ℝ)+1)/J),
      slopeSum c x ^ 2 ≤ blockEnergy J (slopeSum c) (deriv (slopeSum c)) j) ∧
    ∑ j ∈ Finset.range J, blockEnergy J (slopeSum c) (deriv (slopeSum c)) j = J * twoNorms J c := by
  have e : deriv (slopeSum c) = cosSum (fun k => -((Real.pi * k) ^ 2 * c k)) :=
    funext fun x => (hc.deriv_slope x).deriv
  have hcc : Continuous (deriv (slopeSum c)) := by rw [e]; exact (hc.shift 2).cos_cont
  exact ⟨fun j x hx => blockEnergy_ge (fun x => by rw [e]; exact hc.deriv_slope x) hcc hJ hx,
    blockEnergy_sum hc.slope_cont hcc hJ⟩

theorem blockEnergy_nonneg (J : ℕ) (u u' : ℝ → ℝ) (j : ℕ) : 0 ≤ blockEnergy J u u' j := by
  have h : (j:ℝ)/J ≤ ((j+1 : ℕ):ℝ)/J := by gcongr; omega
  have h1 := intervalIntegral.integral_nonneg h (μ := volume) fun y _ => sq_nonneg (u y)
  have h2 := intervalIntegral.integral_nonneg h (μ := volume) fun y _ => sq_nonneg (u' y)
  unfold blockEnergy; positivity

theorem sum_lintegral_le (s : Finset ℕ) (φ : ℕ → ℝ → ℝ≥0∞) (μ : Measure ℝ) :
    ∑ j ∈ s, ∫⁻ y, φ j y ∂μ ≤ ∫⁻ y, ∑ j ∈ s, φ j y ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-- **The block suprema of `noiseSup`**, for one sample. -/
theorem blockSq_noise (h : H1Density f) (hb : 0 < b₁) (hb' : b₁ ≤ b₂) (hJ : 0 < J) (X : Fin n → ℝ) :
    blockSq J (noiseSup f b₁ b₂ X) ≤ ENNReal.ofReal (2 * twoNorms J (noiseCoef f b₂ X)) +
      ENNReal.ofReal (2 / b₁) *
        ∫⁻ y in Ioc b₁ b₂, ENNReal.ofReal (y ^ 2 * twoNorms J (rateCoef f y X)) := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hb2 := hb.trans_le hb'
  obtain ⟨p1, p2⟩ := fast_block (noise_fast h hb2 X) hJ
  set E := fun j => blockEnergy J (slopeSum (noiseCoef f b₂ X)) (deriv (slopeSum (noiseCoef f b₂ X))) j
  set F := fun j y => blockEnergy J (slopeSum (rateCoef f y X)) (deriv (slopeSum (rateCoef f y X))) j
  have hE (j) : 0 ≤ E j := blockEnergy_nonneg _ _ _ _
  have hF (j y) : 0 ≤ F j y := blockEnergy_nonneg _ _ _ _
  have h1 (j : ℕ) (x : ℝ) (hx : x ∈ Icc ((j:ℝ)/J) (((j:ℝ)+1)/J)) :
      ENNReal.ofReal (noiseSup f b₁ b₂ X x) ^ 2 ≤ ENNReal.ofReal (2 * E j) +
        ENNReal.ofReal (2 / b₁) * ∫⁻ y in Ioc b₁ b₂, ENNReal.ofReal (y ^ 2 * F j y) := by
    have hc := rate_cont (b₂ := b₂) h hb X x
    have h2 := weighted_cauchy hb hb' hc
    have h3 : 0 ≤ ∫ y in b₁..b₂, y ^ 2 * slopeSum (rateCoef f y X) x ^ 2 :=
      intervalIntegral.integral_nonneg hb' fun y _ => by positivity
    have h4 : noiseSup f b₁ b₂ X x ^ 2 ≤
        2 * E j + 2 / b₁ * ∫ y in b₁..b₂, y ^ 2 * slopeSum (rateCoef f y X) x ^ 2 := by
      have h5 := p1 j x hx
      have h6 := sq_nonneg (|slopeSum (noiseCoef f b₂ X) x| -
        ∫ y in b₁..b₂, |slopeSum (rateCoef f y X) x|)
      rw [← sq_abs] at h5
      have e : 2 / b₁ * ∫ y in b₁..b₂, y ^ 2 * slopeSum (rateCoef f y X) x ^ 2 =
          2 * (1 / b₁ * ∫ y in b₁..b₂, y ^ 2 * slopeSum (rateCoef f y X) x ^ 2) := by ring
      rw [e, noiseSup]
      nlinarith
    rw [← ENNReal.ofReal_pow (noiseSup_nonneg hb' X x)]
    refine (ENNReal.ofReal_le_ofReal h4).trans ?_
    have hr : 0 ≤ 2 / b₁ := by positivity
    rw [ENNReal.ofReal_add (by linarith [hE j]) (mul_nonneg hr h3), ENNReal.ofReal_mul hr]
    gcongr
    have hi : IntegrableOn (fun y => y ^ 2 * slopeSum (rateCoef f y X) x ^ 2) (Ioc b₁ b₂) :=
      (((continuousOn_id.pow 2).mul (hc.pow 2)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [intervalIntegral.integral_of_le hb', ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun y => by positivity)]
    refine setLIntegral_mono' measurableSet_Ioc fun y hy => ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul_of_nonneg_left
      ((fast_block (rate_fast h (hb.trans hy.1) X) hJ).1 j x hx) (sq_nonneg y)
  have hJn : (J:ℝ≥0∞) ≠ 0 := by exact_mod_cast hJ.ne'
  rw [blockSq, ENNReal.div_le_iff hJn (ENNReal.natCast_ne_top J)]
  refine (Finset.sum_le_sum fun j _ => iSup_sq_le (h1 j)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_mul, mul_assoc]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by linarith [hE j], ← Finset.mul_sum, p2,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' hJ'.le]
    congr 1; ring
  · gcongr
    refine (sum_lintegral_le _ _ _).trans ?_
    rw [← lintegral_mul_const' _ _ (ENNReal.natCast_ne_top J)]
    refine setLIntegral_mono' measurableSet_Ioc fun y hy => le_of_eq ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (sq_nonneg y) (hF j y),
      ← Finset.mul_sum, (fast_block (rate_fast h (hb.trans hy.1) X) hJ).2,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' hJ'.le]
    congr 1; ring

/-! ### Means -/

/-- The mean of `lev`-weighted sums of the squared errors of the coefficients. -/
theorem lev_mean (h : H1Density f) (hn : 0 < n) (hb : 0 < b) (J p : ℕ) :
    ∫⁻ X : Fin n → ℝ, ENNReal.ofReal (∑' k, lev J k * ((Real.pi * k) ^ 2) ^ p * weight b k ^ 2 *
      (empCoef X k - coef f k) ^ 2) ∂sampleLaw f n ≤
      ENNReal.ofReal (4 / n * (powC (p+1) / b ^ (2*p+3) + 1 / J ^ 2 * (powC (p+2) / b ^ (2*p+5)))) := by
  obtain ⟨h1, h2⟩ := weight_power hb p
  obtain ⟨h3, h4⟩ := weight_power hb (p+1)
  have e (k : ℕ) : 2 * (((Real.pi * k) ^ 2) ^ (p+1) * weight b k ^ 2) +
      2 / J ^ 2 * (((Real.pi * k) ^ 2) ^ (p+1+1) * weight b k ^ 2) =
      lev J k * ((Real.pi * k) ^ 2) ^ p * weight b k ^ 2 := by rw [lev]; ring
  have hs := ((h1.mul_left 2).add (h3.mul_left (2 / (J:ℝ) ^ 2)))
  have h5 : ∑' k, lev J k * ((Real.pi * k) ^ 2) ^ p * weight b k ^ 2 ≤
      2 * (powC (p+1) / b ^ (2*p+3)) + 2 / J ^ 2 * (powC (p+2) / b ^ (2*p+5)) := by
    simp only [← e]
    rw [(h1.mul_left 2).tsum_add (h3.mul_left (2 / (J:ℝ) ^ 2)), tsum_mul_left, tsum_mul_left]
    rw [show 2*(p+1)+3 = 2*p+5 by ring] at h4
    exact add_le_add (mul_le_mul_of_nonneg_left h2 zero_le_two)
      (mul_le_mul_of_nonneg_left h4 (by positivity))
  simp only [e] at hs
  have h0 (k : ℕ) : 0 ≤ lev J k * ((Real.pi * k) ^ 2) ^ p * weight b k ^ 2 := by
    have := lev_nonneg J k; positivity
  obtain ⟨h6, h7⟩ := noise_mean h hn h0 hs
  rw [← ofReal_integral_eq_lintegral_ofReal h6
    (ae_of_all _ fun X => tsum_nonneg fun k => mul_nonneg (h0 k) (sq_nonneg _))]
  refine ENNReal.ofReal_le_ofReal (h7.trans ?_)
  calc _ ≤ 2 / n * (2 * (powC (p+1) / b ^ (2*p+3)) + 2 / J ^ 2 * (powC (p+2) / b ^ (2*p+5))) := by
        gcongr
    _ = _ := by ring

/-- The constant in `noiseSup_mean`. -/
def noiseC : ℝ := 8 * (powC 1 + powC 2 + powC 3 + powC 4)

/-- **The noise of all bandwidths in [b₁,b₂].** The mean squared block supremum has a measurable bound
W, and this is the bound for its mean over the sample. -/
theorem noiseSup_mean (h : H1Density f) (hn : 0 < n) (hb : 0 < b₁) (hb' : b₁ ≤ b₂) (hJ : 0 < J) :
    ∃ W : (Fin n → ℝ) → ℝ≥0∞, Measurable W ∧ (∀ X, blockSq J (noiseSup f b₁ b₂ X) ≤ W X) ∧
      ∫⁻ X, W X ∂sampleLaw f n ≤
        ENNReal.ofReal (noiseC * (1 / (n * b₁ ^ 3) + 1 / (J ^ 2 * n * b₁ ^ 5))) := by
  have := h.prob
  have hb2 := hb.trans_le hb'
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have c1 := powC_pos 1
  have c2 := powC_pos 2
  have c3 := powC_pos 3
  have c4 := powC_pos 4
  -- the first part
  have e1 (X : Fin n → ℝ) : twoNorms J (noiseCoef f b₂ X) = ∑' k, lev J k * ((Real.pi * k) ^ 2) ^ 0 *
      weight b₂ k ^ 2 * (empCoef X k - coef f k) ^ 2 := by
    rw [← (twoNorms_eq (noise_fast h hb2 X) J).tsum_eq]
    exact tsum_congr fun k => by rw [noiseCoef]; ring
  have p1 : ∫⁻ X : Fin n → ℝ, ENNReal.ofReal (2 * twoNorms J (noiseCoef f b₂ X)) ∂sampleLaw f n ≤
      ENNReal.ofReal (2 * (4 / n * (powC 1 / b₁ ^ 3 + 1 / J ^ 2 * (powC 2 / b₁ ^ 5)))) := by
    simp only [ENNReal.ofReal_mul (zero_le_two (α := ℝ))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    simp only [e1]
    refine (lev_mean h hn hb2 J 0).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [mul_zero, zero_add]
    gcongr
  -- the second part, as a sum over the frequencies
  let q (k : ℕ) (X : Fin n → ℝ) (y : ℝ) : ℝ := y ^ 4 * (lev J k * ((Real.pi * k) ^ 2) ^ 2 *
    weight y k ^ 2 * (empCoef X k - coef f k) ^ 2)
  have hq0 (k X y) : 0 ≤ q k X y := by have := lev_nonneg J k; positivity
  have e2 (X : Fin n → ℝ) {y : ℝ} (hy : 0 < y) :
      HasSum (fun k => q k X y) (y ^ 2 * twoNorms J (rateCoef f y X)) :=
    ((twoNorms_eq (rate_fast h hy X) J).mul_left (y ^ 2)).congr_fun fun k => by
      simp only [q, rateCoef, noiseCoef]; ring
  have e3 (X : Fin n → ℝ) : ∫⁻ y in Ioc b₁ b₂, ENNReal.ofReal (y ^ 2 * twoNorms J (rateCoef f y X)) =
      ∫⁻ y in Ioc b₁ b₂, ∑' k, ENNReal.ofReal (q k X y) :=
    setLIntegral_congr_fun measurableSet_Ioc fun y hy => by
      have := e2 X (hb.trans hy.1)
      rw [← this.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => hq0 k X y) this.summable]
  have hqm : Measurable (Function.uncurry fun (X : Fin n → ℝ) y => ∑' k, ENNReal.ofReal (q k X y)) := by
    refine Measurable.tsum fun k => Measurable.ennreal_ofReal ?_
    have : Continuous fun p : (Fin n → ℝ) × ℝ => q k p.1 p.2 := by
      simp only [q]; unfold weight empCoef; fun_prop
    exact this.measurable
  set K := 4 / n * (powC 3 / b₁ + 1 / J ^ 2 * (powC 4 / b₁ ^ 3)) with hK
  have hK0 : 0 ≤ K := by positivity
  have p2 {y : ℝ} (hy : y ∈ Ioc b₁ b₂) :
      ∫⁻ X : Fin n → ℝ, ∑' k, ENNReal.ofReal (q k X y) ∂sampleLaw f n ≤
        ENNReal.ofReal (K * (y ^ 2)⁻¹) := by
    have hy0 := hb.trans hy.1
    have e4 (X : Fin n → ℝ) : ∑' k, ENNReal.ofReal (q k X y) =
        ENNReal.ofReal (y ^ 4) * ENNReal.ofReal (∑' k, lev J k * ((Real.pi * k) ^ 2) ^ 2 *
          weight y k ^ 2 * (empCoef X k - coef f k) ^ 2) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => hq0 k X y) (e2 X hy0).summable,
        ← ENNReal.ofReal_mul (by positivity), ← tsum_mul_left]
    simp only [e4]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (lev_mean h hn hy0 J 2) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e5 : y ^ 4 * (4 / n * (powC (2+1) / y ^ (2*2+3) + 1 / J ^ 2 * (powC (2+2) / y ^ (2*2+5)))) =
        4 / n * (powC 3 / y + 1 / J ^ 2 * (powC 4 / y ^ 3)) * (y ^ 2)⁻¹ := by
      norm_num; field_simp
    rw [e5, hK]
    have := hy.1.le
    gcongr
  have p3 : ∫⁻ X : Fin n → ℝ, (∫⁻ y in Ioc b₁ b₂,
      ENNReal.ofReal (y ^ 2 * twoNorms J (rateCoef f y X))) ∂sampleLaw f n ≤ ENNReal.ofReal (K / b₁) := by
    simp only [e3]
    rw [lintegral_lintegral_swap hqm.aemeasurable]
    refine (setLIntegral_mono' measurableSet_Ioc fun y hy => p2 hy).trans ?_
    obtain ⟨i1, i2⟩ := inv_sq_int hb hb'
    have i3 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb').1 (i1.const_mul K)
    rw [← ofReal_integral_eq_lintegral_ofReal i3 (ae_of_all _ fun y => by positivity),
      ← intervalIntegral.integral_of_le hb', intervalIntegral.integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_eq_mul_one_div]; gcongr
  -- together
  have hm : Measurable fun X : Fin n → ℝ => ENNReal.ofReal (2 * twoNorms J (noiseCoef f b₂ X)) := by
    have e6 (X : Fin n → ℝ) : ENNReal.ofReal (2 * twoNorms J (noiseCoef f b₂ X)) =
        ENNReal.ofReal 2 * ∑' k, ENNReal.ofReal (lev J k * noiseCoef f b₂ X k ^ 2) := by
      have := twoNorms_eq (noise_fast h hb2 X) J
      rw [ENNReal.ofReal_mul zero_le_two, ← this.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
        (fun k => mul_nonneg (lev_nonneg J k) (sq_nonneg _)) this.summable]
    simp only [e6]
    refine Measurable.const_mul (Measurable.tsum fun k => Measurable.ennreal_ofReal ?_) _
    have : Continuous fun X : Fin n → ℝ => lev J k * noiseCoef f b₂ X k ^ 2 := by
      unfold noiseCoef empCoef; fun_prop
    exact this.measurable
  refine ⟨fun X => ENNReal.ofReal (2 * twoNorms J (noiseCoef f b₂ X)) +
    ENNReal.ofReal (2 / b₁) * ∫⁻ y in Ioc b₁ b₂, ENNReal.ofReal (y ^ 2 * twoNorms J (rateCoef f y X)),
    hm.add (Measurable.const_mul (by simp only [e3]; exact hqm.lintegral_prod_right') _),
    fun X => blockSq_noise h hb hb' hJ X, ?_⟩
  calc _ ≤ ENNReal.ofReal (2 * (4 / n * (powC 1 / b₁ ^ 3 + 1 / J ^ 2 * (powC 2 / b₁ ^ 5)))) +
          ENNReal.ofReal (2 / b₁) * ENNReal.ofReal (K / b₁) := by
        rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e7 : 2 * (4 / n * (powC 1 / b₁ ^ 3 + 1 / J ^ 2 * (powC 2 / b₁ ^ 5))) +
            2 / b₁ * (K / b₁) = 8 * (powC 1 + powC 3) * (1 / (n * b₁ ^ 3)) +
              8 * (powC 2 + powC 4) * (1 / (J ^ 2 * n * b₁ ^ 5)) := by
          rw [hK]; field_simp; ring
        rw [e7, noiseC, mul_add (8 * _)]
        refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (mul_le_mul_of_nonneg_right ?_ (by positivity)) <;> linarith

end OracleCount.KernelSlope
