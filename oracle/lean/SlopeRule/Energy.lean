module

public import SlopeRule.Sine
public import FrequencyRule.Risk
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # The energy of the slope in a band of frequencies

`cosSlope m X` is the slope of the cosine series estimate with m frequencies. `midEnergy m M X`
estimates the squared norm of the frequencies in (m, M] of f' without bias, from the pairs of
distinct observations. `noise_mean` and `midEnergy_error` bound the errors. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeRule
open GeneralPilot SharpRisk FrequencyRule
variable {f u : ℝ → ℝ} {n m M : ℕ}

/-- The empirical cosine coefficient. -/
def empCoef {n : ℕ} (X : Fin n → ℝ) (k : ℕ) : ℝ := (∑ i, cosB k (X i)) / n

/-- The slope of the cosine series estimate. -/
def cosSlope {n : ℕ} (m : ℕ) (X : Fin n → ℝ) : ℝ → ℝ := sinePoly m fun k => -(Real.pi * k) * empCoef X k

/-- The kernel of the energy in the band (m, M]. -/
def midKer (m M : ℕ) (x y : ℝ) : ℝ := ∑ k ∈ Finset.Ioc m M, (Real.pi * k) ^ 2 * (cosB k x * cosB k y)

/-- The estimate of the energy in the band. -/
def midEnergy {n : ℕ} (m M : ℕ) (X : Fin n → ℝ) : ℝ := pairMean (midKer m M) X

/-- The noise of the slope. -/
def slopeNoise {n : ℕ} (m : ℕ) (f : ℝ → ℝ) (X : Fin n → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, (Real.pi * k) ^ 2 * (empCoef X k - coef f k) ^ 2

theorem slopeNoise_nonneg (m : ℕ) (f : ℝ → ℝ) (X : Fin n → ℝ) : 0 ≤ slopeNoise m f X :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem cosSlope_dist (hm : m ≤ M) (f : ℝ → ℝ) (X : Fin n → ℝ) :
    sqDist (cosSlope m X) (lowSlope M f) = slopeNoise m f X + midTrue m M f := by
  rw [cosSlope, lowSlope, sinePoly_dist hm, slopeNoise, midTrue]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring

theorem cosB_abs (k : ℕ) (x : ℝ) : |cosB k x| ≤ 2 := by
  have := cosB_sq k x
  rw [← sq_abs] at this
  nlinarith [abs_nonneg (cosB k x)]

theorem empCoef_dev (h : H1Density f) (X : Fin n → ℝ) (k : ℕ) :
    empCoef X k - coef f k = devMean (densLaw f) (cosB k) X := by
  rw [devMean, law_int h]; rfl

theorem cosB_law (h : H1Density f) (k : ℕ) : MemLp (cosB k) 2 (densLaw f) := by
  have := h.prob
  exact MemLp.of_bound (cosB_cont k).aestronglyMeasurable 2 (ae_of_all _ fun x => cosB_abs k x)

theorem noise_mean (h : H1Density f) (hn : 0 < n) (m : ℕ) :
    Integrable (slopeNoise (n := n) m f) (sampleLaw f n) ∧
      ∫ X, slopeNoise m f X ∂sampleLaw f n ≤ 20 * m ^ 3 / n := by
  have := h.prob
  have hk (k : ℕ) := devMean_sq_le hn (cosB_law h k)
  have e : slopeNoise (n := n) m f = fun X => ∑ k ∈ Finset.Icc 1 m,
      (Real.pi * k) ^ 2 * devMean (densLaw f) (cosB k) X ^ 2 := by
    funext X; exact Finset.sum_congr rfl fun k _ => by rw [empCoef_dev h]
  rw [e]
  have hi (k : ℕ) (_ : k ∈ Finset.Icc 1 m) : Integrable (fun X : Fin n → ℝ =>
      (Real.pi * k) ^ 2 * devMean (densLaw f) (cosB k) X ^ 2) (sampleLaw f n) :=
    (hk k).1.const_mul ((Real.pi * k) ^ 2)
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  have hb (k : ℕ) (hk' : k ∈ Finset.Icc 1 m) :
      ∫ X : Fin n → ℝ, (Real.pi * k) ^ 2 * devMean (densLaw f) (cosB k) X ^ 2 ∂sampleLaw f n ≤
        20 * m ^ 2 / n := by
    rw [integral_const_mul]
    have h1 : ∫ t, cosB k t ^ 2 ∂densLaw f ≤ 2 := by
      have := integral_mono (cosB_law h k).integrable_sq (integrable_const 2) (cosB_sq k)
      simpa using this
    have h2 : ∫ X : Fin n → ℝ, devMean (densLaw f) (cosB k) X ^ 2 ∂sampleLaw f n ≤ 2 / n :=
      (hk k).2.trans (by gcongr)
    have h3 : (k:ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hk').2
    have h4 : (Real.pi * k) ^ 2 ≤ 10 * m ^ 2 := by
      have hp : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
      rw [mul_pow]; gcongr
    calc _ ≤ 10 * (m:ℝ) ^ 2 * (2 / n) :=
          mul_le_mul h4 h2 (integral_nonneg fun _ => sq_nonneg _) (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_card_nsmul _ _ _ hb).trans (le_of_eq ?_)
  simp only [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring

/-! ### The band -/

/-- The kernel with both means taken out. -/
def midDev (m M : ℕ) (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ioc m M, (Real.pi * k) ^ 2 * ((cosB k x - coef f k) * (cosB k y - coef f k))

/-- The linear part. -/
def midLin (m M : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ioc m M, (Real.pi * k) ^ 2 * coef f k * cosB k x

theorem midKer_split (m M : ℕ) (f : ℝ → ℝ) (x y : ℝ) :
    midKer m M x y = midDev m M f x y + midLin m M f x + midLin m M f y - midTrue m M f := by
  simp only [midKer, midDev, midLin, midTrue, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem midLin_mean (h : H1Density f) (m M : ℕ) : ∫ t, midLin m M f t ∂densLaw f = midTrue m M f := by
  unfold midLin midTrue
  rw [integral_finsetSum _ fun k _ => (cont_int_law h (cosB_cont k)).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, law_int h]
  change (Real.pi * k) ^ 2 * coef f k * coef f k = _
  ring

theorem midEnergy_split (h : H1Density f) (hn : 2 ≤ n) (m M : ℕ) (X : Fin n → ℝ) :
    midEnergy m M X - midTrue m M f =
      pairMean (midDev m M f) X + 2 * devMean (densLaw f) (midLin m M f) X := by
  have hn1 : (n:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have hc : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, midTrue m M f =
      ((n:ℝ) - 1) * (n * midTrue m M f) := by
    have := sum_pairs_fst fun _ : Fin n => midTrue m M f
    simpa using this
  rw [midEnergy, pairMean, pairMean, devMean, midLin_mean h]
  simp_rw [midKer_split m M f]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_pairs_fst fun i => midLin m M f (X i), sum_pairs_snd fun i => midLin m M f (X i), hc]
  field_simp; ring

theorem midDev_cont (m M : ℕ) (f : ℝ → ℝ) : Continuous (Function.uncurry (midDev m M f)) := by
  unfold midDev Function.uncurry; fun_prop

theorem midDev_memLp (h : H1Density f) (m M : ℕ) :
    MemLp (Function.uncurry (midDev m M f)) 2 ((densLaw f).prod (densLaw f)) := by
  have := h.prob
  refine MemLp.of_bound (midDev_cont m M f).aestronglyMeasurable
    (∑ k ∈ Finset.Ioc m M, (Real.pi * k) ^ 2 * ((2 + |coef f k|) * (2 + |coef f k|)))
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, Function.uncurry, midDev]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hb (x : ℝ) : |cosB k x - coef f k| ≤ 2 + |coef f k| :=
    (abs_sub _ _).trans (by linarith [cosB_abs k x])
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (Real.pi * k))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hb _) (hb _) (abs_nonneg _) (by positivity))
    (sq_nonneg _)

theorem midDev_symm (m M : ℕ) (f : ℝ → ℝ) (x y : ℝ) : midDev m M f x y = midDev m M f y x :=
  Finset.sum_congr rfl fun k _ => by ring

theorem midDev_mean (h : H1Density f) (m M : ℕ) (y : ℝ) : ∫ x, midDev m M f x y ∂densLaw f = 0 := by
  have := h.prob
  unfold midDev
  have hi (k : ℕ) : Integrable (fun x => cosB k x - coef f k) (densLaw f) :=
    (cont_int_law h (cosB_cont k)).sub (integrable_const _)
  rw [integral_finsetSum _ fun k _ => ((hi k).mul_const _).const_mul _]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : ∫ x, (cosB k x - coef f k) ∂densLaw f = 0 := by
    rw [integral_sub (cont_int_law h (cosB_cont k)) (integrable_const _), law_int h]
    change coef f k - _ = 0
    simp
  rw [integral_const_mul, integral_mul_const, this]; ring

/-- The second moment of a combination of cosines under the law of f. -/
theorem cos_second (h : H1Density f) {F : ℝ} (hF : ∀ x, ext f x ≤ F) (s : Finset ℕ) (b : ℕ → ℝ) :
    ∫ x, (∑ k ∈ s, b k * cosB k x) ^ 2 ∂densLaw f ≤ F * ∑ k ∈ s, b k ^ 2 := by
  have := unitVol_isProb
  have := h.prob
  have hc : Continuous fun x => ∑ k ∈ s, b k * cosB k x := by fun_prop
  have h1 := ((goodKernel_cosKer 0).data h hF).integral_le
    (FrequencyRule.cont_memLp hc).integrable_sq fun _ => sq_nonneg _
  rw [← unit_int, ortho_sq (fun k _ => cosB_cont k) (fun j _ k _ => cosB_ortho j k)] at h1
  exact h1

theorem weight_le {k : ℕ} (hk : k ∈ Finset.Ioc m M) : (Real.pi * k) ^ 2 ≤ 10 * M ^ 2 := by
  have h3 : (k:ℝ) ≤ M := by exact_mod_cast (Finset.mem_Ioc.mp hk).2
  have hp : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  rw [mul_pow]; gcongr

theorem midDev_second (h : H1Density f) {F : ℝ} (hF0 : 0 ≤ F) (hF : ∀ x, ext f x ≤ F) (m M : ℕ) :
    ∫ z, midDev m M f z.1 z.2 ^ 2 ∂((densLaw f).prod (densLaw f)) ≤ 200 * F * M ^ 5 := by
  have := h.prob
  change ∫ z, Function.uncurry (midDev m M f) z ^ 2 ∂((densLaw f).prod (densLaw f)) ≤ _
  rw [integral_prod_symm _ (midDev_memLp h m M).integrable_sq]
  -- For fixed y the variance is at most the second moment.
  have h1 (y : ℝ) : ∫ x, midDev m M f x y ^ 2 ∂densLaw f ≤
      F * ∑ k ∈ Finset.Ioc m M, ((Real.pi * k) ^ 2 * (cosB k y - coef f k)) ^ 2 := by
    let g (x : ℝ) := ∑ k ∈ Finset.Ioc m M, ((Real.pi * k) ^ 2 * (cosB k y - coef f k)) * cosB k x
    let a := ∑ k ∈ Finset.Ioc m M, ((Real.pi * k) ^ 2 * (cosB k y - coef f k)) * coef f k
    have hg : Continuous g := by unfold g; fun_prop
    have e (x : ℝ) : midDev m M f x y = g x - a := by
      simp only [midDev, g, a, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hz := midDev_mean h m M y
    simp_rw [e] at hz ⊢
    have i1 := cont_int_law h hg
    have i2 : Integrable (fun x => g x ^ 2) (densLaw f) := cont_int_law h (hg.pow 2)
    rw [integral_sub i1 (integrable_const _)] at hz
    simp only [integral_const, probReal_univ, one_smul] at hz
    have e2 : ∫ x, (g x - a) ^ 2 ∂densLaw f = ∫ x, g x ^ 2 ∂densLaw f - a ^ 2 := by
      have : ∀ x, (g x - a) ^ 2 = g x ^ 2 - (2 * a * g x - a ^ 2) := fun x => by ring
      simp_rw [this]
      have i3 : Integrable (fun x => 2 * a * g x) (densLaw f) := i1.const_mul _
      have i4 : Integrable (fun x => 2 * a * g x - a ^ 2) (densLaw f) := i3.sub (integrable_const _)
      rw [integral_sub i2 i4, integral_sub i3 (integrable_const _), integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      rw [show ∫ x, g x ∂densLaw f = a by linarith]; ring
    rw [e2]
    linarith [sq_nonneg a, cos_second h hF (Finset.Ioc m M)
      fun k => (Real.pi * k) ^ 2 * (cosB k y - coef f k)]
  have hd (k : ℕ) : Integrable (fun y => (cosB k y - coef f k) ^ 2) (densLaw f) :=
    cont_int_law h (by fun_prop)
  have hv (k : ℕ) : ∫ y, (cosB k y - coef f k) ^ 2 ∂densLaw f ≤ 2 := by
    have i1 := cont_int_law h (cosB_cont k)
    have i2 : Integrable (fun x => cosB k x ^ 2) (densLaw f) := cont_int_law h ((cosB_cont k).pow 2)
    have : ∀ x, (cosB k x - coef f k) ^ 2 = cosB k x ^ 2 - (2 * coef f k * cosB k x - coef f k ^ 2) :=
      fun x => by ring
    simp_rw [this]
    have i3 : Integrable (fun x => 2 * coef f k * cosB k x) (densLaw f) := i1.const_mul _
    have i4 : Integrable (fun x => 2 * coef f k * cosB k x - coef f k ^ 2) (densLaw f) :=
      i3.sub (integrable_const _)
    rw [integral_sub i2 i4, integral_sub i3 (integrable_const _), integral_const_mul,
      law_int h (g := cosB k)]
    change _ - (2 * coef f k * coef f k - _) ≤ 2
    have h3 := integral_mono i2 (integrable_const 2) (cosB_sq k)
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h3 ⊢
    nlinarith [sq_nonneg (coef f k)]
  have hi (k : ℕ) : Integrable (fun y => ((Real.pi * k) ^ 2 * (cosB k y - coef f k)) ^ 2)
      (densLaw f) := cont_int_law h (by fun_prop)
  have h2 : Integrable (fun y => ∫ x, midDev m M f x y ^ 2 ∂densLaw f) (densLaw f) :=
    (midDev_memLp h m M).integrable_sq.integral_prod_right
  refine (integral_mono h2 ((integrable_finsetSum _ fun k _ => hi k).const_mul F) h1).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun k _ => hi k]
  have h4 : ∑ k ∈ Finset.Ioc m M, ∫ y, ((Real.pi * k) ^ 2 * (cosB k y - coef f k)) ^ 2 ∂densLaw f ≤
      200 * M ^ 5 := by
    refine (Finset.sum_le_card_nsmul _ _ (200 * (M:ℝ) ^ 4) fun k hk => ?_).trans ?_
    · simp_rw [mul_pow _ (cosB k _ - coef f k)]
      rw [integral_const_mul]
      calc _ ≤ (10 * (M:ℝ) ^ 2) ^ 2 * 2 :=
            mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (weight_le hk) 2) (hv k)
              (integral_nonneg fun _ => sq_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [Nat.card_Ioc, nsmul_eq_mul]
      have : ((M - m : ℕ):ℝ) ≤ M := by exact_mod_cast Nat.sub_le M m
      calc _ ≤ (M:ℝ) * (200 * M ^ 4) := by gcongr
        _ = _ := by ring
  calc _ ≤ F * (200 * M ^ 5) := mul_le_mul_of_nonneg_left h4 hF0
    _ = _ := by ring

/-- **The error of the estimated energy.** The constant depends on f only. -/
theorem midEnergy_error (h : H1Density f) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ m M : ℕ,
    (M:ℝ) ≤ cbrt n →
      Integrable (fun X : Fin n → ℝ => (midEnergy m M X - midTrue m M f) ^ 2) (sampleLaw f n) ∧
      ∫ X : Fin n → ℝ, (midEnergy m M X - midTrue m M f) ^ 2 ∂sampleLaw f n ≤ C / cbrt n := by
  have := h.prob
  obtain ⟨F₀, hF₀⟩ := density_bound h
  let F := max F₀ 0
  have hF0 : 0 ≤ F := le_max_right _ _
  have hF : ∀ x, ext f x ≤ F := fun x => (hF₀ x).trans (le_max_left _ _)
  set J := ∫ x in (0:ℝ)..1, deriv f x ^ 2
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  refine ⟨1600 * F + 80 * F * J + 1, by positivity, fun n hn m M hM => ?_⟩
  have hT1 := cbrt_ge_one (by omega : 1 ≤ n)
  have hT : 0 < cbrt n := by linarith
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hM0 : (0:ℝ) ≤ M := Nat.cast_nonneg M
  obtain ⟨p1, p2⟩ := pairMean_sq_le hn (midDev_memLp h m M)
    (ae_of_all _ fun y => midDev_mean h m M y)
    (ae_of_all _ fun x => by simp_rw [midDev_symm m M f x]; exact midDev_mean h m M x)
  have hL : Continuous (midLin m M f) := by unfold midLin; fun_prop
  have hL2 : MemLp (midLin m M f) 2 (densLaw f) :=
    memLp_finsetSum _ fun k _ => (cosB_law h k).const_mul _
  obtain ⟨d1, d2⟩ := devMean_sq_le (n := n) (by omega) hL2
  have hS : midTrue m M f ≤ J := by
    refine le_trans ?_ (slope_sum h (M+1))
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => sq_nonneg _
    simp only [Finset.mem_Ioc, Finset.mem_range] at hk ⊢; omega
  have hLs : ∫ t, midLin m M f t ^ 2 ∂densLaw f ≤ 10 * F * J * cbrt n ^ 2 := by
    refine (cos_second h hF _ fun k => (Real.pi * k) ^ 2 * coef f k).trans ?_
    have h1 : ∑ k ∈ Finset.Ioc m M, ((Real.pi * k) ^ 2 * coef f k) ^ 2 ≤
        10 * cbrt n ^ 2 * midTrue m M f := by
      rw [midTrue, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have h2 : (Real.pi * k) ^ 2 ≤ 10 * cbrt n ^ 2 := (weight_le hk).trans (by gcongr)
      calc _ = (Real.pi * k) ^ 2 * (Real.pi * k * coef f k) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    calc _ ≤ F * (10 * cbrt n ^ 2 * J) := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by ring
  have i1 : Integrable (fun X : Fin n → ℝ => 2 * pairMean (midDev m M f) X ^ 2 +
      8 * devMean (densLaw f) (midLin m M f) X ^ 2) (sampleLaw f n) :=
    (p1.const_mul 2).add (d1.const_mul 8)
  have hle (X : Fin n → ℝ) : (midEnergy m M X - midTrue m M f) ^ 2 ≤
      2 * pairMean (midDev m M f) X ^ 2 + 8 * devMean (densLaw f) (midLin m M f) X ^ 2 := by
    rw [midEnergy_split h hn]
    nlinarith [sq_nonneg (pairMean (midDev m M f) X - 2 * devMean (densLaw f) (midLin m M f) X)]
  have hmeas : Measurable (fun X : Fin n → ℝ => (midEnergy m M X - midTrue m M f) ^ 2) := by
    have : Continuous (fun X : Fin n → ℝ => (midEnergy m M X - midTrue m M f) ^ 2) := by
      unfold midEnergy pairMean midKer; fun_prop
    exact this.measurable
  have i0 : Integrable (fun X : Fin n → ℝ => (midEnergy m M X - midTrue m M f) ^ 2)
      (sampleLaw f n) := i1.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun X => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle X)
  refine ⟨i0, (integral_mono i0 i1 hle).trans ?_⟩
  have p3 : Integrable (fun X : Fin n → ℝ => 2 * pairMean (midDev m M f) X ^ 2) (sampleLaw f n) :=
    p1.const_mul 2
  have d3 : Integrable (fun X : Fin n → ℝ => 8 * devMean (densLaw f) (midLin m M f) X ^ 2)
      (sampleLaw f n) := d1.const_mul 8
  rw [integral_add p3 d3, integral_const_mul, integral_const_mul]
  have hV := midDev_second h hF0 hF m M
  have q1 : ∫ X : Fin n → ℝ, pairMean (midDev m M f) X ^ 2 ∂sampleLaw f n ≤ 800 * F / cbrt n := by
    refine p2.trans ?_
    have h1 : (n:ℝ) ^ 2 / 2 ≤ (n:ℝ) * (n - 1) := by nlinarith
    calc _ ≤ 2 * (200 * F * cbrt n ^ 5) / ((n:ℝ) ^ 2 / 2) := by
          gcongr
          exact hV.trans (by gcongr)
      _ = _ := by rw [cbrt_cube n]; field_simp; ring
  have q2 : ∫ X : Fin n → ℝ, devMean (densLaw f) (midLin m M f) X ^ 2 ∂sampleLaw f n ≤
      10 * F * J / cbrt n := by
    refine d2.trans ?_
    calc _ ≤ 10 * F * J * cbrt n ^ 2 / n := by gcongr
      _ = _ := by rw [cbrt_cube n]; field_simp
  calc _ ≤ 2 * (800 * F / cbrt n) + 8 * (10 * F * J / cbrt n) := by linarith
    _ = (1600 * F + 80 * F * J) / cbrt n := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hT.le

end OracleCount.SlopeRule
