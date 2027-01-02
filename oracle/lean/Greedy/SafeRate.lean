import Greedy.SafeLower
import FrequencyRule.Score

/-! # The rate from the best number of equal bins

A rule that starts from the best number of equal bins, and cuts only when the true loss falls, has
expected loss of order n^{-2/3} for every density in H¹[0,1] that is not uniform. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace GreedySafe
open GreedyStuck
open OracleCount OracleCount.GeneralPilot OracleCount.FrequencyRule OracleCount.SharpRisk

variable {n : ℕ} {f : ℝ → ℝ}

/-- The mean loss of k equal bins. -/
def evenRisk (f : ℝ → ℝ) (n k : ℕ) : ℝ := ∫ X : Fin n → ℝ, histLoss f X (evenBins k) ∂sampleLaw f n

/-- k is the best number of equal bins for samples of size n from f. -/
def BestEven (f : ℝ → ℝ) (n k : ℕ) : Prop := 0 < k ∧ ∀ j, 0 < j → evenRisk f n k ≤ evenRisk f n j

theorem even_integrable (h : H1Density f) (hn : 0 < n) {k : ℕ} (hk : 0 < k) :
    Integrable (fun X : Fin n → ℝ => histLoss f X (evenBins k)) (sampleLaw f n) :=
  ClassRule.histLoss_integrable h hn (evenBins_short hk).1

/-- Many equal bins have a large loss, on every sample. -/
theorem even_large (h : H1Density f) (hn : 0 < n) {X : Fin n → ℝ} (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    {k : ℕ} (hk : 0 < k) :
    (k:ℝ)/n/2 - ∫ x in (0:ℝ)..1, f x ^ 2 ≤ histLoss f X (evenBins k) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hB := (evenBins_short hk).1
  have hm : ∑ e ∈ evenBins k, sampleMass X e.1 e.2 = 1 := by
    have := sum_bins hX hB fun _ => 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      div_self hn'.ne'] at this
    exact this
  have h1 : (k:ℝ)/n ≤ ∫ x in (0:ℝ)..1, histogram X (evenBins k) x ^ 2 := by
    rw [histogram_sq hB]
    have h2 : ∀ e ∈ evenBins k, sampleMass X e.1 e.2 * ((k:ℝ)/n) ≤
        sampleMass X e.1 e.2 ^ 2 / (e.2 - e.1) := by
      simp only [evenBins, Finset.forall_mem_image]
      intro i _
      rw [show ((i:ℝ)+1)/k - (i:ℝ)/k = 1/k by ring, sampleMass_card]
      set m := (Finset.univ.filter fun j => X j ∈ Ico ((i:ℝ)/k) (((i:ℝ)+1)/k)).card
      have h3 : (m:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast Nat.le_self_pow two_ne_zero m
      have h4 : ((m:ℝ)/n)^2/(1/k) = (m:ℝ)^2 * (k/n^2) := by field_simp
      have h5 : (m:ℝ)/n * (k/n) = m * (k/n^2) := by field_simp
      rw [h4, h5]; gcongr
    calc (k:ℝ)/n = ∑ e ∈ evenBins k, sampleMass X e.1 e.2 * ((k:ℝ)/n) := by
          rw [← Finset.sum_mul, hm, one_mul]
      _ ≤ _ := Finset.sum_le_sum h2
  have hg := histogram_memLp X (evenBins k)
  have hf := h1_memLp h
  have ii {φ : ℝ → ℝ} (hφ : Integrable φ unitVol) : IntervalIntegrable φ volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hφ
  have h2 : ∫ x in (0:ℝ)..1, (histogram X (evenBins k) x ^ 2 / 2 - f x ^ 2) ≤
      histLoss f X (evenBins k) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (((ii hg.integrable_sq).div_const 2).sub (ii hf.integrable_sq))
      (ii (hg.sub hf).integrable_sq) fun x _ => ?_
    nlinarith [sq_nonneg (histogram X (evenBins k) x - 2 * f x)]
  rw [intervalIntegral.integral_sub ((ii hg.integrable_sq).div_const 2) (ii hf.integrable_sq),
    intervalIntegral.integral_div] at h2
  linarith

theorem sample_inside (h : H1Density f) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw f n, (∀ i, X i ∈ Ioo (0:ℝ) 1) ∧ Function.Injective X :=
  (SharpCount.sample_regular h n).mono fun _ hX => ⟨hX.1.mem, SharpCount.reg_injective hX.1⟩

/-- There is a best number of equal bins. -/
theorem exists_bestEven (h : H1Density f) (hn : 0 < n) : ∃ k, BestEven f n k := by
  have := sampleLaw_prob h n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set F := ∫ x in (0:ℝ)..1, f x ^ 2
  have h1 {k : ℕ} (hk : 0 < k) : (k:ℝ)/n/2 - F ≤ evenRisk f n k := by
    have : ∫ _ : Fin n → ℝ, ((k:ℝ)/n/2 - F) ∂sampleLaw f n ≤ evenRisk f n k :=
      integral_mono_ae (integrable_const _) (even_integrable h hn hk)
        ((sample_inside h n).mono fun X hX => even_large h hn (fun i => Ioo_subset_Ico_self (hX.1 i)) hk)
    simpa using this
  obtain ⟨K, hK⟩ := exists_nat_gt ((evenRisk f n 1 + F) * 2 * n)
  obtain ⟨k, hk, hm⟩ := Finset.exists_min_image (Finset.Icc 1 (K+1)) (evenRisk f n) ⟨1, by simp⟩
  refine ⟨k, (Finset.mem_Icc.mp hk).1, fun j hj => ?_⟩
  rcases le_or_gt j (K+1) with h2 | h2
  · exact hm j (Finset.mem_Icc.mpr ⟨hj, h2⟩)
  · refine (hm 1 (by simp)).trans (le_trans ?_ (h1 hj))
    have h3 : (K:ℝ) ≤ j := by exact_mod_cast (by omega : K ≤ j)
    have h4 : evenRisk f n 1 + F ≤ (j:ℝ)/n/2 := by
      rw [div_div, le_div_iff₀ (by positivity)]; nlinarith
    linarith

/-- The best equal bins have mean loss at most a constant times n^{-2/3}. -/
theorem best_upper (h : H1Density f) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ k, BestEven f n k →
    evenRisk f n k ≤ C * (n:ℝ)^(-(2/3):ℝ) := by
  obtain ⟨C, hC, H⟩ := cbrtBins_loss h
  refine ⟨C + 1, by positivity, fun n hn k hk => (hk.2 _ (cbrt_ceil_pos hn)).trans ?_⟩
  have := sampleLaw_prob h n
  obtain ⟨-, h2, h3⟩ := H n hn
  have hT : 0 < cbrt n := zero_lt_one.trans_le (cbrt_ge_one hn)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e : (n:ℝ)^(-(2/3):ℝ) = 1/cbrt n^2 := by
    rw [cbrt, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le, one_div, ← Real.rpow_neg hn'.le]
    norm_num
  have h4 : evenRisk f n ⌈cbrt n⌉₊ ≤
      ∫ X, (cbrt n^2 * histLoss f X (cbrtBins n) ^ 2 + 1/cbrt n^2) ∂sampleLaw f n := by
    refine integral_mono (even_integrable h (by omega) (cbrt_ceil_pos hn))
      ((h2.const_mul _).add (integrable_const _)) fun X => ?_
    change histLoss f X (cbrtBins n) ≤ cbrt n^2 * histLoss f X (cbrtBins n)^2 + 1/cbrt n^2
    set y := histLoss f X (cbrtBins n)
    have h5 : 0 ≤ (cbrt n * y - 1/cbrt n)^2 := sq_nonneg _
    have h6 : (cbrt n * y - 1/cbrt n)^2 = cbrt n^2 * y^2 + 1/cbrt n^2 - 2*y := by field_simp; ring
    have h7 : 0 ≤ y := histLoss_nonneg _ _ _
    linarith
  rw [integral_add (h2.const_mul _) (integrable_const _), integral_const_mul] at h4
  simp only [integral_const, probReal_univ, one_smul] at h4
  rw [e]
  have h5 : cbrt n^2 * (C/cbrt n^4) = C * (1/cbrt n^2) := by field_simp
  linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (cbrt n))]

/-- **The rate from a safe start.** Let f be a density in H¹[0,1] that is not uniform. For every
sample start from the best number k of equal bins, and add cuts in any way that lowers the true
loss at each step. The expected final loss is between two positive multiples of n^{-2/3}. The
integral ∫⁻ is the expectation if the final loss is measurable, and the bounds do not need that. -/
theorem safe_rate (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ k, BestEven f n k →
      ∀ P : ∀ X : Fin n → ℝ, ℕ → List (Cut (List.ofFn X)),
      (∀ X, Splitting f (cutAt X 0) (cutAt X 1) (evenStart X k) (P X)) →
      ENNReal.ofReal (a * (n:ℝ)^(-(2/3):ℝ)) ≤
        ∫⁻ X, ENNReal.ofReal (finalLoss f (cutAt X 0) (cutAt X 1) (P X)) ∂sampleLaw f n ∧
      ∫⁻ X, ENNReal.ofReal (finalLoss f (cutAt X 0) (cutAt X 1) (P X)) ∂sampleLaw f n ≤
        ENNReal.ofReal (C * (n:ℝ)^(-(2/3):ℝ)) := by
  obtain ⟨C, hC, hu⟩ := best_upper h
  have hL := mul_pos sharpC_pos (Information.J_pos h hne)
  set L := sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)
  refine ⟨L/2, C, half_pos hL, hC, ?_⟩
  filter_upwards [(oracle_tendsto h).eventually (lt_mem_nhds (half_lt_self hL)),
    eventually_ge_atTop 1] with n h1 hn k hk P hP
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · have h2 : L/2 * (n:ℝ)^(-(2/3):ℝ) ≤ ∫ X, oracleLoss f X ∂sampleLaw f n := by
      rw [Real.rpow_neg hn'.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
      exact h1.le
    refine (ENNReal.ofReal_le_ofReal h2).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal ((oracle_risk h).choose_spec.2 n hn).1
      (ae_of_all _ fun X => oracleLoss_nonneg f X)]
    refine lintegral_mono_ae ((sample_inside h n).mono fun X hX => ENNReal.ofReal_le_ofReal ?_)
    exact le_ciInf fun m => oracle_le h hX.2
      ((hP X).cuts (cuts_cutAt X (even_chain hk.1).1) m)
  · refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hu n hn k hk))
    rw [evenRisk, ofReal_integral_eq_lintegral_ofReal (even_integrable h hn hk.1)
      (ae_of_all _ fun X => histLoss_nonneg f X _)]
    exact lintegral_mono fun X => ENNReal.ofReal_le_ofReal (safe_start h X hk.1 (hP X))

end GreedySafe
