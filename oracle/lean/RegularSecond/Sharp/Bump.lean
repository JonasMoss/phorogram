module

public import RegularSecond.Shared.Risk

/-! # The bump $30t^2(1-t)^2$ -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- A density on [0,1] with a Lipschitz derivative. -/
def psi (t : ℝ) : ℝ := 30 * max 0 (t * (1 - t)) ^ 2

def psi' (t : ℝ) : ℝ := 60 * max 0 (t * (1 - t)) * (1 - 2 * t)

theorem psi_nonneg (t : ℝ) : 0 ≤ psi t := by unfold psi; positivity

theorem par_eq_zero {t : ℝ} (ht : t ∉ Ioo (0:ℝ) 1) : max 0 (t * (1 - t)) = 0 := by
  refine max_eq_left ?_
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
  rcases ht with h | h <;> nlinarith

theorem par_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : max 0 (t * (1 - t)) = t * (1 - t) :=
  max_eq_right (mul_nonneg ht.1 (by linarith [ht.2]))

theorem psi_eq_zero {t : ℝ} (ht : t ∉ Ioo (0:ℝ) 1) : psi t = 0 := by simp [psi, par_eq_zero ht]

theorem psi'_eq_zero {t : ℝ} (ht : t ∉ Ioo (0:ℝ) 1) : psi' t = 0 := by simp [psi', par_eq_zero ht]

theorem psi_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : psi t = 30 * (t * (1 - t)) ^ 2 := by
  rw [psi, par_eq ht]

theorem psi_le (t : ℝ) : psi t ≤ 2 := by
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · rw [psi_eq ht]
    have h1 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1/2)]
    have h2 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    nlinarith
  · rw [psi_eq_zero fun h => ht (Ioo_subset_Icc_self h)]; norm_num

theorem abs_psi'_le (t : ℝ) : |psi' t| ≤ 15 := by
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · rw [psi', par_eq ht]
    have h1 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1/2)]
    have h2 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    have h3 : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [abs_mul, abs_of_nonneg (by positivity)]
    nlinarith [abs_nonneg (1 - 2 * t)]
  · rw [psi'_eq_zero fun h => ht (Ioo_subset_Icc_self h)]; norm_num

theorem continuous_psi : Continuous psi := by unfold psi; fun_prop

theorem continuous_psi' : Continuous psi' := by unfold psi'; fun_prop

theorem hasDerivAt_psi (t : ℝ) : HasDerivAt psi (psi' t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * t) t := by
    refine ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)).congr_deriv ?_
    simp; ring
  have h2 : HasDerivAt (fun u : ℝ => max 0 u ^ 2) (2 * max 0 (t * (1 - t))) (t * (1 - t)) := by
    rcases lt_trichotomy (t * (1 - t)) 0 with h | h | h
    · rw [max_eq_left h.le, mul_zero]
      refine (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with u hu
      simp [max_eq_left (le_of_lt (mem_Iio.mp hu))]
    · rw [h, max_self, mul_zero, hasDerivAt_iff_isLittleO]
      have h3 : (fun u : ℝ => u ^ 2) =o[nhds 0] fun u => u := by
        simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two
      refine Asymptotics.IsBigO.trans_isLittleO ?_ (by simpa using h3)
      refine Asymptotics.IsBigO.of_bound 1 (.of_forall fun u => ?_)
      simp only [max_self, smul_zero, sub_zero, one_mul, Real.norm_eq_abs, abs_pow]
      rw [zero_pow two_ne_zero, sub_zero, abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) (le_abs_self _)
    · rw [max_eq_right h.le]
      refine ((hasDerivAt_pow 2 (t * (1 - t))).congr_deriv (by simp)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with u hu
      rw [max_eq_right (le_of_lt (mem_Ioi.mp hu))]
  refine ((h2.comp t h1).const_mul 30).congr_deriv ?_
  rw [psi']; ring

/-- Clamp to [0,1]. -/
def clamp (t : ℝ) : ℝ := max 0 (min t 1)

theorem clamp_mem (t : ℝ) : clamp t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem abs_clamp_sub (s t : ℝ) : |clamp s - clamp t| ≤ |s - t| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  simp

theorem psi'_clamp (t : ℝ) : psi' t = psi' (clamp t) := by
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · rw [clamp, min_eq_left ht.2, max_eq_right ht.1]
  · rw [psi'_eq_zero fun h => ht (Ioo_subset_Icc_self h)]
    symm
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    refine psi'_eq_zero ?_
    rcases ht with h | h
    · rw [clamp, min_eq_left (by linarith), max_eq_left h.le]; simp
    · rw [clamp, min_eq_right h.le]; simp

theorem psi'_lip (s t : ℝ) : |psi' s - psi' t| ≤ 120 * |s - t| := by
  rw [psi'_clamp s, psi'_clamp t]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (abs_clamp_sub s t) (by norm_num))
  obtain ⟨hs1, hs2⟩ := clamp_mem s
  obtain ⟨ht1, ht2⟩ := clamp_mem t
  rw [psi', psi', par_eq (clamp_mem s), par_eq (clamp_mem t)]
  set u := clamp s
  set v := clamp t
  have h : 60 * (u * (1 - u)) * (1 - 2 * u) - 60 * (v * (1 - v)) * (1 - 2 * v) =
      60 * (1 - 3 * (u + v) + 2 * (u ^ 2 + u * v + v ^ 2)) * (u - v) := by ring
  rw [h, abs_mul]
  refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg _)
  · nlinarith [sq_nonneg (u - v), sq_nonneg (u + v - 1), mul_nonneg hs1 ht1]
  · nlinarith [mul_nonneg hs1 (sub_nonneg.mpr hs2), mul_nonneg ht1 (sub_nonneg.mpr ht2),
      mul_nonneg hs1 (sub_nonneg.mpr ht2), mul_nonneg ht1 (sub_nonneg.mpr hs2)]

theorem one_le_psi {t : ℝ} (h1 : 1/4 ≤ t) (h2 : t ≤ 3/4) : 1 ≤ psi t := by
  rw [psi_eq ⟨by linarith, by linarith⟩]
  have : 3 / 16 ≤ t * (1 - t) := by nlinarith
  nlinarith

theorem psi_incr {s t : ℝ} (h1 : 1/8 ≤ s) (h2 : s ≤ t) (h3 : t ≤ 1/4) :
    3 * (t - s) ≤ psi t - psi s := by
  rw [psi_eq ⟨by linarith, by linarith⟩, psi_eq ⟨by linarith, by linarith⟩]
  have a1 : 7/64 ≤ s * (1 - s) := by nlinarith
  have a2 : 7/64 ≤ t * (1 - t) := by nlinarith
  have a3 : (t - s) / 2 ≤ t * (1 - t) - s * (1 - s) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr a3) (by linarith : 0 ≤ t * (1 - t) + s * (1 - s)),
    mul_nonneg (sub_nonneg.mpr h2) (by linarith : 0 ≤ t * (1 - t) + s * (1 - s) - 14/64)]

theorem psi_eq_indicator (g : ℝ → ℝ) (hg : g 0 = 0) :
    (fun t => g (psi t)) = (Ioc (0:ℝ) 1).indicator fun t => g (30 * (t * (1 - t)) ^ 2) := by
  ext t
  by_cases ht : t ∈ Ioc (0:ℝ) 1
  · rw [indicator_of_mem ht, psi_eq ⟨ht.1.le, ht.2⟩]
  · rw [indicator_of_notMem ht, psi_eq_zero fun h => ht ⟨h.1, h.2.le⟩, hg]

theorem integrable_psi : Integrable psi := by
  refine continuous_psi.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (K := Icc 0 1) fun t ht => ?_)
  by_contra h
  exact ht (psi_eq_zero fun h' => h (Ioo_subset_Icc_self h'))

theorem integrable_psi'_sq : Integrable fun t => psi' t ^ 2 := by
  refine (continuous_psi'.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (K := Icc 0 1) fun t ht => ?_)
  by_contra h
  exact ht (by simp [psi'_eq_zero fun h' => h (Ioo_subset_Icc_self h')])

theorem integral_psi : ∫ t, psi t = 1 := by
  change ∫ t, id (psi t) = 1
  rw [psi_eq_indicator id rfl, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp only [id]
  have h (t : ℝ) : 30 * (t * (1 - t)) ^ 2 = 30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4 := by ring
  simp only [h]
  have hi {g : ℝ → ℝ} (hg : Continuous g) : IntervalIntegrable g volume 0 1 :=
    hg.intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    intervalIntegral.integral_sub (hi (by fun_prop)) (hi (by fun_prop))]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  norm_num

end OracleCount.RegularSecond
