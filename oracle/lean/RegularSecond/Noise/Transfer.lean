module

public import RegularSecond.Noise.Compare
public import RegularSecond.Noise.Frame

/-! # From the sample to a normal vector on the whole menu

All local forms with m in the menu are, up to a power of log n over n, forms in one normal vector.
So probabilities of events about the family can be computed in the Gaussian model. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {f f' : ℝ → ℝ} {K : ℕ} {a : ℕ → ℝ} {v : ℝ}

theorem measurable_form (hf : UnitDensity f f') (K : ℕ) (a : ℕ → ℝ) (v : ℝ) (n m : ℕ) :
    Measurable fun X : Fin n → ℝ => form K a v f m X := by
  have h1 (j : ℕ) := measurable_xi f m n j
  have h2 := measurable_avg f (1 / m)
  have h3 := hf.measurable
  unfold form quadPart slopePart
  fun_prop

/-- Logarithms are small against powers. -/
theorem log_pow_le (k : ℕ) (C : ℝ) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, C * log n ^ k ≤ (n:ℝ) ^ p := by
  have h := (isLittleO_log_rpow_rpow_atTop (s := p) (k:ℝ) hp).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2 := (h.const_mul |C|).eventually (gt_mem_nhds (show |C| * 0 < 1 by simp))
  filter_upwards [h2, eventually_ge_atTop 1] with n h3 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, rpow_natCast] at h3
  rw [← mul_div_assoc, div_lt_one (by positivity)] at h3
  have : 0 ≤ log (n:ℝ) ^ k := pow_nonneg (log_natCast_nonneg n) k
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) this).trans h3.le

/-- For a fine grid the slope part is as small as we like. -/
theorem slope_small (hf : UnitDensity f f') {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ M : ℕ, N ≤ M → 0 < M →
    ∀ {n : ℕ} {X : Fin n → ℝ}, 0 < n → Inside X → |slopePart f M X| ≤ 2 * ε := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun M hNM hM n X hn hX => ?_⟩
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : 1 / (M:ℝ) < δ := by
    rw [div_lt_comm₀ hM' hδ]; exact hN.trans_le (by exact_mod_cast hNM)
  have key {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : |avg f (1 / M) 0 x - f x| ≤ ε := by
    have hh : (0:ℝ) < 1 / M := by positivity
    have hxc : x ∈ cell (1 / (M:ℝ)) 0 (bin (1 / M) 0 x) := (bin_eq_iff hh).mp rfl
    obtain ⟨j, hj, hje⟩ : ∃ j ∈ Finset.range M, (j:ℤ) = bin (1 / M) 0 x := by
      by_contra hc; push Not at hc; exact cell_outside hM hc hxc hx
    have hxu : x ∈ ucell M j := by rw [ucell, hje]; exact hxc
    have hsub := ucell_subset hM (Finset.mem_range.mp hj)
    have e : avg f (1 / M) 0 x - f x = M * ∫ y in ucell M j, (f y - f x) := by
      rw [avg_ucell hM hxu, integral_sub hf.integrable.integrableOn
        (integrableOn_const (volume_ucell_ne M j)), setIntegral_const, volume_ucell hM, smul_eq_mul]
      field_simp
    have h2 := norm_setIntegral_le_of_norm_le_const (C := ε) (f := fun y => f y - f x)
      (volume_ucell_ne M j).lt_top fun y hy => by
        refine (h y (Ioc_subset_Icc_self (hsub hy)) x (Ioc_subset_Icc_self hx) ?_).le
        rw [mem_ucell] at hy hxu
        have : ((j:ℝ) + 1) / M = j / M + 1 / M := by ring
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hy.1, hy.2, hxu.1, hxu.2]
    rw [volume_ucell hM] at h2
    rw [e, abs_mul, abs_of_pos hM']
    calc _ ≤ M * (ε * (1 / M)) := by gcongr; exact h2
      _ = ε := by field_simp
  have a1 : |(∑ i, (avg f (1 / M) 0 (X i) - f (X i))) / n| ≤ ε := by
    rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ε fun i _ =>
      key (hX i)).trans_eq ?_)
    simp [mul_comm]
  have a2 : |∫ x in (0:ℝ)..1, (avg f (1 / M) 0 x - f x) * f x| ≤ ε := by
    have hi : IntervalIntegrable (fun x => ε * f x) volume 0 1 :=
      (hf.integrable.const_mul ε).intervalIntegrable
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (f := fun x => (avg f (1 / M) 0 x - f x) * f x) (.of_forall fun x hx => ?_) hi).trans_eq ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg x)]
      exact mul_le_mul_of_nonneg_right (key hx) (hf.nonneg x)
    · rw [intervalIntegral.integral_const_mul, hf.mass, mul_one]
  rw [slopePart]
  exact (abs_sub _ _).trans (by linarith)

open scoped Classical in
/-- The menu as a finite set. -/
def menuF (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter fun m => m ∈ menu n

theorem mem_menuF {n m : ℕ} : m ∈ menuF n ↔ (1 ≤ m ∧ m ≤ n) ∧ m ∈ menu n := by
  classical
  simp [menuF]

theorem card_menuF (n : ℕ) : (menuF n).card ≤ n := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem menu_facts : ∀ᶠ n : ℕ in atTop, 2 ≤ log (n:ℝ) ∧ (∀ m ∈ menu n, 1 ≤ m ∧ m ≤ n) := by
  filter_upwards [log_pow_le 1 1 (p := 2/3) (by norm_num), eventually_ge_atTop 1,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2]
    with n h1 hn hL
  simp only [Function.comp] at hL
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨hL, fun m hm => ⟨?_, ?_⟩⟩
  · have : (0:ℝ) < m := (by positivity : (0:ℝ) < (n:ℝ) ^ (1/3:ℝ) / log n).trans_le hm.1
    exact_mod_cast this
  · have h2 := hm.2
    rw [one_mul, pow_one] at h1
    have h3 : (n:ℝ) ^ (1/3:ℝ) * (n:ℝ) ^ (2/3:ℝ) = n := by
      rw [← rpow_add hn']; norm_num
    have : (m:ℝ) ≤ n := h2.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq h3)
    exact_mod_cast this

/-- Bounds on the menu. -/
theorem menu_size {n m : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ log (n:ℝ)) (hm : m ∈ menu n) :
    √(vSize n m) ≤ 2 * log n ^ 2 * (√m / n) ∧
    (m / n : ℝ) * √(2 * (m / n)) ≤ 2 * log n ^ 2 / n ∧ ((m / n : ℝ)) ^ 2 ≤ log n ^ 2 / n := by
  set L := log (n:ℝ)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  set t := (n:ℝ) ^ (1/3:ℝ)
  have ht : 1 ≤ t := one_le_rpow hn' (by norm_num)
  have ht3 : t ^ 3 = n := by rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
  obtain ⟨h1, h2⟩ := hm
  have hm0 : (0:ℝ) < m := (by positivity : (0:ℝ) < t / L).trans_le h1
  have h1' : t ≤ m * L := by rwa [div_le_iff₀ (by positivity)] at h1
  have hmn : (m / n : ℝ) ≤ L / t ^ 2 := by
    rw [← ht3, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (m:ℝ) * t ^ 2 ≤ t * L * t ^ 2 := by gcongr
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · have h3 : (n:ℝ) ≤ m ^ 3 * L ^ 3 := by rw [← ht3, ← mul_pow]; gcongr
    have h4 : vSize n m ≤ (2 * L ^ 2 * (√m / n)) ^ 2 := by
      rw [mul_pow, div_pow, sq_sqrt hm0.le, vSize]
      have h5 : 1 / ((n:ℝ) * m ^ 2) ≤ L ^ 3 * (m / n ^ 2) := by
        rw [div_le_iff₀ (by positivity)]
        calc (1:ℝ) = n / n := (div_self (by positivity)).symm
          _ ≤ m ^ 3 * L ^ 3 / n := by gcongr
          _ = _ := by field_simp
      have h6 : 1 + L ^ 3 ≤ (2 * L ^ 2) ^ 2 := by
        have : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
        nlinarith [one_le_pow₀ hL (n := 4)]
      calc _ ≤ (1 + L ^ 3) * ((m:ℝ) / n ^ 2) := by linarith
        _ ≤ _ := by gcongr
    exact (sqrt_le_sqrt h4).trans_eq (sqrt_sq (by positivity))
  · have h3 : √(2 * (m / n : ℝ)) ≤ 2 * L / t := by
      refine (sqrt_le_sqrt (show 2 * (m / n : ℝ) ≤ (2 * L / t) ^ 2 from ?_)).trans_eq
        (sqrt_sq (by positivity))
      calc _ ≤ 2 * (L / t ^ 2) := by gcongr
        _ ≤ 4 * L * (L / t ^ 2) := by gcongr; linarith
        _ = _ := by ring
    calc _ ≤ L / t ^ 2 * (2 * L / t) := by gcongr
      _ = _ := by rw [← ht3]; field_simp
  · calc _ ≤ (L / t ^ 2) ^ 2 := by gcongr
      _ = L ^ 2 / (t ^ 3 * t) := by field_simp
      _ ≤ L ^ 2 / (t ^ 3 * 1) := by gcongr
      _ = _ := by rw [ht3, mul_one]

end OracleCount.RegularSecond.Noise
