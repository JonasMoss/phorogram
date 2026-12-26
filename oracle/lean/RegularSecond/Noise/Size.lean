module

public import RegularSecond.Noise.PhiGauss
public import RegularSecond.Noise.CovLimit
public import RegularSecond.Select.Bias

/-! # Variances and covariances of the projected grid forms -/

open MeasureTheory Set Filter Real Matrix
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {f f' : ℝ → ℝ} {K n m m' M : ℕ} {a : ℕ → ℝ} {v F : ℝ}

theorem gCov_abs_le {κ : Type*} [Fintype κ] (A A' : Matrix κ κ ℝ) (b b' : κ → ℝ) :
    |gCov A b A' b'| ≤ (gVar A b + gVar A' b') / 2 := by
  have h (s : ℝ) (hs : s ^ 2 = 1) : 0 ≤ gVar A b + gVar A' b' + 2 * (s * gCov A b A' b') := by
    have e : gVar A b + gVar A' b' + 2 * (s * gCov A b A' b') =
        2 * ∑ j, ∑ k, (A j k + s * A' j k) ^ 2 + ∑ j, (b j + s * b' j) ^ 2 := by
      have e1 (x y : ℝ) : (x + s * y) ^ 2 = x * x + y * y + 2 * s * (x * y) := by
        linear_combination y ^ 2 * hs
      simp only [gVar, gCov, e1, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    rw [e]; positivity
  rw [abs_le]
  constructor <;> linarith [h 1 (by norm_num), h (-1) (by norm_num)]

theorem flat (hf : UnitDensity f f') : ∃ F : ℝ, 1 ≤ F ∧ Flat f F := by
  obtain ⟨F, hF, h⟩ := hf.bounded
  exact ⟨F, hF, hf.measurable, fun x => by rw [abs_of_nonneg (hf.nonneg x)]; exact h x, hf.outside⟩

theorem bias_bound (hf : UnitDensity f f') : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
    0 ≤ bias f (1 / m) 0 ∧ bias f (1 / m) 0 ≤ C / m ^ 2 := by
  obtain ⟨C, hC, h⟩ := hf.bias_expansion
  obtain ⟨s, C', hs, -⟩ := hf.slopeData
  have hA := hs.energy_nonneg
  refine ⟨slopeEnergy f' + C, by positivity, fun m hm => ⟨integral_nonneg fun _ => sq_nonneg _, ?_⟩⟩
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h1 := (abs_le.mp (h m hm)).2
  have h2 : C / ((m:ℝ) ^ 2 * √m) ≤ C / m ^ 2 := by
    gcongr; nlinarith [one_le_sqrt.mpr hm', sq_nonneg (m:ℝ)]
  have h3 : slopeEnergy f' / (12 * (m:ℝ) ^ 2) ≤ slopeEnergy f' / m ^ 2 := by
    gcongr; nlinarith [sq_nonneg (m:ℝ)]
  rw [add_div]; linarith

theorem linJ_bound (hf : UnitDensity f f') : ∃ L : ℝ, 0 < L ∧ ∀ m m' : ℕ, 0 < m → 0 < m' →
    |linJ f m m'| ≤ L := by
  obtain ⟨F, hF, hb⟩ := hf.bounded
  obtain ⟨C, hC, h⟩ := bias_bound hf
  refine ⟨F * C, by positivity, fun m m' hm hm' => ?_⟩
  have i (m : ℕ) (hm : 0 < m) : Integrable fun x => (f x - avg f (1 / m) 0 x) ^ 2 :=
    (hf.memLp.sub (memLp_avg (a := 0) (by positivity : (0:ℝ) < 1 / m) hf.memLp)).integrable_sq
  have j (m : ℕ) (hm : 0 < m) : ∫ x in (0:ℝ)..1, (m:ℝ) ^ 2 * (f x - avg f (1 / m) 0 x) ^ 2 ≤ C := by
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
    calc _ ≤ (m:ℝ) ^ 2 * bias f (1 / m) 0 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_le_integral (i m hm) (.of_forall fun _ => sq_nonneg _)
      _ ≤ (m:ℝ) ^ 2 * (C / m ^ 2) := by gcongr; exact (h m hm).2
      _ = C := by field_simp
  have i' (m : ℕ) (hm : 0 < m) : IntervalIntegrable
      (fun x => (m:ℝ) ^ 2 * (f x - avg f (1 / m) 0 x) ^ 2) volume 0 1 :=
    ((i m hm).const_mul _).intervalIntegrable
  have key := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (f := fun x => (m * (f x - avg f (1 / m) 0 x)) * (m' * (f x - avg f (1 / m') 0 x)) * f x)
    (g := fun x => F / 2 * ((m:ℝ) ^ 2 * (f x - avg f (1 / m) 0 x) ^ 2 +
      (m':ℝ) ^ 2 * (f x - avg f (1 / m') 0 x) ^ 2)) (μ := volume)
    (.of_forall fun x _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg x), ← mul_pow, ← mul_pow]
      set p := (m:ℝ) * (f x - avg f (1 / m) 0 x)
      set q := (m':ℝ) * (f x - avg f (1 / m') 0 x)
      have : |p * q| ≤ (p ^ 2 + q ^ 2) / 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (p + q), sq_nonneg (p - q)]
      calc _ ≤ (p ^ 2 + q ^ 2) / 2 * F := mul_le_mul this (hb x) (hf.nonneg x) (by positivity)
        _ = _ := by ring)
    (((i' m hm).add (i' m' hm')).const_mul _)
  refine key.trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (i' m hm) (i' m' hm')]
  calc _ ≤ F / 2 * (C + C) := by gcongr <;> exact j _ ‹_›
    _ = _ := by ring

theorem dot_grid (hf : UnitDensity f f') (hn : 0 < n) (hm : 0 < m) (hm' : 0 < m')
    (hM : 0 < M) (hd : m ∣ M) (hd' : m' ∣ M) : gridB v f n M m ⬝ᵥ gridB v f n M m' =
      v ^ 2 / (n * m * m') * linJ f m m' +
      (v ^ 2 / n * oneGrid f m + v ^ 2 / n * oneGrid f m' -
        v ^ 2 / n * ∫ x in (0:ℝ)..1, f x * f x * f x) := by
  obtain ⟨F, -, hF⟩ := flat hf
  have h1 := gCov_grid (K := 0) (a := lossWeights) (v := v) hF hf.nonneg hn hm hm' hM hd hd'
  have h2 := gCov_grid (K := 0) (a := lossWeights) (v := 0) hF hf.nonneg hn hm hm' hM hd hd'
  have h3 (m : ℕ) : gridB 0 f n M m = 0 := by ext k; simp [gridB]
  rw [gCov_fro, h3, h3, zero_dotProduct] at h2
  rw [gCov_fro] at h1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul, add_zero,
    sub_zero] at h2
  linarith

/-- Covariances before the projection. All terms that involve one grid only have cancelled. -/
theorem gCov_diff (hf : UnitDensity f f') (hn : 0 < n) (hm : 0 < m) (hm' : 0 < m') (hM : 0 < M)
    (hd : m ∣ M) (hd' : m' ∣ M) :
    gCov (gridA K a f n M m) (gridB v f n M m - gridB v f n M M)
      (gridA K a f n M m') (gridB v f n M m' - gridB v f n M M) =
      2 * m' / n ^ 2 * quadJ K a f m m' + v ^ 2 / (n * m * m') * linJ f m m' +
      v ^ 2 / (n * M) * (linJ f M M / M - linJ f m M / m - linJ f M m' / m') := by
  obtain ⟨F, -, hF⟩ := flat hf
  have h2 := gCov_grid (K := K) (a := a) (v := 0) hF hf.nonneg hn hm hm' hM hd hd'
  have h3 (m : ℕ) : gridB 0 f n M m = 0 := by ext k; simp [gridB]
  rw [gCov_fro, h3, h3, zero_dotProduct] at h2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul, add_zero,
    sub_zero] at h2
  rw [gCov_fro, h2, sub_dotProduct, dotProduct_sub, dotProduct_sub, dot_grid hf hn hm hm' hM hd hd',
    dot_grid hf hn hm hM hM hd dvd_rfl, dot_grid hf hn hM hm' hM dvd_rfl hd',
    dot_grid hf hn hM hM hM dvd_rfl dvd_rfl]
  have a1 : (m:ℝ) ≠ 0 := by positivity
  have a2 : (m':ℝ) ≠ 0 := by positivity
  have a3 : (M:ℝ) ≠ 0 := by positivity
  have a4 : (n:ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- The component of the linear coefficients along $\sqrt\pi$. -/
theorem root_dot (hf : UnitDensity f f') (hm : 0 < m) (hM : 0 < M) (hd : m ∣ M) :
    rootPr f M ⬝ᵥ (gridB v f n M m - gridB v f n M M) =
      v / √n * (bias f (1 / M) 0 - bias f (1 / m) 0) := by
  have h (m : ℕ) (hm : 0 < m) (hd : m ∣ M) : rootPr f M ⬝ᵥ gridB v f n M m =
      v / √n * ((∫ x, f x ^ 2) - bias f (1 / m) 0) := by
    obtain ⟨r, rfl⟩ := hd
    have hr : 0 < r := Nat.pos_of_mul_pos_left hM
    rw [← sum_pr_sq hf hm]
    have e : ∑ j ∈ Finset.range m, pr f m j ^ 2 =
        ∑ k ∈ Finset.range (m * r), pr f m (k / r) * pr f (m * r) k := by
      rw [← regroup]
      exact Finset.sum_congr rfl fun j hj => by
        rw [pr_block hf hm hr (Finset.mem_range.mp hj), pow_two]
    rw [e, ← Fin.sum_univ_eq_sum_range fun k => pr f m (k / r) * pr f (m * r) k, dotProduct,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : √(pr f (m * r) k) * √(pr f (m * r) k) = pr f (m * r) k := mul_self_sqrt (hf.pr_nonneg _ _)
    rw [rootPr, gridB, Nat.mul_div_cancel_left r hm]
    linear_combination (v / √n * (m * pr f m (k / r))) * this
  rw [dotProduct_sub, h m hm hd, h M hM dvd_rfl]; ring

end OracleCount.RegularSecond.Noise
