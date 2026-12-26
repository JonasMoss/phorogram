module

public import RegularSecond.Shared.Reduce

/-! # Upper bounds from the slope

The bias is at most h²‖f'‖², so the best fixed grid has risk of order $n^{-2/3}$. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {h a : ℝ} {f f' : ℝ → ℝ} {n : ℕ}

theorem slope_sq (hf : Density f f') {x y : ℝ} (hxy : x ≤ y) :
    (f y - f x) ^ 2 ≤ (y - x) * ∫ t in Ioc x y, f' t ^ 2 := by
  rcases hxy.eq_or_lt with rfl | h
  · simp
  · have h1 := mass_sq_le (a := x) (sub_pos.mpr h) hf.slope 0
    have h2 : cell (y - x) x 0 = Ioc x y := by simp [cell]
    rw [mass, h2, ← intervalIntegral.integral_of_le hxy, ← hf.ftc] at h1
    exact h1

/-- Inside a set that contains the interval between two points. -/
theorem slope_sq_le (hf : Density f f') {x y l r : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
    (f y - f x) ^ 2 ≤ |y - x| * ∫ t in Ioc l r, f' t ^ 2 := by
  wlog hxy : x ≤ y generalizing x y
  · have := this hy hx (le_of_not_ge hxy)
    rwa [abs_sub_comm, show (f y - f x) ^ 2 = (f x - f y) ^ 2 by ring]
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
  refine (slope_sq hf hxy).trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hxy))
  exact setIntegral_mono_set hf.slope.integrable_sq.integrableOn
    (.of_forall fun _ => sq_nonneg _) (Ioc_subset_Ioc hx.1 hy.2).eventuallySubset

theorem avg_error (hf : Density f f') (hh : 0 < h) (x : ℝ) :
    (f x - avg f h a x) ^ 2 ≤ h * ∫ t in cell h a (bin h a x), f' t ^ 2 := by
  set j := bin h a x
  have hx : x ∈ cell h a j := (bin_eq_iff hh).mp rfl
  set A := h * ∫ t in cell h a j, f' t ^ 2
  have hA : 0 ≤ A := mul_nonneg hh.le (setIntegral_nonneg (measurableSet_cell h a j)
    fun _ _ => sq_nonneg _)
  have h1 (y : ℝ) (hy : y ∈ cell h a j) : |f x - f y| ≤ √A := by
    refine Real.abs_le_sqrt ((slope_sq_le hf (Ioc_subset_Icc_self hy)
      (Ioc_subset_Icc_self hx)).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (setIntegral_nonneg (measurableSet_cell h a j)
      fun _ _ => sq_nonneg _)
    exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have h2 : f x - avg f h a x = (∫ y in cell h a j, (f x - f y)) / h := by
    rw [integral_sub (integrableOn_const (volume_cell_ne_top j)) hf.integrable.integrableOn,
      setIntegral_const_cell hh]
    change _ = (_ - mass f h a j) / h
    rw [avg]
    field_simp
    rfl
  have h3 := norm_setIntegral_le_of_norm_le_const (volume_cell_ne_top (h := h) (a := a) j).lt_top
    fun y hy => (Real.norm_eq_abs (f x - f y)).le.trans (h1 y hy)
  rw [volume_cell hh, Real.norm_eq_abs] at h3
  have h4 : |f x - avg f h a x| ≤ √A := by
    rw [h2, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    exact h3
  calc _ = |f x - avg f h a x| ^ 2 := (sq_abs _).symm
    _ ≤ √A ^ 2 := by gcongr
    _ = A := Real.sq_sqrt hA

theorem bias_le (hf : Density f f') (hh : 0 < h) (a : ℝ) :
    bias f h a ≤ h ^ 2 * ∫ t, f' t ^ 2 := by
  have h1 := hasSum_cells (a := a) hh (hf.sq.sub (memLp_avg (a := a) hh hf.sq)).integrable_sq
  have h2 := (hasSum_cells (a := a) hh hf.slope.integrable_sq).mul_left (h ^ 2)
  refine hasSum_le (fun j => ?_) h1 h2
  calc _ ≤ ∫ _ in cell h a j, h * ∫ t in cell h a j, f' t ^ 2 := by
        refine setIntegral_mono_on (hf.sq.sub (memLp_avg hh hf.sq)).integrable_sq.integrableOn
          (integrableOn_const (volume_cell_ne_top j)) (measurableSet_cell h a j) fun x hx => ?_
        have := avg_error (a := a) hf hh x
        rwa [(bin_eq_iff hh).mpr hx] at this
    _ = _ := by rw [setIntegral_const_cell hh]; ring

/-- The best fixed grid has risk at most of order $n^{-2/3}$. -/
theorem bestRisk_upper (hf : Density f f') {𝒢 : Set (ℝ × ℝ)}
    (h𝒢 : 𝒢 ∈ ({freeGrids, fixedGrids} : Set (Set (ℝ × ℝ)))) (hn : 0 < n) :
    bestRisk 𝒢 f n ≤ ((∫ t, f' t ^ 2) + 1) * (n:ℝ) ^ (-(2/3) : ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh : (0:ℝ) < (n:ℝ) ^ (-(1/3) : ℝ) := by positivity
  refine (bestRisk_le f n (one_mem_grids h𝒢 hh)).trans ((risk_le hf hh hn).trans ?_)
  have h1 := bias_le hf hh 0
  have h2 : ((n:ℝ) ^ (-(1/3) : ℝ)) ^ 2 = (n:ℝ) ^ (-(2/3) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have h3 : 1 / (n * (n:ℝ) ^ (-(1/3) : ℝ)) = (n:ℝ) ^ (-(2/3) : ℝ) := by
    rw [one_div, ← Real.rpow_one_add' hn'.le (by norm_num), ← Real.rpow_neg hn'.le]; norm_num
  rw [h2] at h1
  simp only [h3]
  linarith

end OracleCount.RegularSecond
