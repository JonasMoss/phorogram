module

public import RegularSecond.Upper.Pieces

/-! # One piece: peak, mass and energy

φ³ ≤ 8Pe for the peak φ, the mass P and the energy e of a piece. With L = log(|i|+2) and
z = L^{1/4}P + e this gives all bounds for x = √(φP) that are needed, split by the size of xL. The
sum of z is finite exactly because of the log-moment of order 1/4. -/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Upper

variable {f f' g : ℝ → ℝ} {i : ℤ}

/-- The energy near a piece. -/
def energy (f f' : ℝ → ℝ) (i : ℤ) : ℝ := ∫ x in wide i, (f x ^ 2 + f' x ^ 2)

theorem energy_integrable (hf : Density f f') : Integrable fun x => f x ^ 2 + f' x ^ 2 :=
  hf.sq.integrable_sq.add hf.slope.integrable_sq

theorem energy_nonneg (f f' : ℝ → ℝ) (i : ℤ) : 0 ≤ energy f f' i :=
  integral_nonneg fun _ => by positivity

theorem peak_cube (hf : Density f f') (i : ℤ) : peak f i ^ 3 ≤ 8 * pm f i * energy f f' i := by
  have hP := pm_nonneg hf i
  have he := energy_nonneg f f' i
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (i:ℝ) - 1 ≤ i + 2 by linarith)) hf.continuous.continuousOn
  have hφ : peak f i = f x := le_antisymm
    (csSup_le ⟨_, mem_image_of_mem f hx⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy)) (le_peak hf hx)
  rw [hφ]
  rcases (hf.nonneg x).eq_or_lt with h0 | h0
  · have : 0 ≤ 8 * pm f i * energy f f' i := by positivity
    rw [← h0]; simpa using this
  set e := energy f f' i
  obtain ⟨t, ht0, ht1, ht2, ht3⟩ : ∃ t, 0 < t ∧ t ≤ 1 ∧ 4 * t * e ≤ f x ^ 2 ∧
      (t = 1 ∨ 4 * t * e = f x ^ 2) := by
    rcases le_or_gt (4 * e) (f x ^ 2) with h | h
    · exact ⟨1, one_pos, le_rfl, by linarith, .inl rfl⟩
    · have he0 : 0 < e := by nlinarith [sq_nonneg (f x)]
      refine ⟨f x ^ 2 / (4 * e), by positivity, (div_le_one (by positivity)).mpr h.le, ?_, .inr ?_⟩
      · exact le_of_eq (by field_simp)
      · field_simp
  obtain ⟨l, hl, hl'⟩ : ∃ l, Ioc l (l + t) ⊆ wide i ∧ ∀ y ∈ Ioc l (l + t), |y - x| ≤ t := by
    rcases le_or_gt (x + t) (i + 2) with h | h
    · exact ⟨x, Ioc_subset_Ioc hx.1 h, fun y hy =>
        abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    · exact ⟨x - t, Ioc_subset_Ioc (by linarith) (by linarith [hx.2]), fun y hy =>
        abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hs : ∫ u in wide i, f' u ^ 2 ≤ e :=
    setIntegral_mono hf.slope.integrable_sq.integrableOn (energy_integrable hf).integrableOn
      fun u => by simpa using sq_nonneg (f u)
  have low (y : ℝ) (hy : y ∈ Ioc l (l + t)) : f x / 2 ≤ f y := by
    have h1 := slope_sq_le hf hx (Ioc_subset_Icc_self (hl hy))
    have h2 : (f y - f x) ^ 2 ≤ t * e :=
      h1.trans (mul_le_mul (hl' y hy) hs (integral_nonneg fun _ => sq_nonneg _) ht0.le)
    have h3 : |f y - f x| ≤ f x / 2 := abs_le_of_sq_le_sq (by nlinarith) (by linarith)
    linarith [(abs_le.mp h3).1]
  have hv (c : ℝ) : ∫ _ in Ioc l (l + t), c = t * c := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]; ring
  have b1 : t * (f x / 2) ≤ pm f i := by
    rw [← hv]
    exact (setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
      hf.integrable.integrableOn measurableSet_Ioc low).trans
      (setIntegral_mono_set hf.integrable.integrableOn (.of_forall hf.nonneg) hl.eventuallySubset)
  have b2 : t * (f x / 2) ^ 2 ≤ e := by
    rw [← hv]
    refine (setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
      (energy_integrable hf).integrableOn measurableSet_Ioc fun y hy => ?_).trans
      (setIntegral_mono_set (energy_integrable hf).integrableOn
        (.of_forall fun _ => by positivity) hl.eventuallySubset)
    have := low y hy
    have : (f x / 2) ^ 2 ≤ f y ^ 2 := by gcongr
    linarith [sq_nonneg (f' y)]
  rcases ht3 with rfl | h
  · have h1 : f x ≤ 2 * pm f i := by linarith
    have h2 : f x ^ 2 ≤ 4 * e := by linarith
    calc f x ^ 3 = f x * f x ^ 2 := by ring
      _ ≤ 2 * pm f i * (4 * e) := by gcongr
      _ = _ := by ring
  · calc f x ^ 3 = f x * (4 * t * e) := by rw [h]; ring
      _ = 8 * (t * (f x / 2)) * e := by ring
      _ ≤ _ := by gcongr

/-- The logarithmic distance of a piece. -/
def lg (i : ℤ) : ℝ := log (|(i:ℝ)| + 2)

theorem lg_pos (i : ℤ) : 0 < lg i := log_pos (by linarith [abs_nonneg (i:ℝ)])

def root (i : ℤ) : ℝ := lg i ^ (1/4 : ℝ)

theorem root_nonneg (i : ℤ) : 0 ≤ root i := rpow_nonneg (lg_pos i).le _

theorem root_pow (i : ℤ) : root i ^ 4 = lg i := by
  rw [root, ← rpow_natCast, ← rpow_mul (lg_pos i).le]; norm_num

/-- What a piece costs. -/
def cost (f f' : ℝ → ℝ) (i : ℤ) : ℝ := root i * pm f i + energy f f' i

theorem cost_nonneg (hf : Density f f') (i : ℤ) : 0 ≤ cost f f' i :=
  add_nonneg (mul_nonneg (root_nonneg i) (pm_nonneg hf i)) (energy_nonneg f f' i)

/-- The size of a piece. -/
def size (f : ℝ → ℝ) (i : ℤ) : ℝ := √(peak f i * pm f i)

theorem size_nonneg (f : ℝ → ℝ) (i : ℤ) : 0 ≤ size f i := sqrt_nonneg _

theorem size_sq (hf : Density f f') (i : ℤ) : size f i ^ 2 = peak f i * pm f i :=
  sq_sqrt (mul_nonneg (peak_nonneg hf i) (pm_nonneg hf i))

theorem size_six (hf : Density f f') (i : ℤ) : lg i * size f i ^ 6 ≤ 8 * cost f f' i ^ 5 := by
  have hP := pm_nonneg hf i
  have he := energy_nonneg f f' i
  have hr := root_nonneg i
  have h1 : root i * pm f i ≤ cost f f' i := le_add_of_nonneg_right he
  have h2 : energy f f' i ≤ cost f f' i := le_add_of_nonneg_left (by positivity)
  have h3 := peak_cube hf i
  calc lg i * size f i ^ 6 = lg i * pm f i ^ 3 * peak f i ^ 3 := by
        rw [show size f i ^ 6 = (size f i ^ 2) ^ 3 by ring, size_sq hf]; ring
    _ ≤ lg i * pm f i ^ 3 * (8 * pm f i * energy f f' i) := by
        have := (lg_pos i).le
        gcongr
    _ = 8 * ((root i * pm f i) ^ 4 * energy f f' i) := by rw [mul_pow, root_pow]; ring
    _ ≤ 8 * (cost f f' i ^ 4 * cost f f' i) := by gcongr
    _ = _ := by ring

theorem size_large (hf : Density f f') (h : 1 ≤ size f i * lg i) :
    size f i ≤ 2 * cost f f' i := by
  have h1 := size_six hf i
  have h2 := size_nonneg f i
  refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num)
    (by have := cost_nonneg hf i; positivity) ?_
  calc size f i ^ 5 ≤ size f i ^ 5 * (size f i * lg i) := le_mul_of_one_le_right (by positivity) h
    _ = lg i * size f i ^ 6 := by ring
    _ ≤ (2 * cost f f' i) ^ 5 := by
        have := pow_nonneg (cost_nonneg hf i) 5
        rw [mul_pow]; linarith

theorem one_le_large (hf : Density f f') (h : 1 ≤ size f i * lg i) :
    1 ≤ 2 * lg i * cost f f' i := by
  have := mul_le_mul_of_nonneg_right (size_large hf h) (lg_pos i).le
  linarith

theorem size_small (hf : Density f f') (h : size f i * lg i ≤ 1) :
    lg i * (peak f i * pm f i) ≤ 2 * cost f f' i := by
  have h1 := size_six hf i
  have h2 := size_nonneg f i
  have h3 := (lg_pos i).le
  rw [← size_sq hf]
  refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num)
    (by have := cost_nonneg hf i; positivity) ?_
  calc (lg i * size f i ^ 2) ^ 5 = lg i * size f i ^ 6 * (size f i * lg i) ^ 4 := by ring
    _ ≤ lg i * size f i ^ 6 * 1 := by gcongr; exact pow_le_one₀ (by positivity) h
    _ ≤ (2 * cost f f' i) ^ 5 := by
        have := pow_nonneg (cost_nonneg hf i) 5
        rw [mul_pow]; linarith

theorem peak_large (hf : Density f f') (h : 1 ≤ size f i * lg i) :
    peak f i ≤ 3 * root i * cost f f' i := by
  have hP := pm_nonneg hf i
  have he := energy_nonneg f f' i
  have hc := cost_nonneg hf i
  have hr : 0 < root i := rpow_pos_of_pos (lg_pos i) _
  have h1 : root i * pm f i ≤ cost f f' i := le_add_of_nonneg_right he
  have h2 : energy f f' i ≤ cost f f' i := le_add_of_nonneg_left (by positivity)
  have h3 := peak_cube hf i
  have h4 := one_le_large hf h
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  refine le_of_mul_le_mul_left ?_ hr
  calc root i * peak f i ^ 3 ≤ root i * (8 * pm f i * energy f f' i) := by gcongr
    _ = 8 * ((root i * pm f i) * energy f f' i) := by ring
    _ ≤ 8 * (cost f f' i * cost f f' i) := by gcongr
    _ ≤ 8 * (cost f f' i * cost f f' i) * (2 * lg i * cost f f' i) :=
        le_mul_of_one_le_right (by positivity) h4
    _ ≤ root i * (3 * root i * cost f f' i) ^ 3 := by
        rw [← root_pow]
        have : 0 ≤ root i ^ 4 * cost f f' i ^ 3 := by positivity
        nlinarith

theorem summable_wide (hg : Integrable g) : Summable fun i : ℤ => ∫ x in wide i, g x := by
  have h0 := (hasSum_cells (h := 1) (a := 0) one_pos hg).summable
  have e : (fun i : ℤ => ∫ x in wide i, g x) = fun i => (∫ x in cell 1 0 (i - 1), g x) +
      (∫ x in cell 1 0 i, g x) + ∫ x in cell 1 0 (i + 1), g x := by
    ext i
    have h1 (a b : ℝ) : IntervalIntegrable g volume a b := hg.intervalIntegrable
    simp only [cell, wide]
    rw [← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_of_le (by push_cast; linarith),
      ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_of_le (by push_cast; linarith)]
    push_cast
    rw [show (0:ℝ) + (i - 1) * 1 = i - 1 by ring, show (0:ℝ) + (i - 1 + 1) * 1 = i by ring,
      show (0:ℝ) + i * 1 = i by ring, show (0:ℝ) + (i + 1) * 1 = i + 1 by ring,
      show (0:ℝ) + (i + 1 + 1) * 1 = i + 2 by ring,
      intervalIntegral.integral_add_adjacent_intervals (h1 _ _) (h1 _ _),
      intervalIntegral.integral_add_adjacent_intervals (h1 _ _) (h1 _ _)]
  rw [e]
  exact ((h0.comp_injective (sub_left_injective (b := (1:ℤ)))).add h0).add
    (h0.comp_injective (add_left_injective (1:ℤ)))

theorem root_le {x : ℝ} (hx : x ∈ wide i) : root i ≤ 2 + posLog |x| ^ (1/4 : ℝ) := by
  have h1 : |(i:ℝ)| ≤ |x| + 2 := by
    have h2 : |(i:ℝ) - x| ≤ 2 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    linarith [abs_sub_abs_le_abs_sub (i:ℝ) x]
  have h2 : lg i ≤ 2 + posLog |x| := by
    have h3 : |(i:ℝ)| + 2 ≤ 5 * max 1 |x| := by
      have := le_max_left 1 |x|; have := le_max_right 1 |x|; linarith
    have h4 : log 5 ≤ 2 := by
      rw [log_le_iff_le_exp (by norm_num)]
      have := exp_one_gt_d9
      rw [show (2:ℝ) = 1 + 1 by norm_num, exp_add]
      nlinarith
    calc lg i ≤ log (5 * max 1 |x|) := log_le_log (by positivity) h3
      _ = log 5 + posLog |x| := by
        rw [log_mul (by norm_num) (by positivity), posLog_eq_log_max_one (abs_nonneg x)]
      _ ≤ _ := by linarith
  have h3 : 0 ≤ posLog |x| := posLog_nonneg
  calc root i ≤ (2 + posLog |x|) ^ (1/4 : ℝ) := by unfold root; have := (lg_pos i).le; gcongr
    _ ≤ (2:ℝ) ^ (1/4 : ℝ) + posLog |x| ^ (1/4 : ℝ) :=
        rpow_add_le_add_rpow (by norm_num) h3 (by norm_num) (by norm_num)
    _ ≤ _ := by
        gcongr
        calc (2:ℝ) ^ (1/4 : ℝ) ≤ 2 ^ (1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := rpow_one 2

/-- **The log-moment makes the total cost finite.** -/
theorem summable_cost (hf : Density f f') (hm : LogMoment f (1/4)) : Summable (cost f f') := by
  refine .add ?_ (summable_wide (energy_integrable hf))
  have hi : Integrable fun x => 2 * f x + posLog |x| ^ (1/4 : ℝ) * f x :=
    (hf.integrable.const_mul 2).add hm
  refine .of_nonneg_of_le (fun i => mul_nonneg (root_nonneg i) (pm_nonneg hf i)) (fun i => ?_)
    (summable_wide hi)
  rw [pm, ← integral_const_mul]
  refine setIntegral_mono_on (hf.integrable.integrableOn.const_mul _) hi.integrableOn
    (measurableSet_wide i) fun x hx => ?_
  have := mul_le_mul_of_nonneg_right (root_le hx) (hf.nonneg x)
  linarith

end OracleCount.RegularSecond.Upper
