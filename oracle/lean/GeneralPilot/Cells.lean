module

public import GeneralPilot.Basic
public import Count.Jump

/-! # Cell calculus for linear splines

On the cell [i/J,(i+1)/J] a spline is affine, so integrals over [0,1] are finite sums.
Results: the L² norm controls the slopes (`sum_slope_sq_le`) and the values
(`hatSum_eval_sq_le`), and the derivative is a step function a.e. (`hatSum_deriv_ae`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot
variable {J : ℕ} {c : ℕ → ℝ} {F : ℝ → ℝ}

/-! ### The cells -/

theorem cell_le (J i : ℕ) : (i:ℝ) / J ≤ ((i:ℝ) + 1) / J := by gcongr; linarith

theorem cell_mem {i : ℕ} (hJ : 0 < J) {x : ℝ} :
    x ∈ Icc ((i:ℝ) / J) (((i:ℝ) + 1) / J) ↔ (i:ℝ) ≤ J * x ∧ J * x ≤ (i:ℝ) + 1 := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  rw [mem_Icc, div_le_iff₀ hJ', le_div_iff₀ hJ', mul_comm x]

theorem cell_subset {i : ℕ} (hi : i < J) :
    Icc ((i:ℝ) / J) (((i:ℝ) + 1) / J) ⊆ Icc (0:ℝ) 1 := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  refine Icc_subset_Icc (by positivity) ((div_le_one hJ').mpr ?_)
  exact_mod_cast hi

/-- An integrable function on [0,1] is integrable on each cell. -/
theorem cell_integrable (hF : IntervalIntegrable F volume 0 1) {i : ℕ} (hi : i < J) :
    IntervalIntegrable F volume ((i:ℝ) / J) (((i:ℝ) + 1) / J) := by
  refine hF.mono_set ?_
  rw [uIcc_of_le (cell_le J i), uIcc_of_le zero_le_one]
  exact cell_subset hi

/-- Integrals over [0,1] split over the cells. -/
theorem sum_cells (hJ : 0 < J) (hF : IntervalIntegrable F volume 0 1) :
    ∑ i ∈ Finset.range J, ∫ x in ((i:ℝ) / J)..(((i:ℝ) + 1) / J), F x =
      ∫ x in (0:ℝ)..1, F x := by
  have hJ' : (J:ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  have h := intervalIntegral.sum_integral_adjacent_intervals (f := F) (μ := volume)
    (a := fun i : ℕ => (i:ℝ) / J) (n := J) fun k hk => by
      simpa only [Nat.cast_add, Nat.cast_one] using cell_integrable hF hk
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, div_self hJ'] using h

/-- Cellwise bounds add up. -/
theorem sum_cells_le (hJ : 0 < J) (hF : IntervalIntegrable F volume 0 1) {a : ℕ → ℝ}
    (h : ∀ i < J, a i ≤ ∫ x in ((i:ℝ) / J)..(((i:ℝ) + 1) / J), F x) :
    ∑ i ∈ Finset.range J, a i ≤ ∫ x in (0:ℝ)..1, F x := by
  rw [← sum_cells hJ hF]
  exact Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi)

/-- A nonnegative function has a smaller integral on a cell than on [0,1]. -/
theorem cell_le_integral (hJ : 0 < J) (hF : IntervalIntegrable F volume 0 1)
    (h0 : ∀ x, 0 ≤ F x) {i : ℕ} (hi : i < J) :
    ∫ x in ((i:ℝ) / J)..(((i:ℝ) + 1) / J), F x ≤ ∫ x in (0:ℝ)..1, F x := by
  rw [← sum_cells hJ hF]
  exact Finset.single_le_sum (f := fun i : ℕ => ∫ x in ((i:ℝ) / J)..(((i:ℝ) + 1) / J), F x)
    (fun k _ => intervalIntegral.integral_nonneg_of_forall (cell_le J k) h0)
    (Finset.mem_range.mpr hi)

/-- Every point of [0,1] lies in the closed cell of its tag. -/
theorem meshTag_mem (hJ : 0 < J) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    meshTag J x < J ∧ (meshTag J x : ℝ) ≤ J * x ∧ J * x ≤ (meshTag J x : ℝ) + 1 := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  rcases hx.1.eq_or_lt with rfl | h0
  · simp [meshTag, hJ]
  · obtain ⟨h1, h2, h3⟩ := meshTag_spec hJ ⟨h0, hx.2⟩
    exact ⟨h1, (cell_mem hJ).mp ⟨h2.le, h3⟩⟩

/-! ### Squares on a cell -/

theorem hatSum_sq_cell {i : ℕ} (hi : i < J) (c : ℕ → ℝ) :
    ∫ x in ((i:ℝ) / J)..(((i:ℝ) + 1) / J), hatSum J c x ^ 2 =
      (c i ^ 2 + c i * (c (i+1) - c i) + (c (i+1) - c i) ^ 2 / 3) / J := by
  have hJ : 0 < J := (Nat.zero_le i).trans_lt hi
  have hJ' : (J:ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  set p := c i
  set s := c (i+1) - c i
  have hd (x : ℝ) : HasDerivAt
      (fun x : ℝ => (p ^ 2 * (J * x - i) + p * s * (J * x - i) ^ 2
        + s ^ 2 / 3 * (J * x - i) ^ 3) / J) ((p + s * (J * x - i)) ^ 2) x := by
    have h1 : HasDerivAt (fun x : ℝ => (J:ℝ) * x - i) J x := by
      simpa using ((hasDerivAt_id x).const_mul (J:ℝ)).sub_const (i:ℝ)
    refine ((((h1.const_mul (p ^ 2)).add ((h1.pow 2).const_mul (p * s))).add
      ((h1.pow 3).const_mul (s ^ 2 / 3))).div_const (J:ℝ)).congr_deriv ?_
    field_simp
    push_cast
    ring
  have e : ∫ x in ((i:ℝ) / J)..(((i:ℝ) + 1) / J), hatSum J c x ^ 2 =
      ∫ x in ((i:ℝ) / J)..(((i:ℝ) + 1) / J), (p + s * (J * x - i)) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (cell_le J i)] at hx
    obtain ⟨h1, h2⟩ := (cell_mem hJ).mp hx
    simp only [hatSum_cell hi c h1 h2, p, s]
  rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  field_simp
  ring

theorem hatSum_sq_integrable (J : ℕ) (c : ℕ → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun x => hatSum J c x ^ 2) volume a b :=
  ((hatSum_cont J c).pow 2).intervalIntegrable a b

/-- **Slope energy.** The L² norm of a spline controls the sum of its squared slopes. -/
theorem sum_slope_sq_le (hJ : 0 < J) (c : ℕ → ℝ) :
    ∑ i ∈ Finset.range J, ((J:ℝ) * (c (i+1) - c i)) ^ 2 ≤
      12 * (J:ℝ) ^ 3 * ∫ x in (0:ℝ)..1, hatSum J c x ^ 2 := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  rw [← sum_cells hJ (hatSum_sq_integrable J c 0 1), Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [hatSum_sq_cell (Finset.mem_range.mp hi)]
  have : 12 * (J:ℝ) ^ 3 * ((c i ^ 2 + c i * (c (i+1) - c i) + (c (i+1) - c i) ^ 2 / 3) / J) =
      (J * (c (i+1) - c i)) ^ 2 + 12 * J ^ 2 * (c i + (c (i+1) - c i) / 2) ^ 2 := by
    field_simp
    ring
  rw [this]
  exact le_add_of_nonneg_right (by positivity)

/-- **Point evaluation.** The L² norm of a spline controls its values. -/
theorem hatSum_eval_sq_le (hJ : 0 < J) (c : ℕ → ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    hatSum J c x ^ 2 ≤ 4 * J * ∫ t in (0:ℝ)..1, hatSum J c t ^ 2 := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  obtain ⟨hi, h1, h2⟩ := meshTag_mem hJ hx
  set i := meshTag J x
  have h3 := cell_le_integral hJ (hatSum_sq_integrable J c 0 1) (fun _ => sq_nonneg _) hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by positivity))
  rw [hatSum_sq_cell hi, hatSum_cell hi c h1 h2]
  set p := c i
  set s := c (i+1) - c i
  set t := (J:ℝ) * x - i
  have ht0 : 0 ≤ t := by simp only [t]; linarith
  have ht1 : 0 ≤ 1 - t := by simp only [t]; linarith
  have e : 4 * (J:ℝ) * ((p ^ 2 + p * s + s ^ 2 / 3) / J) = 4 * (p ^ 2 + p * s + s ^ 2 / 3) := by
    field_simp
  rw [e]
  have hc : (p + s * t) ^ 2 = (1 - t) * p ^ 2 + t * (p + s) ^ 2 - t * (1 - t) * s ^ 2 := by ring
  have a1 : p ^ 2 ≤ 4 * (p ^ 2 + p * s + s ^ 2 / 3) := by nlinarith [sq_nonneg (3 * p + 2 * s)]
  have a2 : (p + s) ^ 2 ≤ 4 * (p ^ 2 + p * s + s ^ 2 / 3) := by
    nlinarith [sq_nonneg (3 * p + s)]
  have a3 : 0 ≤ t * (1 - t) * s ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left a1 ht1, mul_le_mul_of_nonneg_left a2 ht0]

theorem hatSum_eval_sq : ∃ C : ℝ, ∀ J : ℕ, 0 < J → ∀ c : ℕ → ℝ, ∀ x ∈ Icc (0:ℝ) 1,
    hatSum J c x ^ 2 ≤ C * J * ∫ t in (0:ℝ)..1, hatSum J c t ^ 2 :=
  ⟨4, fun _ hJ c _ hx => hatSum_eval_sq_le hJ c hx⟩

/-! ### Regularity and the derivative -/

theorem hatSum_lipschitz (J : ℕ) (c : ℕ → ℝ) : ∃ K, LipschitzWith K (hatSum J c) := by
  have hh (i : ℕ) : LipschitzWith J (hat J i) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, hat, hat]
    have h1 := abs_max_sub_max_le_abs (1 - |(J:ℝ) * x - i|) (1 - |(J:ℝ) * y - i|) 0
    rw [max_comm _ (0:ℝ), max_comm _ (0:ℝ)] at h1
    refine h1.trans ?_
    have h2 := abs_abs_sub_abs_le_abs_sub ((J:ℝ) * y - i) ((J:ℝ) * x - i)
    have e1 : 1 - |(J:ℝ) * x - i| - (1 - |(J:ℝ) * y - i|) =
      |(J:ℝ) * y - i| - |(J:ℝ) * x - i| := by ring
    have e2 : (J:ℝ) * y - i - (J * x - i) = J * (y - x) := by ring
    rw [e1]
    rw [e2, abs_mul, Nat.abs_cast, abs_sub_comm y x] at h2
    simpa using h2
  refine ⟨∑ i ∈ Finset.range (J+1), Real.nnabs (c i) * J, LipschitzWith.of_dist_le_mul
    fun x y => ?_⟩
  rw [Real.dist_eq, hatSum, hatSum, ← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h := (hh i).dist_le_mul x y
  rw [Real.dist_eq] at h
  rw [← mul_sub, abs_mul, NNReal.coe_mul, Real.coe_nnabs, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem hatSum_ac (J : ℕ) (c : ℕ → ℝ) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (hatSum J c) a b :=
  (hatSum_lipschitz J c).choose_spec.lipschitzOnWith.absolutelyContinuousOnInterval

/-- Inside a cell the derivative is the slope. -/
theorem hatSum_hasDerivAt {i : ℕ} (hi : i < J) (c : ℕ → ℝ) {x : ℝ}
    (hx : x ∈ Ioo ((i:ℝ) / J) (((i:ℝ) + 1) / J)) :
    HasDerivAt (hatSum J c) (J * (c (i+1) - c i)) x := by
  have hJ : 0 < J := (Nat.zero_le i).trans_lt hi
  have h1 : HasDerivAt (fun x : ℝ => c i + (c (i+1) - c i) * (J * x - i))
      (J * (c (i+1) - c i)) x := by
    refine ((((hasDerivAt_id x).const_mul (J:ℝ)).sub_const (i:ℝ)).const_mul
      (c (i+1) - c i) |>.const_add (c i)).congr_deriv ?_
    ring
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  obtain ⟨h1, h2⟩ := (cell_mem hJ).mp (Ioo_subset_Icc_self hy)
  exact hatSum_cell hi c h1 h2

/-- The spline is differentiable off the knots, and its slope is the one of the tagged cell. -/
theorem hatSum_deriv_ae (hJ : 0 < J) :
    ∀ᵐ x ∂unitVol, ∀ c : ℕ → ℝ, HasDerivAt (hatSum J c)
      (J * (c (meshTag J x + 1) - c (meshTag J x))) x := by
  have hn : (range fun i : ℕ => ((i:ℝ) + 1) / J).Countable := countable_range _
  have h1 : ∀ᵐ x ∂unitVol, x ∉ range fun i : ℕ => ((i:ℝ) + 1) / J :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (hn.measure_zero volume))
  filter_upwards [h1, ae_restrict_mem measurableSet_Ioc] with x hx hx1 c
  obtain ⟨hi, h2, h3⟩ := meshTag_spec hJ hx1
  exact hatSum_hasDerivAt hi c ⟨h2, h3.lt_of_ne fun h => hx ⟨_, h.symm⟩⟩

/-- Integrals over a cell only see its interior. -/
theorem cell_congr {i : ℕ} {G : ℝ → ℝ}
    (h : ∀ x ∈ Ioo ((i:ℝ) / J) (((i:ℝ) + 1) / J), F x = G x) :
    ∫ x in ((i:ℝ) / J)..(((i:ℝ) + 1) / J), F x =
      ∫ x in ((i:ℝ) / J)..(((i:ℝ) + 1) / J), G x := by
  refine intervalIntegral.integral_congr_ae ?_
  have h2 : ∀ᵐ x : ℝ, x ≠ ((i:ℝ) + 1) / J := by simp [ae_iff, measure_singleton]
  filter_upwards [h2] with x hx hx'
  rw [uIoc_of_le (cell_le J i)] at hx'
  exact h x ⟨hx'.1, hx'.2.lt_of_ne hx⟩

end OracleCount.GeneralPilot
