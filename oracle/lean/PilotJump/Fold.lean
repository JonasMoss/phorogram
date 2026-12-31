import PilotCv.Kernel

/-! # Reflection at 0 and 1

`fold` is the reflection of the line onto [0,1]. The smoothed function at x is the mean of
u(fold(x - bZ)) with a standard normal Z (`ref_smooth`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.PilotJump
open KernelSlope

variable {b x y z M : ℝ} {u : ℝ → ℝ}

/-- The distance from y to the nearest even integer. -/
def fold (y : ℝ) : ℝ := |y - 2 * round (y/2)|

theorem fold_le (y : ℝ) (m : ℤ) : fold y ≤ |y - 2*m| := by
  have h := round_le (y/2) m
  have e (k : ℤ) : |y - 2*k| = 2 * |y/2 - k| := by
    rw [show y - 2*k = 2*(y/2 - k) by ring, abs_mul, abs_two]
  rw [fold, e, e]; linarith

theorem fold_mem (y : ℝ) : fold y ∈ Icc (0:ℝ) 1 := by
  refine ⟨abs_nonneg _, ?_⟩
  have h := abs_sub_round (y/2)
  rw [fold, show y - 2*round (y/2) = 2*(y/2 - round (y/2)) by ring, abs_mul, abs_two]; linarith

theorem fold_eq (m : ℤ) (h : |y - 2*m| ≤ 1) : fold y = |y - 2*m| := by
  refine le_antisymm (fold_le y m) ?_
  by_cases hk : round (y/2) = m
  · rw [fold, hk]
  · have h1 : (1:ℝ) ≤ |((round (y/2) - m : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hk)
    have h2 : 2 * |((round (y/2) - m : ℤ) : ℝ)| ≤ |y - 2*m| + fold y := by
      rw [fold, ← abs_two, ← abs_mul]
      refine le_trans (le_of_eq ?_) (abs_sub _ _)
      push_cast; congr 1; ring
    linarith

theorem fold_id (h : x ∈ Icc (0:ℝ) 1) : fold x = x := by
  have h1 : |x - 2*(0:ℤ)| = x := by simp [abs_of_nonneg h.1]
  rw [fold_eq 0 (by rw [h1]; exact h.2), h1]

theorem fold_lip (x y : ℝ) : |fold x - fold y| ≤ |x - y| := by
  have key (x y : ℝ) : fold x - fold y ≤ |x - y| := by
    have h1 := fold_le x (round (y/2))
    have h2 := abs_add_le (x - y) (y - 2*round (y/2))
    rw [sub_add_sub_cancel] at h2
    have : fold y = |y - 2*round (y/2)| := rfl
    linarith
  rw [abs_le]
  have h1 := key x y
  have h2 := key y x
  rw [abs_sub_comm] at h2
  constructor <;> linarith

@[fun_prop]
theorem fold_meas : Measurable fold := by
  have : LipschitzWith 1 fold := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [Real.dist_eq] using fold_lip x y
  exact this.continuous.measurable

theorem gauss_int (hb : 0 < b) : Integrable (gaussKernel b) := by
  have := (integrable_exp_neg_mul_sq (b := 1/(2*b^2)) (by positivity)).const_mul (1/(b*√(2*Real.pi)))
  refine this.congr (ae_of_all _ fun v => ?_)
  have e : -(v/b)^2/2 = -(1/(2*b^2))*v^2 := by field_simp
  simp only [gaussKernel]
  rw [e]; ring

/-- The two images of t in the period m. -/
def pairK (b x : ℝ) (m : ℤ) (t : ℝ) : ℝ := gaussKernel b (x - (t+2*m)) + gaussKernel b (x - (-t+2*m))

theorem pairK_nonneg (hb : 0 < b) (x : ℝ) (m : ℤ) (t : ℝ) : 0 ≤ pairK b x m t :=
  add_nonneg (gaussKernel_nonneg hb.le _) (gaussKernel_nonneg hb.le _)

theorem pairK_cont (b x : ℝ) (m : ℤ) : Continuous (pairK b x m) := by
  have := gaussKernel_continuous b
  unfold pairK; fun_prop

theorem pairK_sum (hb : 0 < b) (x t : ℝ) : HasSum (fun m => pairK b x m t) (refKernel b x t) := by
  refine Summable.hasSum ?_
  have e1 (m : ℤ) : x - (t + 2*m) = (x - t) - 2*m := by ring
  have e2 (m : ℤ) : x - (-t + 2*m) = (x + t) - 2*m := by ring
  simp only [pairK, e1, e2]
  exact (images_summable hb _).add (images_summable hb _)

theorem ref_cont (hb : 0 < b) (x : ℝ) : Continuous fun t => refKernel b x t :=
  (PilotCv.refKernel_cont hb).uncurry_left x

theorem ref_sum (hb : 0 < b) (hu : Measurable u) (hM : ∀ x, |u x| ≤ M) (x : ℝ) :
    HasSum (fun m : ℤ => ∫ t in (0:ℝ)..1, pairK b x m t * u t) (∫ t in (0:ℝ)..1, refKernel b x t * u t) := by
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun m t => pairK b x m t * M)
    (fun m => ((pairK_cont b x m).measurable.mul hu).aestronglyMeasurable) (fun m => ae_of_all _ fun t _ => ?_)
    (ae_of_all _ fun t _ => (pairK_sum hb x t).summable.mul_right M) ?_ (ae_of_all _ fun t _ => ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pairK_nonneg hb x m t)]
    exact mul_le_mul_of_nonneg_left (hM t) (pairK_nonneg hb x m t)
  · simp only [tsum_mul_right, (pairK_sum hb x _).tsum_eq]
    exact ((ref_cont hb x).mul continuous_const).intervalIntegrable _ _
  · exact (pairK_sum hb x t).mul_right (u t)

/-- **Smoothing with the reflected kernel.** -/
theorem ref_smooth (hb : 0 < b) (hu : Measurable u) (hM : ∀ x, |u x| ≤ M) (x : ℝ) :
    ∫ t in (0:ℝ)..1, refKernel b x t * u t = ∫ z, u (fold (x - b*z)) ∂stdNormal := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hγ : Integrable fun y => gaussKernel b (x - y) := (gauss_int hb).comp_sub_left x
  set h : ℝ → ℝ := fun y => gaussKernel b (x - y) * u (fold y) with hh
  have hhi : Integrable h := hγ.mul_bdd (c := M) (hu.comp fold_meas).aestronglyMeasurable (ae_of_all _ fun y => hM _)
  rw [← smooth_eq hb (fun y => u (fold y)) x]
  -- the line as a union of intervals of length two
  have hun : (⋃ m : ℤ, Ioc (-1 + m • (2:ℝ)) (-1 + (m+1) • (2:ℝ))) = univ := iUnion_Ioc_add_zsmul two_pos _
  have hs := hasSum_integral_iUnion (μ := volume) (f := h) (fun m : ℤ => measurableSet_Ioc)
    (pairwise_disjoint_Ioc_add_zsmul (-1:ℝ) 2) (by rw [hun]; exact hhi.integrableOn)
  rw [hun, setIntegral_univ] at hs
  have hint (c d : ℝ) : IntervalIntegrable h volume c d := hhi.intervalIntegrable
  -- each piece folds onto [0,1]
  have hp (m : ℤ) : ∫ y in Ioc (-1 + m • (2:ℝ)) (-1 + (m+1) • (2:ℝ)), h y =
      ∫ t in (0:ℝ)..1, pairK b x m t * u t := by
    have e1 : -1 + m • (2:ℝ) = -1 + 2*m := by rw [zsmul_eq_mul]; ring
    have e2 : -1 + (m+1) • (2:ℝ) = 1 + 2*m := by rw [zsmul_eq_mul]; push_cast; ring
    rw [e1, e2, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals (hint _ (0+2*m)) (hint _ _)]
    have h1 : ∫ y in (0+2*m:ℝ)..(1+2*m), h y = ∫ t in (0:ℝ)..1, h (t+2*m) :=
      (intervalIntegral.integral_comp_add_right h (2*m:ℝ)).symm
    have h2 : ∫ y in (-1+2*m:ℝ)..(0+2*m), h y = ∫ t in (0:ℝ)..1, h (2*m-t) := by
      rw [intervalIntegral.integral_comp_sub_left h (2*m:ℝ)]
      congr 1 <;> ring
    rw [h1, h2, ← intervalIntegral.integral_add
      ((hhi.comp_sub_left (2*m:ℝ)).intervalIntegrable) ((hhi.comp_add_right (2*m:ℝ)).intervalIntegrable)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have f1 : fold (t+2*m) = t := by
      rw [fold_eq m] <;> simp [abs_of_nonneg ht.1, ht.2]
    have f2 : fold (2*m-t) = t := by
      rw [fold_eq m] <;> simp [abs_of_nonneg ht.1, ht.2]
    simp only [hh, f1, f2, pairK]
    rw [show x - (2*m-t) = x - (-t+2*m) by ring]; ring
  simp only [hp] at hs
  rw [← hs.tsum_eq]
  exact (ref_sum hb hu hM x).tsum_eq.symm

end OracleCount.PilotJump
