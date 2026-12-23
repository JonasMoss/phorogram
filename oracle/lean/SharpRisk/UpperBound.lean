module

public import SharpRisk.Constant
public import SharpRisk.Average
public import SharpRisk.Joining

/-! # The upper bound for the oracle risk

Mesh partitions with fixed T and k give a risk with an explicit limit. Letting both grow with one
number q gives the constant. The first part is shared with the lower bound. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot
variable {f g : ℝ → ℝ} {T k : ℕ}

/-- The number of blocks is about n^{1/3}/T. -/
theorem blocks_ratio (T : ℕ) :
    Tendsto (fun n : ℕ => (blocks T n : ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 (1/T)) := by
  have h := (tendsto_nat_ceil_mul_div_atTop (R := ℝ) (a := 1/T) (by positivity)).comp cbrt_tendsto
  refine h.congr fun n => ?_
  simp only [Function.comp, blocks]
  rw [one_div_mul_eq_div]

/-- The scaled sum of the block risks converges. -/
theorem blockSum_tendsto (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (∑ J ∈ Finset.range (blocks T n), ∫ X, blockOpt f X (blocks T n) (T*k) J
      ∂iidLaw (densLaw f) n) / (n:ℝ)^(1/3:ℝ)) atTop
        (𝓝 ((∫ x in (0:ℝ)..1, modelRisk |g x| (f x) (1/k) (T*k)) / T)) := by
  have h := (blocks_ratio T).mul (average_limit hD hT hk)
  rw [one_div_mul_eq_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (blocks T n : ℝ) ≠ 0 := by exact_mod_cast (blocks_pos hT hn).ne'
  field_simp

/-- The scaled risk in terms of n^{1/3}. -/
theorem scaled_eq {n : ℕ} (hn : 0 < n) (a : ℝ) :
    (n:ℝ)^(2/3:ℝ) * a = n * a / (n:ℝ)^(1/3:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [eq_div_iff (by positivity), mul_right_comm, ← Real.rpow_add hn']
  norm_num

/-- The scaled model risk is measurable along the density and its slope. -/
theorem aemeasurable_risk (hD : Dens f g) (δ : ℝ) (m : ℕ) :
    AEMeasurable (fun x => modelRisk |g x| (f x) δ m)
      (volume.restrict (uIoc (0:ℝ) 1)) := by
  have h1 : AEMeasurable g (volume.restrict (uIoc (0:ℝ) 1)) := by
    rw [uIoc_of_le zero_le_one]; exact (hD.int 0 1).1.aestronglyMeasurable.aemeasurable
  have h2 : AEMeasurable (fun x => (|g x|, f x)) (volume.restrict (uIoc (0:ℝ) 1)) :=
    (continuous_abs.measurable.comp_aemeasurable h1).prodMk hD.cont.measurable.aemeasurable
  exact (modelRisk_continuous δ m).measurable.comp_aemeasurable h2

/-- The limit of the mesh risks as T = k grows. -/
theorem mesh_limit (hD : Dens f g) :
    Tendsto (fun q : ℕ => (∫ x in (0:ℝ)..1, modelRisk |g x| (f x) (1/q) (q*q)) / q) atTop
      (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |g x|)^(2/3:ℝ))) := by
  simp_rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => g x ^ 2 / 12 + f x) (Eventually.of_forall fun q => ?_) ?_
    (((hD.sq 0 1).div_const _).add (hD.cont.intervalIntegrable _ _))
    (Eventually.of_forall fun x _ => ?_)
  · exact ((aemeasurable_risk hD _ _).div_const _).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with q hq
    refine Eventually.of_forall fun x _ => ?_
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    have h0 := modelRisk_nonneg |g x| (hD.nonneg x) (one_div_pos.mpr hq').le (q*q)
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hq']
    have h1 := modelRisk_le (a := |g x|) (hD.nonneg x) hq hq
    rw [sq_abs] at h1
    linarith
  · have h := modelRisk_tendsto (abs_nonneg (g x)) (hD.nonneg x)
    rwa [mul_comm |g x|] at h

/-- The upper bound for a density on the line. -/
theorem dens_upper (hD : Dens f g) (hi : ∀ n : ℕ, 1 ≤ n →
      Integrable (oracleLoss f) (iidLaw (densLaw f) n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n ≤
      sharpC * (∫ x in (0:ℝ)..1, (f x * |g x|)^(2/3:ℝ)) + ε := by
  obtain ⟨q, h1, hq⟩ := (((mesh_limit hD).eventually_lt_const
    (lt_add_of_pos_right _ hε)).and (eventually_gt_atTop 0)).exists
  filter_upwards [(blockSum_tendsto hD hq hq).eventually_lt_const h1,
    eventually_gt_atTop 0] with n h2 hn
  have hN := blocks_pos hq hn
  have hm : 0 < q*q := Nat.mul_pos hq hq
  rw [scaled_eq hn]
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) h2.le
  have hI : ∀ J ∈ Finset.range (blocks q n), Integrable (fun X => blockOpt f X (blocks q n) (q*q) J)
      (iidLaw (densLaw f) n) := fun J hJ =>
    integrable_blockOpt hD hn hm (Finset.mem_range.mp hJ)
  rw [← integral_const_mul, ← integral_finsetSum _ hI]
  exact integral_mono ((hi n hn).const_mul _) (integrable_finsetSum _ hI)
    fun X => oracle_le_blocks hD X hN hm

/-- The integral in the constant, in terms of the extended density. -/
theorem ext_integral (f : ℝ → ℝ) : (∫ x in (0:ℝ)..1, (ext f x *
      |(Ioc (0:ℝ) 1).indicator (deriv f) x|)^(2/3:ℝ)) =
    ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) := by
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
  rw [uIoc_of_le zero_le_one] at hx
  rw [ext_eq (Ioc_subset_Icc_self hx), indicator_of_mem hx]

theorem ext_risk {f : ℝ → ℝ} (h : H1Density f) (n : ℕ) :
    ∫ X, oracleLoss (ext f) X ∂iidLaw (densLaw (ext f)) n = ∫ X, oracleLoss f X ∂sampleLaw f n := by
  rw [h.law_ext]; simp_rw [oracleLoss_ext]

theorem ext_integrable {f : ℝ → ℝ} (h : H1Density f) (n : ℕ) (hn : 1 ≤ n) :
    Integrable (oracleLoss (ext f)) (iidLaw (densLaw (ext f)) n) := by
  obtain ⟨C, -, hC⟩ := oracle_risk h
  rw [h.law_ext, funext (oracleLoss_ext (n := n) f)]
  exact (hC n hn).1

/-- **Upper bound.** -/
theorem oracle_upper {f : ℝ → ℝ} (h : H1Density f) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂sampleLaw f n ≤
      sharpC * (∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) + ε := by
  have h1 := dens_upper h.dens (ext_integrable h) hε
  simpa only [ext_integral, ext_risk h] using h1

end OracleCount.SharpRisk
