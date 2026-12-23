module

public import GeneralPilot.Cells
public import Count.Energy
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Nodal interpolation in H¹[0,1]

The slopes of the interpolant are the cell means of f'. The mean is the best constant on a
cell, so a continuous approximation of f' gives convergence of the slopes in L²
(`slope_tendsto`). Integration from the left node of each cell gains the factor 1/J
(`nodal_error`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot
variable {J : ℕ} {f u : ℝ → ℝ}

theorem cell_width (J i : ℕ) : ((i:ℝ) + 1) / J - (i:ℝ) / J = 1 / J := by ring

/-- The cell mean is the best constant in L² on the cell. -/
theorem cell_mean_best {i : ℕ} (hi : i < J) (hu : IntervalIntegrable u volume 0 1)
    (hu2 : IntervalIntegrable (fun x => u x ^ 2) volume 0 1) (m : ℝ) :
    ∫ x in ((i:ℝ) / J)..(((i:ℝ) + 1) / J),
        (J * (∫ t in ((i:ℝ) / J)..(((i:ℝ) + 1) / J), u t) - u x) ^ 2 ≤
      ∫ x in ((i:ℝ) / J)..(((i:ℝ) + 1) / J), (m - u x) ^ 2 := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have h1 := cell_integrable hu hi
  have h2 := cell_integrable hu2 hi
  have key (m : ℝ) : ∫ x in ((i:ℝ) / J)..(((i:ℝ) + 1) / J), (m - u x) ^ 2 =
      m ^ 2 / J - 2 * m * (∫ x in ((i:ℝ) / J)..(((i:ℝ) + 1) / J), u x) +
        ∫ x in ((i:ℝ) / J)..(((i:ℝ) + 1) / J), u x ^ 2 := by
    have e (x : ℝ) : (m - u x) ^ 2 = m ^ 2 - 2 * m * u x + u x ^ 2 := by ring
    simp only [e]
    rw [intervalIntegral.integral_add (intervalIntegrable_const.sub (h1.const_mul _)) h2,
      intervalIntegral.integral_sub intervalIntegrable_const (h1.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, cell_width, smul_eq_mul]
    ring
  rw [key, key]
  set I := ∫ x in ((i:ℝ) / J)..(((i:ℝ) + 1) / J), u x
  have : m ^ 2 / J - 2 * m * I - ((J * I) ^ 2 / J - 2 * (J * I) * I) = (m - J * I) ^ 2 / J := by
    field_simp
    ring
  have h3 : 0 ≤ (m - J * I) ^ 2 / J := by positivity
  linarith

/-- The interpolant has the cell means of f' as slopes. -/
theorem nodal_slope (hf : AbsolutelyContinuousOnInterval f 0 1) {i : ℕ} (hi : i < J) :
    f (((i + 1 : ℕ):ℝ) / J) - f ((i:ℝ) / J) =
      ∫ t in ((i:ℝ) / J)..(((i:ℝ) + 1) / J), deriv f t := by
  rw [(hf.mono ?_).integral_deriv_eq_sub, Nat.cast_add, Nat.cast_one]
  rw [uIcc_of_le (cell_le J i), uIcc_of_le zero_le_one]
  exact cell_subset hi

theorem nodal_node {i : ℕ} (hi : i < J) (f : ℝ → ℝ) :
    nodal J f ((i:ℝ) / J) = f ((i:ℝ) / J) := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have e : (J:ℝ) * (i / J) = i := by field_simp
  rw [nodal, hatSum_cell hi _ (by rw [e]) (by rw [e]; linarith), e]
  simp

theorem sub_sq_integrable {a b : ℝ} {u v : ℝ → ℝ} (hu : IntervalIntegrable u volume a b)
    (hu2 : IntervalIntegrable (fun x => u x ^ 2) volume a b)
    (hv : IntervalIntegrable v volume a b)
    (hv2 : IntervalIntegrable (fun x => v x ^ 2) volume a b) :
    IntervalIntegrable (fun x => (u x - v x) ^ 2) volume a b := by
  refine ((hu2.const_mul 2).add (hv2.const_mul 2)).mono_fun
    (((intervalIntegrable_iff.mp hu).1.sub (intervalIntegrable_iff.mp hv).1).pow 2)
    (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (u x + v x)]

/-- The derivative of a spline is square integrable. -/
theorem hatSum_deriv_sq_integrable (J : ℕ) (c : ℕ → ℝ) :
    IntervalIntegrable (fun x => deriv (hatSum J c) x ^ 2) volume 0 1 := by
  obtain ⟨K, hK⟩ := hatSum_lipschitz J c
  refine (intervalIntegrable_const (c := (K:ℝ) ^ 2)).mono_fun
    ((intervalIntegrable_iff.mp (hatSum_ac J c 0 1).intervalIntegrable_deriv).1.pow 2)
    (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [norm_pow, norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [Real.norm_of_nonneg K.coe_nonneg]
  exact norm_deriv_le_of_lipschitz hK

theorem slope_sq_integrable (hf : AbsolutelyContinuousOnInterval f 0 1)
    (h2 : IntervalIntegrable (fun x => deriv f x ^ 2) volume 0 1) (J : ℕ) :
    IntervalIntegrable (fun x => (deriv (nodal J f) x - deriv f x) ^ 2) volume 0 1 :=
  sub_sq_integrable (hatSum_ac J _ 0 1).intervalIntegrable_deriv (hatSum_deriv_sq_integrable J _)
    hf.intervalIntegrable_deriv h2

/-- Comparison of the slope error with a continuous approximation of f'. -/
theorem slope_error_le (hJ : 0 < J) (hf : AbsolutelyContinuousOnInterval f 0 1)
    (h2 : IntervalIntegrable (fun x => deriv f x ^ 2) volume 0 1) {φ : ℝ → ℝ}
    (hφ : Continuous φ) {δ : ℝ} (hδ : ∀ x y : ℝ, |x - y| ≤ 1 / J → |φ x - φ y| ≤ δ) :
    ∫ x in (0:ℝ)..1, (deriv (nodal J f) x - deriv f x) ^ 2 ≤
      2 * δ ^ 2 + 2 * ∫ x in (0:ℝ)..1, (deriv f x - φ x) ^ 2 := by
  have h1 := hf.intervalIntegrable_deriv
  have hi1 : IntervalIntegrable (fun x => (deriv f x - φ x) ^ 2) volume 0 1 :=
    sub_sq_integrable h1 h2 (hφ.intervalIntegrable _ _) ((hφ.pow 2).intervalIntegrable _ _)
  have hi2 : IntervalIntegrable (fun x => 2 * δ ^ 2 + 2 * (deriv f x - φ x) ^ 2) volume 0 1 :=
    intervalIntegrable_const.add (hi1.const_mul 2)
  have e : 2 * δ ^ 2 + 2 * ∫ x in (0:ℝ)..1, (deriv f x - φ x) ^ 2 =
      ∫ x in (0:ℝ)..1, (2 * δ ^ 2 + 2 * (deriv f x - φ x) ^ 2) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hi1.const_mul 2),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    simp
  rw [e, ← sum_cells hJ (slope_sq_integrable hf h2 J)]
  refine sum_cells_le hJ hi2 fun i hi => ?_
  rw [cell_congr (G := fun x =>
    (J * (∫ t in ((i:ℝ) / J)..(((i:ℝ) + 1) / J), deriv f t) - deriv f x) ^ 2) fun x hx => by
      rw [nodal, (hatSum_hasDerivAt hi _ hx).deriv, nodal_slope hf hi]]
  refine (cell_mean_best hi h1 h2 (φ ((i:ℝ) / J))).trans ?_
  have hm := sub_sq_integrable (intervalIntegrable_const (c := φ (i / J))) intervalIntegrable_const
    h1 h2
  refine intervalIntegral.integral_mono_on (cell_le J i) (cell_integrable hm hi)
    (cell_integrable hi2 hi) fun x hx => ?_
  have h3 := hδ ((i:ℝ) / J) x (by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.1]), ← cell_width J i]
    linarith [hx.2])
  have h4 : (φ ((i:ℝ) / J) - φ x) ^ 2 ≤ δ ^ 2 := sq_le_sq' (abs_le.mp h3).1 (abs_le.mp h3).2
  nlinarith [sq_nonneg (φ ((i:ℝ) / J) - φ x + (deriv f x - φ x))]

/-- **Slopes of the interpolant.** They converge to f' in L²[0,1]. -/
theorem slope_tendsto (hf : AbsolutelyContinuousOnInterval f 0 1)
    (h2 : IntervalIntegrable (fun x => deriv f x ^ 2) volume 0 1) :
    Tendsto (fun J : ℕ => ∫ x in (0:ℝ)..1, (deriv (nodal J f) x - deriv f x) ^ 2)
      atTop (𝓝 0) := by
  have h1 := hf.intervalIntegrable_deriv
  have hL : MemLp (deriv f) (ENNReal.ofReal 2) (volume.restrict (Ioc (0:ℝ) 1)) := by
    have hm := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h1).1
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq hm).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h2)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨φ, hs, hφ, hc, -⟩ := hL.exists_hasCompactSupport_integral_rpow_sub_le two_pos
    (show 0 < ε / 8 by positivity)
  have hφ' : ∫ x in (0:ℝ)..1, (deriv f x - φ x) ^ 2 ≤ ε / 8 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    simpa [sq_abs] using hφ
  set δ := √(ε / 8)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ2 : δ ^ 2 = ε / 8 := Real.sq_sqrt (by positivity)
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuous_iff.mp
    (hs.uniformContinuous_of_continuous hc) δ hδ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  refine ⟨N + 1, fun J hJ => ?_⟩
  have hJ0 : 0 < J := by omega
  have hJ1 : 1 / (J:ℝ) < η := by
    refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hN
    exact_mod_cast hJ
  have h := slope_error_le hJ0 hf h2 hc (δ := δ) fun x y hxy => (hu (hxy.trans_lt hJ1)).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _)]
  linarith

/-- On each cell the error of the interpolant is a primitive of the slope error. -/
theorem nodal_error_le (hJ : 0 < J) (hf : AbsolutelyContinuousOnInterval f 0 1)
    (h2 : IntervalIntegrable (fun x => deriv f x ^ 2) volume 0 1) :
    (J:ℝ) ^ 2 * sqDist (nodal J f) f ≤
      ∫ x in (0:ℝ)..1, (deriv (nodal J f) x - deriv f x) ^ 2 := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hfc : ContinuousOn f (Icc 0 1) := by simpa using hf.continuousOn
  have ha : AbsolutelyContinuousOnInterval (nodal J f) 0 1 := hatSum_ac J _ 0 1
  have hd := ha.intervalIntegrable_deriv.sub hf.intervalIntegrable_deriv
  have hs := slope_sq_integrable hf h2 J
  have hD : IntervalIntegrable (fun x => (nodal J f x - f x) ^ 2) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact ((hatSum_cont J _).continuousOn.sub hfc).pow 2
  rw [sqDist, ← sum_cells hJ hD, Finset.mul_sum]
  refine sum_cells_le hJ hs fun i hi => ?_
  set S := ∫ x in ((i:ℝ) / J)..(((i:ℝ) + 1) / J), (deriv (nodal J f) x - deriv f x) ^ 2
  have hsub := cell_subset hi
  have hpt : ∀ x ∈ Icc ((i:ℝ) / J) (((i:ℝ) + 1) / J), (nodal J f x - f x) ^ 2 ≤ 1 / J * S := by
    intro x hx
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0, nodal_node hi, sub_self, zero_pow two_ne_zero]
      exact mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg_of_forall (cell_le J i) fun _ => sq_nonneg _)
    · have hu : uIcc ((i:ℝ) / J) x ⊆ uIcc 0 1 := by
        rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
        exact (Icc_subset_Icc_right hx.2).trans hsub
      have h3 : ∫ t in ((i:ℝ) / J)..x, (deriv (nodal J f) t - deriv f t) =
          nodal J f x - f x := by
        rw [intervalIntegral.integral_sub (ha.mono hu).intervalIntegrable_deriv
          (hf.mono hu).intervalIntegrable_deriv, (hf.mono hu).integral_deriv_eq_sub]
        rw [(ha.mono hu).integral_deriv_eq_sub, nodal_node hi]
        ring
      have h4 := integral_cauchy h0 (hd.mono_set hu) (hs.mono_set hu)
      rw [h3] at h4
      refine h4.trans ?_
      have h5 : ∫ t in ((i:ℝ) / J)..x, (deriv (nodal J f) t - deriv f t) ^ 2 ≤ S :=
        intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
          (Eventually.of_forall fun _ => sq_nonneg _) (cell_integrable hs hi)
      have h6 : x - (i:ℝ) / J ≤ 1 / J := by rw [← cell_width J i]; linarith [hx.2]
      exact mul_le_mul h6 h5
        (intervalIntegral.integral_nonneg_of_forall hx.1 fun _ => sq_nonneg _) (by positivity)
  have h7 := intervalIntegral.integral_mono_on (cell_le J i) (cell_integrable hD hi)
    intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, cell_width, smul_eq_mul] at h7
  calc (J:ℝ) ^ 2 * _ ≤ (J:ℝ) ^ 2 * (1 / J * (1 / J * S)) := by gcongr
    _ = S := by field_simp

/-- **Error of the interpolant.** It is o(1/J) in L²[0,1]. -/
theorem nodal_error (hf : AbsolutelyContinuousOnInterval f 0 1)
    (h2 : IntervalIntegrable (fun x => deriv f x ^ 2) volume 0 1) :
    Tendsto (fun J : ℕ => (J:ℝ) ^ 2 * sqDist (nodal J f) f) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (slope_tendsto hf h2)
    (Eventually.of_forall fun J => mul_nonneg (by positivity) (sqDist_nonneg _ _)) ?_
  filter_upwards [eventually_gt_atTop 0] with J hJ using nodal_error_le hJ hf h2

end OracleCount.GeneralPilot
