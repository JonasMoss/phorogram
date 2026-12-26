module

public import RegularSecond.Spline.Rho

/-! # The tail of $\rho_m$ -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Spline

variable {f f' v : ℝ → ℝ} {C F : ℝ} {m n J : ℕ}

/-- Deviations of f are at most $\sqrt{A/m}$. -/
theorem dev_f_sup (h : Slope v (slopeEnergy f') C) (hp : Prim f v) (hm : 0 < m) {x : ℝ}
    (hx : x ∈ Ioc (0:ℝ) 1) : |dev m f x| ≤ √(slopeEnergy f' / m) := by
  refine abs_le_sqrt ((osc_sup hm hp (slope_memLp h.toSlopeL2) hx).trans_eq ?_)
  rw [slope_energy h.toSlopeL2]; ring

/-- The mean of the diagonal. -/
theorem diag_mean (hf : UnitH1 f f') (h : Slope v (slopeEnergy f') C) (hp : Prim f v) (hJ : 0 < J)
    (hm : 0 < m) : |∫ x, dq J m x x ∂obs f| ≤
      12 * J ^ 3 / m ^ 2 + √(slopeEnergy f' / m) * (7 * J ^ 2 / m) := by
  have hfL : MemLp f 2 unitVol := hf.memLp.restrict _
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hdm : AEStronglyMeasurable (fun x => dk J m x x) unitVol := by
    refine (((dq_meas (J := J) hm).comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable).congr ?_
    filter_upwards [unit_ae] with x hx
    exact dq_in hx hx
  have hdL : MemLp (fun x => dk J m x x) 2 unitVol := by
    refine MemLp.of_bound hdm (7 * J ^ 2 / m) ?_
    filter_upwards [unit_ae] with x hx
    exact dk_sup hJ hm (Ioc_subset_Icc_self hx) hx
  have i1 : Integrable (fun x => av m f x * dk J m x x) unitVol := (av_memLp hm f).integrable_mul hdL
  have i2 : Integrable (fun x => dev m f x * dk J m x x) unitVol := (dev_memLp hm hfL).integrable_mul hdL
  have e : ∫ x, dq J m x x ∂obs f =
      ∫ x, av m f x * dk J m x x ∂unitVol + ∫ x, dev m f x * dk J m x x ∂unitVol := by
    rw [obs_int hf, ← integral_add i1 i2]
    refine integral_congr_ae ?_
    filter_upwards [unit_ae] with x hx
    rw [dq_in hx hx, dev]; ring
  have hav (x : ℝ) : 0 ≤ av m f x :=
    mul_nonneg hm'.le (integral_nonneg fun _ => hf.nonneg _)
  have hav1 : ∫ x, av m f x ∂unitVol = 1 := by
    have := dev_orth hm (fun _ => (1:ℝ)) hfL
    simp only [one_mul, dev] at this
    rw [integral_sub (l2_int hfL) (l2_int (av_memLp hm f)), ← ii_eq f, hf.mass] at this
    linarith
  have b1 : |∫ x, av m f x * dk J m x x ∂unitVol| ≤ 12 * J ^ 3 / m ^ 2 := by
    have h1 := dk_diag hJ hm fun j => m * rise f m j
    change ∫ x, av m f x * dk J m x x ∂unitVol =
      ∫ x, av m f x * ∫ t, dk J m t x ^ 2 ∂unitVol ∂unitVol at h1
    have h0 (x : ℝ) : 0 ≤ ∫ t, dk J m t x ^ 2 ∂unitVol := integral_nonneg fun _ => sq_nonneg _
    rw [h1, abs_of_nonneg (integral_nonneg fun x => mul_nonneg (hav x) (h0 x))]
    calc _ ≤ ∫ x, av m f x * (12 * J ^ 3 / m ^ 2) ∂unitVol := by
          refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (hav x) (h0 x))
            ((l2_int (av_memLp hm f)).mul_const _) ?_
          filter_upwards [unit_ae] with x hx
          exact mul_le_mul_of_nonneg_left (dk_col hJ hm hx) (hav x)
      _ = _ := by rw [integral_mul_const, hav1, one_mul]
  have b2 : |∫ x, dev m f x * dk J m x x ∂unitVol| ≤ √(slopeEnergy f' / m) * (7 * J ^ 2 / m) := by
    have := unitVol_isProb
    have h1 := norm_integral_le_of_norm_le_const (μ := unitVol) (f := fun x => dev m f x * dk J m x x)
      (C := √(slopeEnergy f' / m) * (7 * J ^ 2 / m)) (by
        filter_upwards [unit_ae] with x hx
        rw [norm_mul]
        exact mul_le_mul (dev_f_sup h hp hm hx) (dk_sup hJ hm (Ioc_subset_Icc_self hx) hx)
          (norm_nonneg _) (sqrt_nonneg _))
    simpa using h1
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add b1 b2)

/-- $\Pi f-f$ minus bin averages: size and square integral. -/
theorem gapFn_sup (h : Slope v (slopeEnergy f') C) (hp : Prim f v) (hJ : 0 < J) (hm : 0 < m) (x : ℝ) :
    |gapFn f J m x| ≤ √(98 * C / J / m) := by
  by_cases hx : x ∈ Ioc (0:ℝ) 1
  · rw [gapFn, indicator_of_mem hx]
    have hv := slope_memLp h.toSlopeL2
    refine abs_le_sqrt ((osc_sup hm (err_prim hJ hp hv _) (esl_memLp hJ hv _) hx).trans ?_)
    rw [div_eq_mul_one_div (98 * C / J), mul_comm]
    exact mul_le_mul_of_nonneg_right (proj_esl hJ h hp) (by positivity)
  · rw [gapFn, indicator_of_notMem hx, abs_zero]; positivity

theorem gapFn_sq (hf : UnitH1 f f') (hF : ∀ x, f x ≤ F) (h : Slope v (slopeEnergy f') C) (hp : Prim f v)
    (hJ : 0 < J) (hm : 0 < m) : ∫ x, gapFn f J m x ^ 2 ∂obs f ≤ F * (98 * C / J / m ^ 2) := by
  have hF0 : 0 ≤ F := (hf.nonneg 0).trans (hF 0)
  have hv := slope_memLp h.toSlopeL2
  have hE : MemLp (fun x => hatSum J (hatCoef J f) x - f x) 2 unitVol :=
    (hatSum_memLp J _).sub (hf.memLp.restrict _)
  have e : ∀ᵐ x ∂unitVol, dev m (fun x => hatSum J (hatCoef J f) x - f x) x ^ 2 = gapFn f J m x ^ 2 := by
    filter_upwards [unit_ae] with x hx; rw [gapFn, indicator_of_mem hx]
  refine (obs_le hf hF (fun _ => sq_nonneg _) ((dev_memLp hm hE).integrable_sq.congr e)).trans ?_
  rw [← integral_congr_ae e]
  refine mul_le_mul_of_nonneg_left ?_ hF0
  refine (osc_sq hm (err_prim hJ hp hv _) (esl_memLp hJ hv _)).trans ?_
  rw [div_eq_mul_one_div (98 * C / J), mul_comm]
  exact mul_le_mul_of_nonneg_right (proj_esl hJ h hp) (by positivity)

theorem gapFn_meas (hf : UnitH1 f f') : Measurable (gapFn f J m) :=
  (dev_meas ((hatSum_cont J _).measurable.sub hf.measurable) m).indicator measurableSet_Ioc

theorem all_le (hf : UnitH1 f f') (hF : ∀ x, f x ≤ F) (h : Slope v (slopeEnergy f') C) (hp : Prim f v)
    (hJ : 0 < J) (hm : 0 < m) : |allMean (obs f) (dq J m)| ≤
      √(98 * C / J / m) + √(slopeEnergy f' / m) := by
  have hP : IsProbabilityMeasure (obs f) := hf.isProbability
  rw [← (dq_bdd hf hF hJ hm).all_symm]
  have h1 := norm_integral_le_of_norm_le_const (μ := obs f) (f := colMean (obs f) (dq J m))
    (C := √(98 * C / J / m) + √(slopeEnergy f' / m)) (.of_forall fun y => by
      rw [Real.norm_eq_abs]
      by_cases hy : y ∈ Ioc (0:ℝ) 1
      · have := gapFn_eq (J := J) hf hm hy
        rw [show colMean (obs f) (dq J m) y = gapFn f J m y + dev m f y by linarith]
        exact (abs_add_le _ _).trans (add_le_add (gapFn_sup h hp hJ hm y) (dev_f_sup h hp hm hy))
      · simp only [colMean, dq, hy, and_false, ite_false, integral_zero, abs_zero]; positivity)
  simpa using h1

/-- **Tail of $\rho_m$.** -/
theorem rho_tail (hf : UnitH1 f f') (hF : ∀ x, f x ≤ F) (h : Slope v (slopeEnergy f') C) (hp : Prim f v)
    (hJ : 0 < J) (hm : 0 < m) (hn : 0 < n) {t b R V s B : ℝ} (ht : 0 < t)
    (hb : b = 7 * J ^ 2 / m) (hR : R = F * (48 * J ^ 3 / m ^ 2)) (hs : s = √(98 * C / J / m))
    (hV : V = F * (98 * C / J / m ^ 2))
    (hB : B = 12 * J ^ 3 / m ^ 2 + √(slopeEnergy f' / m) * b + (s + √(slopeEnergy f' / m))) :
    sampleLaw f n {X | Inside X ∧ 3 * t + B / n < |rho f m (fun x => splinePilot J X x - f x) X|} ≤
      ENNReal.ofReal (16 * n ^ 2 * (4 * n ^ 2 * (16 * R) ^ 2 + 3 * n * (64 * b ^ 2 * (16 * R))) /
        (n ^ 2) ^ 4 / t ^ 4) +
      ENNReal.ofReal ((4 * (9 * b ^ 2) ^ 2 / n ^ 2 + 12 * (3 * b) ^ 2 * (9 * b ^ 2) / n ^ 3) / (n * t) ^ 4) +
      ENNReal.ofReal ((4 * V ^ 2 / n ^ 2 + 12 * s ^ 2 * V / n ^ 3) / t ^ 4) := by
  have hP : IsProbabilityMeasure (obs f) := hf.isProbability
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hQ := dq_bdd hf hF hJ hm
  rw [← hb, ← hR] at hQ
  have hm3 : Measurable (diagFn f J m) :=
    ((hQ.meas.comp (measurable_id.prodMk measurable_id)).sub hQ.row_meas).sub hQ.swap.row_meas
  have hb3 (x : ℝ) : |diagFn f J m x| ≤ 3 * b := by
    have h1 := abs_le.mp (hQ.sup x x)
    have h2 := abs_le.mp (hQ.row_abs x)
    have h3 : |colMean (obs f) (dq J m) x| ≤ b := hQ.swap.row_abs x
    have h3 := abs_le.mp h3
    rw [diagFn, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hv3 : ∫ x, diagFn f J m x ^ 2 ∂obs f ≤ 9 * b ^ 2 := by
    have h1 : |∫ x, diagFn f J m x ^ 2 ∂obs f| ≤ 9 * b ^ 2 := mean_abs fun x => by
      rw [abs_pow]
      calc _ ≤ (3 * b) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hb3 x) 2
        _ = _ := by ring
    exact (le_abs_self _).trans h1
  have hcm : Measurable fun X : Fin n → ℝ => pairSum (core (obs f) (dq J m)) X := by
    unfold pairSum
    refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
    split_ifs
    · exact measurable_const
    · have h3 : Measurable fun Y : Fin n → ℝ => (Y i, Y j) := by fun_prop
      exact hQ.core_meas.comp h3
  have t1 := tail_four (μ := sampleLaw f n) (t := t)
    (U := fun X => pairSum (core (obs f) (dq J m)) X / n ^ 2)
    (B := 16 * n ^ 2 * (4 * n ^ 2 * (16 * R) ^ 2 + 3 * n * (64 * b ^ 2 * (16 * R))) / (n ^ 2) ^ 4)
    (hcm.div_const _).aemeasurable (by
      have := hf.isProbability_sample n
      refine bdd_int (b := (n * (n * (4 * b)) / n ^ 2) ^ 4) ((hcm.div_const _).pow_const 4) fun X => ?_
      rw [abs_pow, abs_div, abs_of_pos (by positivity : (0:ℝ) < n ^ 2)]
      exact pow_le_pow_left₀ (by positivity) (by gcongr; exact pairSum_abs hQ.core_abs X) 4) ht (by
      simp only [div_pow]
      rw [integral_div]
      gcongr
      exact hQ.core_four n)
  have t2 := mean_tail (P := obs f) hm3 hb3 hv3 hn (t := n * t) (by positivity)
  have t3 := mean_tail (P := obs f) (gapFn_meas (J := J) (m := m) hf) (gapFn_sup h hp hJ hm)
    (gapFn_sq hf hF h hp hJ hm) hn ht
  rw [← hs, ← hV] at t3
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add t1 t2)) t3))
  rintro X ⟨hX, hlt⟩
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon
  obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
  have h4 := diag_mean hf h hp hJ hm
  have h5 := all_le hf hF h hp hJ hm
  rw [← hb] at h4
  rw [← hs] at h5
  have h6 : |(∫ x, dq J m x x ∂obs f - allMean (obs f) (dq J m)) / n| ≤ B / n := by
    rw [abs_div, abs_of_pos hn']
    gcongr
    rw [hB]
    exact (abs_sub _ _).trans (add_le_add h4 h5)
  have h7 : |((∑ i, diagFn f J m (X i)) / n - ∫ x, diagFn f J m x ∂obs f) / n| ≤ t := by
    rw [abs_div, abs_of_pos hn', div_le_iff₀ hn', mul_comm]; exact h2
  rw [rho_split hf hF hJ hm hn hX] at hlt
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h7
  have a3 := abs_le.mp h3
  have a4 := abs_le.mp h6
  refine absurd hlt (not_lt.mpr (abs_le.mpr ⟨?_, ?_⟩)) <;>
    linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

end OracleCount.RegularSecond.Spline
