module

public import RegularSecond.Spline.Ident
public import RegularSecond.Spline.Pair

/-! # The random term $\rho_m$

It is a degenerate pair sum, plus a sum of terms that are small because the projection of f is close
to f, plus terms of order 1/n. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Spline

variable {f f' v w e u : ℝ → ℝ} {A C F : ℝ} {m n j J : ℕ} {c : ℕ → ℝ}

/-- The law of one observation. -/
def obs (f : ℝ → ℝ) : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (f x)

theorem obs_int (hf : UnitH1 f f') (u : ℝ → ℝ) : ∫ x, u x ∂obs f = ∫ x, f x * u x ∂unitVol := by
  rw [obs, hf.integral_law, unitVol]
  symm
  refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
  have : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [this] with x h0 hx
  rw [hf.outside x fun h => hx ⟨lt_of_le_of_ne h.1 (Ne.symm h0), h.2⟩, zero_mul]

theorem obs_le (hf : UnitH1 f f') (hF : ∀ x, f x ≤ F) (h0 : ∀ x, 0 ≤ u x) (hu : Integrable u unitVol) :
    ∫ x, u x ∂obs f ≤ F * ∫ x, u x ∂unitVol := by
  rw [obs_int hf, ← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (hf.nonneg x) (h0 x))
    (hu.const_mul F) (.of_forall fun x => mul_le_mul_of_nonneg_right (hF x) (h0 x))

theorem dev_meas (hu : Measurable u) (m : ℕ) : Measurable (dev m u) :=
  hu.sub ((measurable_of_countable fun j : ℕ => m * rise u m j).comp (tag_meas m))

open Classical in
/-- The kernel, zero off the unit square. -/
def dq (J m : ℕ) (x y : ℝ) : ℝ := if x ∈ Ioc (0:ℝ) 1 ∧ y ∈ Ioc (0:ℝ) 1 then dk J m x y else 0

theorem dq_in {x y : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (hy : y ∈ Ioc (0:ℝ) 1) : dq J m x y = dk J m x y :=
  ite_eq_left ⟨hx, hy⟩

theorem dq_meas (hm : 0 < m) : Measurable (Function.uncurry (dq J m)) := by
  classical
  have e : Function.uncurry (dq J m) = (Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1).indicator
      fun p => ∑ i ∈ Finset.range (J + 1), dev m (kc J i) p.2 * hat J i p.1 := by
    ext ⟨x, y⟩
    by_cases h : x ∈ Ioc (0:ℝ) 1 ∧ y ∈ Ioc (0:ℝ) 1
    · rw [indicator_of_mem (mem_prod.mpr h)]
      change dq J m x y = _
      rw [dq_in h.1 h.2, dk_eq hm x h.2]; rfl
    · rw [indicator_of_notMem fun h' => h (mem_prod.mp h')]
      exact ite_eq_right h
  rw [e]
  refine Measurable.indicator ?_ (measurableSet_Ioc.prod measurableSet_Ioc)
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((dev_meas (hatSum_cont J _).measurable m).comp measurable_snd).mul
      ((hat_cont J i).measurable.comp measurable_fst)

theorem dq_bdd (hf : UnitH1 f f') (hF : ∀ x, f x ≤ F) (hJ : 0 < J) (hm : 0 < m) :
    Bdd (obs f) (dq J m) (7 * J ^ 2 / m) (F * (48 * J ^ 3 / m ^ 2)) := by
  have hF0 : 0 ≤ F := (hf.nonneg 0).trans (hF 0)
  refine ⟨dq_meas hm, fun x y => ?_, fun x => ?_, fun y => ?_⟩
  · by_cases h : x ∈ Ioc (0:ℝ) 1 ∧ y ∈ Ioc (0:ℝ) 1
    · rw [dq_in h.1 h.2]; exact dk_sup hJ hm (Ioc_subset_Icc_self h.1) h.2
    · rw [dq, ite_eq_right h, abs_zero]; positivity
  · by_cases hx : x ∈ Ioc (0:ℝ) 1
    · have e : ∀ᵐ y ∂unitVol, dk J m x y ^ 2 = dq J m x y ^ 2 := by
        filter_upwards [unit_ae] with y hy; rw [dq_in hx hy]
      have hi : Integrable (fun y => dk J m x y ^ 2) unitVol :=
        (dev_memLp hm (by rw [kernel_row]; exact hatSum_memLp J _)).integrable_sq
      refine (obs_le hf hF (fun _ => sq_nonneg _) (hi.congr e)).trans ?_
      rw [← integral_congr_ae e]
      exact mul_le_mul_of_nonneg_left (dk_row hJ hm (Ioc_subset_Icc_self hx)) hF0
    · simp only [dq, hx, false_and, ite_false]; simp; positivity
  · by_cases hy : y ∈ Ioc (0:ℝ) 1
    · have e : ∀ᵐ x ∂unitVol, dk J m x y ^ 2 = dq J m x y ^ 2 := by
        filter_upwards [unit_ae] with x hx; rw [dq_in hx hy]
      have hi : Integrable (fun x => dk J m x y ^ 2) unitVol :=
        (cont_memLp (dk_cont_left hm hy)).integrable_sq
      refine (obs_le hf hF (fun _ => sq_nonneg _) (hi.congr e)).trans ?_
      rw [← integral_congr_ae e]
      refine mul_le_mul_of_nonneg_left ((dk_col hJ hm hy).trans ?_) hF0
      gcongr; norm_num
    · simp only [dq, hy, and_false, ite_false]; simp; positivity

theorem dq_col (hf : UnitH1 f f') (hm : 0 < m) {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) :
    colMean (obs f) (dq J m) y = dev m (hatProj J f) y := by
  rw [colMean, obs_int hf, ← dk_int hm (hf.memLp.restrict _) hy]
  refine integral_congr_ae ?_
  filter_upwards [unit_ae] with x hx
  rw [dq_in hx hy, mul_comm]

theorem dq_row (hf : UnitH1 f f') {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    rowMean (obs f) (dq J m) x = ∫ y, f y * dk J m x y ∂unitVol := by
  rw [rowMean, obs_int hf]
  refine integral_congr_ae ?_
  filter_upwards [unit_ae] with y hy
  rw [dq_in hx hy]

/-- $\Pi f-f$ minus its bin averages. -/
def gapFn (f : ℝ → ℝ) (J m : ℕ) : ℝ → ℝ :=
  (Ioc (0:ℝ) 1).indicator (dev m fun x => hatSum J (hatCoef J f) x - f x)

theorem gapFn_eq (hf : UnitH1 f f') (hm : 0 < m) {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) :
    gapFn f J m y = colMean (obs f) (dq J m) y - dev m f y := by
  have hfL : MemLp f 2 unitVol := hf.memLp.restrict _
  rw [gapFn, indicator_of_mem hy, dev_sub hm (hatSum_memLp J _) hfL hy, dq_col hf hm hy, hatProj_eq hfL]

/-- The diagonal without its row and column means. -/
def diagFn (f : ℝ → ℝ) (J m : ℕ) (x : ℝ) : ℝ :=
  dq J m x x - rowMean (obs f) (dq J m) x - colMean (obs f) (dq J m) x

/-- **Splitting $\rho_m$.** -/
theorem rho_split (hf : UnitH1 f f') (hF : ∀ x, f x ≤ F) (hJ : 0 < J) (hm : 0 < m) (hn : 0 < n)
    {X : Fin n → ℝ} (hX : Inside X) : rho f m (fun x => splinePilot J X x - f x) X =
      pairSum (core (obs f) (dq J m)) X / n ^ 2 +
      ((∑ i, diagFn f J m (X i)) / n - ∫ x, diagFn f J m x ∂obs f) / n +
      ((∑ i, gapFn f J m (X i)) / n - ∫ x, gapFn f J m x ∂obs f) +
      (∫ x, dq J m x x ∂obs f - allMean (obs f) (dq J m)) / n := by
  have hP : IsProbabilityMeasure (obs f) := hf.isProbability
  have hB := dq_bdd hf hF hJ hm
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hfL : MemLp f 2 unitVol := hf.memLp.restrict _
  have hg : splinePilot J X = fun y => ∑ k, 1 / (n:ℝ) * hatKernel J (X k) y := by
    ext y; simp only [splinePilot, linPilot, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by rw [hatKernel_symm]; ring
  have hKL (k : Fin n) : MemLp (hatKernel J (X k)) 2 unitVol := by
    rw [kernel_row]; exact hatSum_memLp J _
  have hgL : MemLp (splinePilot J X) 2 unitVol := by rw [pilot_eq]; exact hatSum_memLp J _
  have hd (y : ℝ) (hy : y ∈ Ioc (0:ℝ) 1) : dev m (fun x => splinePilot J X x - f x) y =
      ∑ k, 1 / (n:ℝ) * dk J m (X k) y - dev m f y := by
    rw [dev_sub hm hgL hfL hy, hg, dev_lin hm _ _ _ hKL hy]; rfl
  have h1 : (∑ i, dev m (fun x => splinePilot J X x - f x) (X i)) / n =
      (∑ i, ∑ k, dq J m (X i) (X k)) / n ^ 2 - (∑ i, dev m f (X i)) / n := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => hd _ (hX i), Finset.sum_sub_distrib, sub_div]
    congr 1
    simp only [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => dq_in (hX k) (hX i)]
    field_simp
  have i1 (k : Fin n) : Integrable (fun x => 1 / (n:ℝ) * (f x * dk J m (X k) x)) unitVol :=
    (hfL.integrable_mul (dev_memLp hm (hKL k))).const_mul _
  have i2 : Integrable (fun x => f x * dev m f x) unitVol := hfL.integrable_mul (dev_memLp hm hfL)
  have h2 : ∫ x, f x * dev m (fun x => splinePilot J X x - f x) x ∂unitVol =
      (∑ k, rowMean (obs f) (dq J m) (X k)) / n - ∫ x, f x * dev m f x ∂unitVol := by
    rw [Finset.sum_div]
    simp only [dq_row hf (hX _)]
    have e (k : Fin n) : (∫ y, f y * dk J m (X k) y ∂unitVol) / n =
        ∫ y, 1 / (n:ℝ) * (f y * dk J m (X k) y) ∂unitVol := by rw [integral_const_mul]; ring
    simp only [e]
    rw [← integral_finsetSum _ fun k _ => i1 k,
      ← integral_sub (integrable_finsetSum _ fun k _ => i1 k) i2]
    refine integral_congr_ae ?_
    filter_upwards [unit_ae] with y hy
    rw [hd y hy, mul_sub, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ => by ring
  have i3 : Integrable (colMean (obs f) (dq J m)) (obs f) := bdd_int hB.swap.row_meas hB.swap.row_abs
  have i4 : Integrable (rowMean (obs f) (dq J m)) (obs f) := bdd_int hB.row_meas hB.row_abs
  have i5 : Integrable (fun x => dq J m x x) (obs f) :=
    bdd_int (hB.meas.comp (measurable_id.prodMk measurable_id)) fun x => hB.sup x x
  have i6 : Integrable (fun x => dq J m x x - rowMean (obs f) (dq J m) x) (obs f) := i5.sub i4
  have h3 : ∫ x, gapFn f J m x ∂obs f = allMean (obs f) (dq J m) - ∫ x, f x * dev m f x ∂unitVol := by
    have i7 : Integrable (fun x => f x * colMean (obs f) (dq J m) x) unitVol := by
      refine (hfL.integrable_mul (dev_memLp hm (hatProj_memLp (J := J) hfL))).congr ?_
      filter_upwards [unit_ae] with y hy
      rw [Pi.mul_apply, dq_col hf hm hy]
    rw [← hB.all_symm, obs_int hf, obs_int hf, ← integral_sub i7 i2]
    refine integral_congr_ae ?_
    filter_upwards [unit_ae] with y hy
    rw [gapFn_eq hf hm hy]; ring
  have h4 : ∫ x, diagFn f J m x ∂obs f = ∫ x, dq J m x x ∂obs f - 2 * allMean (obs f) (dq J m) := by
    simp only [diagFn]
    rw [integral_sub i6 i3, integral_sub i5 i4, hB.all_symm, ← allMean]; ring
  have h5 : ∑ i, gapFn f J m (X i) =
      ∑ i, colMean (obs f) (dq J m) (X i) - ∑ i, dev m f (X i) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => gapFn_eq hf hm (hX i)
  rw [rho, h1, h2, h3, h4, h5, Bdd.split (P := obs f) hn X]
  simp only [diagFn]
  field_simp
  ring

end OracleCount.RegularSecond.Spline
