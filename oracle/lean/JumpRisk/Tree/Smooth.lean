module

public import JumpRisk.Tree.Approx

/-! # The approximation theorem

`flat_measure`: f is differentiable almost everywhere, so nearly all points are close to a line at
small scales. This is what is needed of Egorov's theorem. `approx`: at the scale 2^{-J} some lines
on a tree with at most (1+ε) 2^J pieces have squared error at most ε 4^{-J}. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
variable {f g : ℝ → ℝ}

/-- The variation controls the increments. -/
theorem ctrl_of_bv (h : BoundedVariationOn f (Icc 0 1)) :
    Ctrl f (variationOnFromTo f (Icc 0 1) 0) := by
  intro x y hx hxy hy
  have mx : x ∈ Icc (0:ℝ) 1 := ⟨hx, hxy.trans hy⟩
  have my : y ∈ Icc (0:ℝ) 1 := ⟨hx.trans hxy, hy⟩
  rw [variationOnFromTo.sub_right h.locallyBoundedVariationOn ⟨le_rfl, zero_le_one⟩ my mx,
    variationOnFromTo.eq_of_le _ _ hxy, ← Real.dist_eq]
  have h1 : BoundedVariationOn f (Icc 0 1 ∩ Icc x y) := h.mono inter_subset_left
  exact h1.dist_le ⟨my, hxy, le_rfl⟩ ⟨mx, le_rfl, hxy⟩

theorem flat_mono {ω r r' : ℝ} (h : r ≤ r') : flatSet f ω r' ⊆ flatSet f ω r :=
  fun _ ⟨hx, β, hβ⟩ => ⟨hx, β, fun y hy hyx => hβ y hy (hyx.trans h)⟩

/-- Every point of differentiability is flat at small scales. -/
theorem flat_of_diff {ω x : ℝ} (hω : 0 < ω) (hx : x ∈ Icc (0:ℝ) 1)
    (h : DifferentiableWithinAt ℝ f (Icc 0 1) x) : ∃ J : ℕ, x ∈ flatSet f ω ((1/2) ^ J) := by
  have h1 := (hasDerivWithinAt_iff_isLittleO.mp h.hasDerivWithinAt).def hω
  obtain ⟨r, hr, h2⟩ := Metric.mem_nhdsWithin_iff.mp h1
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1/2 : ℝ) < 1)
  refine ⟨J, hx, derivWithin f (Icc 0 1) x, fun y hy hyx => ?_⟩
  have h3 := h2 ⟨by rw [Metric.mem_ball, Real.dist_eq]; exact hyx.trans_lt hJ, hy⟩
  simp only [mem_ofPred_eq, Real.norm_eq_abs, smul_eq_mul] at h3
  rwa [mul_comm (derivWithin _ _ _)]

theorem flat_measure (h : BoundedVariationOn f (Icc 0 1)) {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun J : ℕ => miss (flatSet f ω ((1/2) ^ J)) 0 1) atTop (𝓝 0) := by
  have hm : Monotone fun J : ℕ => flatSet f ω ((1/2) ^ J) ∩ Ioc 0 (0+1) := fun i j hij =>
    inter_subset_inter_left _ (flat_mono (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij))
  have h1 := tendsto_measure_iUnion_atTop (μ := volume) hm
  have h2 : volume (⋃ J : ℕ, flatSet f ω ((1/2) ^ J) ∩ Ioc 0 (0+1)) = 1 := by
    have h3 : (⋃ J : ℕ, flatSet f ω ((1/2) ^ J) ∩ Ioc 0 (0+1)) =ᵐ[volume] Ioc (0:ℝ) (0+1) := by
      refine eventuallyEqSet_iff.mpr ?_
      filter_upwards [h.locallyBoundedVariationOn.ae_differentiableWithinAt_of_mem] with x hx
      refine ⟨fun h5 => (mem_iUnion.mp h5).choose_spec.2, fun hx1 => ?_⟩
      have hx2 : x ∈ Icc (0:ℝ) 1 := by
        have : x ∈ Ioc (0:ℝ) (0+1) := hx1
        rw [zero_add] at this
        exact Ioc_subset_Icc_self this
      obtain ⟨J, hJ⟩ := flat_of_diff hω hx2 (hx hx2)
      exact mem_iUnion.mpr ⟨J, hJ, hx1⟩
    rw [measure_congr h3]; simp
  rw [h2] at h1
  have h4 := ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1).const_sub 1
  simpa [miss, Measure.real, Function.comp_def] using h4

/-- **Approximation.** The error is o(4^{-J}) with (1+o(1)) 2^J pieces. -/
theorem approx (h : BoundedVariationOn f (Icc 0 1)) (hg : ∀ᵐ x, x ∈ Ioc (0:ℝ) 1 → g x = f x)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J : ℕ in atTop, ∃ T : Tree,
      (T.leaves : ℝ) ≤ (1 + ε) * 2 ^ J ∧ Good g T 0 1 (ε * ((1/2) ^ J) ^ 2) := by
  set U := variationOnFromTo f (Icc 0 1) 0
  have hU : Ctrl f U := ctrl_of_bv h
  have hV : 0 ≤ U (0+1) - U 0 := sub_nonneg.mpr (hU.mono le_rfl (by norm_num) (by norm_num))
  set V := U (0+1) - U 0
  obtain ⟨s, hs⟩ : ∃ s : ℕ, 4 * V * √((1/2) ^ s) ≤ ε / 3 := by
    have h1 : Tendsto (fun s : ℕ => 4 * V * √((1/2 : ℝ) ^ s)) atTop (𝓝 (4 * V * √0)) :=
      ((Real.continuous_sqrt.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num))).const_mul _
    rw [Real.sqrt_zero, mul_zero] at h1
    exact (h1.eventually (ge_mem_nhds (by positivity : (0:ℝ) < ε / 3))).exists
  have hω : 0 < √(ε / 3) := Real.sqrt_pos.mpr (by positivity)
  have h2 := (flat_measure h hω).const_mul ((2:ℝ) ^ s)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (ge_mem_nhds (by positivity : (0:ℝ) < ε / 3))] with J hJ
  set k : ℝ := (1/2) ^ J with hk
  have hk0 : 0 < k := by positivity
  have hk1 : (2:ℝ) ^ J * k = 1 := by rw [hk, ← mul_pow]; norm_num
  have hk2 : (2:ℝ) ^ J = 1 / k := by rw [eq_div_iff hk0.ne', hk1]
  obtain ⟨T, t1, t2⟩ := glue hU hg hk0 hω.le s J 0 le_rfl (by rw [hk1, zero_add])
  rw [hk1, hk2] at t1 t2
  have he : extra (flatSet f √(ε/3) k) U k s 0 1 ≤ 2 * (ε / 3) / k := by
    have e1 : √(k / 2 ^ s / k ^ 3) = √((1/2) ^ s) / k := by
      rw [show k / 2 ^ s / k ^ 3 = (1/2) ^ s / k ^ 2 by rw [one_div, inv_pow]; field_simp,
        Real.sqrt_div (by positivity), Real.sqrt_sq hk0.le]
    rw [extra, e1, show (2:ℝ) ^ s * (miss (flatSet f √(ε/3) k) 0 1 / k) + 4 * V * (√((1/2) ^ s) / k)
      = (2 ^ s * miss (flatSet f √(ε/3) k) 0 1 + 4 * V * √((1/2) ^ s)) / k by ring]
    exact div_le_div_of_nonneg_right (by linarith) hk0.le
  refine ⟨T, ?_, t2.mono ?_⟩
  · rw [hk2]
    have : 2 * (ε / 3) / k ≤ ε / k := div_le_div_of_nonneg_right (by linarith) hk0.le
    have e2 : (1 + ε) * (1 / k) = 1 / k + ε / k := by ring
    linarith
  · rw [Real.sq_sqrt (by positivity)]
    have := mul_le_mul_of_nonneg_left he (pow_pos hk0 3).le
    have e3 : k ^ 3 * (2 * (ε / 3) / k) = 2 * (ε / 3) * k ^ 2 := by field_simp
    have e4 : k ^ 3 * (1 / k * (ε / 3)) = ε / 3 * k ^ 2 := by field_simp
    rw [mul_add]
    linarith

end OracleCount.JumpRisk
