module

public import LineRisk.Embed
public import SharpRisk.UpperBound

/-! # The average over the blocks inside [1/4,3/4]

The versions of `average_limit`, `mesh_limit` and the lower bound for mesh risks that use only the
blocks inside [1/4,3/4]. There the density on [0,1] is the rescaled copy of f. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineRisk
open GeneralPilot SharpRisk
variable {f φ γ : ℝ → ℝ} {o W : ℝ} {N T k J : ℕ}

/-- The block J lies inside [1/4,3/4]. -/
def MidBlock (N J : ℕ) : Prop := 1/4 ≤ (J:ℝ)/N ∧ ((J:ℝ)+1)/N ≤ 3/4

open scoped Classical in
/-- The blocks inside [1/4,3/4]. -/
def mid (N : ℕ) : Finset ℕ := (Finset.range N).filter (MidBlock N)

theorem mem_mid : J ∈ mid N ↔ J < N ∧ MidBlock N J := by
  classical
  rw [mid, Finset.mem_filter, Finset.mem_range]

theorem mid_card (N : ℕ) : (mid N).card ≤ N := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range N)

theorem mid_sum_le {u : ℕ → ℝ} (hu : ∀ J, 0 ≤ u J) :
    ∑ J ∈ mid N, u J ≤ ∑ J ∈ Finset.range N, u J := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun J _ _ => hu J

/-- The average risk of the blocks inside [1/4,3/4] converges. -/
theorem mid_average (hD : Dens φ γ) (hT : 0 < T) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (∑ J ∈ mid (blocks T n), ∫ X, blockOpt φ X (blocks T n) (T*k) J
      ∂iidLaw (densLaw φ) n) / blocks T n) atTop
        (𝓝 (∫ x in (1/4:ℝ)..3/4, modelRisk |γ x| (φ x) (1/k) (T*k))) := by
  classical
  have hm : 0 < T*k := Nat.mul_pos hT hk
  let V (n J : ℕ) : ℝ := if MidBlock (blocks T n) J then
    ∫ X, blockOpt φ X (blocks T n) (T*k) J ∂iidLaw (densLaw φ) n else 0
  have hV0 (n J : ℕ) : 0 ≤ V n J := by
    simp only [V]; split_ifs
    exacts [integral_nonneg fun X => blockOpt_nonneg _ _ _ _ _, le_rfl]
  have hN (n : ℕ) : 0 < blocks T (n+1) := blocks_pos hT n.succ_pos
  have hf : Integrable φ unitVol :=
    ((hD.cont.intervalIntegrable 0 1).1 : IntegrableOn φ (Ioc 0 1) volume)
  have hg : Integrable (fun x => γ x ^ 2) unitVol :=
    ((hD.sq 0 1).1 : IntegrableOn (fun x => γ x ^ 2) (Ioc 0 1) volume)
  have hG : ∫ x, ((T:ℝ)^3 * γ x ^ 2 + φ x) ∂unitVol =
      (T:ℝ)^3 * (∫ x in (0:ℝ)..1, γ x ^ 2) + 1 := by
    have h1 := hD.mass
    rw [intervalIntegral.integral_of_le zero_le_one] at h1
    rw [integral_add (hg.const_mul _) hf, integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one]
    exact congrArg _ h1
  have hlim : ∀ᵐ x ∂unitVol, Tendsto (fun n : ℕ => V n ⌊(blocks T n:ℝ) * x⌋₊) atTop
      (𝓝 ((Ioc (1/4:ℝ) (3/4)).indicator (fun x => modelRisk |γ x| (φ x) (1/k) (T*k)) x)) := by
    have hne (c : ℝ) : ∀ᵐ x ∂unitVol, x ≠ c := ae_restrict_of_ae (Measure.ae_ne volume c)
    filter_upwards [block_limit hD hT hk, ae_hasDeriv hD, hne (1/4), hne (3/4)] with x h1 h2 h3 h4
    have hl := block_point_tendsto hT h2.1.1 (y := fun n => (⌊(blocks T n:ℝ) * x⌋₊:ℝ)/blocks T n)
      (Eventually.of_forall fun n => ⟨le_rfl, by gcongr; linarith⟩)
    have hr := block_point_tendsto hT h2.1.1
      (y := fun n => ((⌊(blocks T n:ℝ) * x⌋₊:ℝ)+1)/blocks T n)
      (Eventually.of_forall fun n => ⟨by gcongr; linarith, le_rfl⟩)
    by_cases hx : x ∈ Ioc (1/4:ℝ) (3/4)
    · rw [indicator_of_mem hx]
      refine h1.congr' ?_
      filter_upwards [hl.eventually_const_le (lt_of_le_of_ne hx.1.le (Ne.symm h3)),
        hr.eventually_le_const (lt_of_le_of_ne hx.2 h4)] with n h5 h6
      simp only [V]; rw [ite_eq_left ⟨h5, h6⟩]
    · rw [indicator_of_notMem hx]
      refine tendsto_const_nhds.congr' ?_
      rcases lt_or_gt_of_ne h3 with h | h
      · filter_upwards [hl.eventually_lt_const h] with n h5
        simp only [V]; rw [ite_eq_right fun h6 => h5.not_ge h6.1]
      · have h7 : 3/4 < x := not_le.mp fun h8 => hx ⟨h, h8⟩
        filter_upwards [hr.eventually_const_lt h7] with n h5
        simp only [V]; rw [ite_eq_right fun h6 => h5.not_ge h6.2]
  have h := pratt (μ := unitVol) (φ := fun n x => V (n+1) ⌊(blocks T (n+1):ℝ) * x⌋₊)
    (G := fun n x => oneBin φ γ (blocks T (n+1)) (n+1) ⌊(blocks T (n+1):ℝ) * x⌋₊)
    (G' := fun x => (T:ℝ)^3 * γ x ^ 2 + φ x)
    (fun n => (step_measurable _ _).aestronglyMeasurable) (fun n => step_integrable _ _)
    ((hg.const_mul _).add hf) (fun n => ae_of_all _ fun x => hV0 _ _)
    (fun n => (ae_hasDeriv hD).mono fun x hx => by
      have h1 := integral_blockOpt_le hD n.succ_pos hm (floor_lt hx.1 (hN n))
      have h0 := (integral_nonneg fun X => blockOpt_nonneg φ X _ _ _).trans h1
      simp only [V]; split_ifs
      exacts [h1, h0])
    (hlim.mono fun x hx => hx.comp (tendsto_add_atTop_nat 1))
    ((ae_hasDeriv hD).mono fun x hx =>
      (oneBin_tendsto hD hT hx.1 hx.2.2).comp (tendsto_add_atTop_nat 1)) (by
      rw [hG]
      simp only [fun n => oneBin_integral hD (hN n) (n+1)]
      exact (((scale_cube_tendsto hT).mul_const _).add_const 1).comp (tendsto_add_atTop_nat 1))
  have hI : ∫ x, (Ioc (1/4:ℝ) (3/4)).indicator (fun x => modelRisk |γ x| (φ x) (1/k) (T*k)) x
      ∂unitVol = ∫ x in (1/4:ℝ)..3/4, modelRisk |γ x| (φ x) (1/k) (T*k) := by
    rw [integral_indicator measurableSet_Ioc, unitVol, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc (by norm_num) (by norm_num)),
      intervalIntegral.integral_of_le (by norm_num)]
  rw [hI] at h
  refine (tendsto_add_atTop_iff_nat 1).mp (h.congr fun n => ?_)
  rw [step_integral (V (n+1)) (hN n), mid, Finset.sum_filter]

/-- The scaled sum of the risks of the blocks inside [1/4,3/4] converges. -/
theorem midSum_tendsto (hD : Dens φ γ) (hT : 0 < T) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (∑ J ∈ mid (blocks T n), ∫ X, blockOpt φ X (blocks T n) (T*k) J
      ∂iidLaw (densLaw φ) n) / (n:ℝ)^(1/3:ℝ)) atTop
        (𝓝 ((∫ x in (1/4:ℝ)..3/4, modelRisk |γ x| (φ x) (1/k) (T*k)) / T)) := by
  have h := (blocks_ratio T).mul (mid_average hD hT hk)
  rw [one_div_mul_eq_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (blocks T n : ℝ) ≠ 0 := by exact_mod_cast (blocks_pos hT hn).ne'
  field_simp

theorem mid_aemeasurable (hD : Dens φ γ) : AEMeasurable γ (volume.restrict (uIoc (1/4:ℝ) (3/4))) :=
  (hD.int (1/4) (3/4)).def'.aestronglyMeasurable.aemeasurable

theorem mid_risk_aemeasurable (hD : Dens φ γ) (δ : ℝ) (m : ℕ) :
    AEMeasurable (fun x => modelRisk |γ x| (φ x) δ m)
      (volume.restrict (uIoc (1/4:ℝ) (3/4))) :=
  (modelRisk_continuous δ m).measurable.comp_aemeasurable
    ((continuous_abs.measurable.comp_aemeasurable (mid_aemeasurable hD)).prodMk
      hD.cont.measurable.aemeasurable)

/-- The limit of the mesh risks as T = k grows. -/
theorem mid_mesh_limit (hD : Dens φ γ) :
    Tendsto (fun q : ℕ => (∫ x in (1/4:ℝ)..3/4, modelRisk |γ x| (φ x) (1/q) (q*q)) / q) atTop
      (𝓝 (sharpC * ∫ x in (1/4:ℝ)..3/4, (φ x * |γ x|)^(2/3:ℝ))) := by
  simp_rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => γ x ^ 2 / 12 + φ x) (Eventually.of_forall fun q => ?_) ?_
    (((hD.sq _ _).div_const _).add (hD.cont.intervalIntegrable _ _))
    (Eventually.of_forall fun x _ => ?_)
  · exact ((mid_risk_aemeasurable hD _ _).div_const _).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with q hq
    refine Eventually.of_forall fun x _ => ?_
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    have h0 := modelRisk_nonneg |γ x| (hD.nonneg x) (one_div_pos.mpr hq').le (q*q)
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hq']
    have h1 := modelRisk_le (a := |γ x|) (hD.nonneg x) hq hq
    rw [sq_abs] at h1
    linarith
  · have h := modelRisk_tendsto (abs_nonneg (γ x)) (hD.nonneg x)
    rwa [mul_comm |γ x|] at h

/-- The integrand of the constant is at most f + f'². -/
theorem rpow_young {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (a*b)^(2/3:ℝ) ≤ a + b^2 := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 2/3) (w₂ := 1/3) (p₁ := a) (p₂ := b^2)
    (by norm_num) (by norm_num) ha (sq_nonneg b) (by norm_num)
  have e : (b^2)^(1/3:ℝ) = b^(2/3:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
  rw [e, ← Real.mul_rpow ha hb] at h
  linarith [sq_nonneg b]

/-- The constant is dominated by every mesh risk. -/
theorem mid_mesh_ge (hD : Dens φ γ) (hT : 0 < T) (hk : 0 < k) :
    sharpC * (∫ x in (1/4:ℝ)..3/4, (φ x * |γ x|)^(2/3:ℝ)) ≤
      (∫ x in (1/4:ℝ)..3/4, modelRisk |γ x| (φ x) (1/k) (T*k)) / T := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h1 : IntervalIntegrable (fun x => (φ x * |γ x|)^(2/3:ℝ)) volume (1/4) (3/4) := by
    refine ((hD.cont.intervalIntegrable _ _).add (hD.sq _ _)).mono_fun
      ((hD.cont.measurable.aemeasurable.mul (continuous_abs.measurable.comp_aemeasurable
        (mid_aemeasurable hD))).pow_const _).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have h2 := rpow_young (hD.nonneg x) (abs_nonneg (γ x))
    rw [sq_abs] at h2
    dsimp only
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg (hD.nonneg x) (abs_nonneg _)) _)]
    exact h2.trans (le_abs_self _)
  have h2 : IntervalIntegrable (fun x => modelRisk |γ x| (φ x) (1/k) (T*k)) volume (1/4) (3/4) := by
    refine (((hD.sq _ _).div_const 12).add (hD.cont.intervalIntegrable _ _) |>.const_mul
      (T:ℝ)).mono_fun (mid_risk_aemeasurable hD _ _).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have h3 := modelRisk_nonneg |γ x| (hD.nonneg x) (one_div_pos.mpr hk').le (T*k)
    have h4 := modelRisk_le (a := |γ x|) (hD.nonneg x) hT hk
    rw [sq_abs] at h4
    dsimp only
    rw [Real.norm_of_nonneg h3]
    exact h4.trans (le_abs_self _)
  rw [le_div_iff₀ hT', mul_right_comm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by norm_num) (h1.const_mul _) h2 fun x _ => ?_
  have h3 := modelRisk_ge (abs_nonneg (γ x)) (hD.nonneg x) (one_div_pos.mpr hk')
    (Nat.mul_pos hT hk)
  refine le_of_eq_of_le ?_ h3
  rw [mul_comm |γ x|]; push_cast; field_simp

/-- The constant of the copy is W times the constant of f on the window. -/
theorem mid_const (h : LineH1 f) (hW : 0 < W) (hφ : ∀ y ∈ Icc (1/8:ℝ) (7/8), φ y = W*f (o+W*y))
    (hγ : ∀ y ∈ Ioo (1/8:ℝ) (7/8), γ y = W^2*deriv f (o+W*y)) :
    ∫ y in (1/4:ℝ)..3/4, (φ y * |γ y|)^(2/3:ℝ) =
      W * ∫ x in o+W*(1/4)..o+W*(3/4), (f x * |deriv f x|)^(2/3:ℝ) := by
  rw [← copy_integral, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le (by norm_num)] at hy
  have h1 := h.density.nonneg (o+W*y)
  have e : (W^3)^(2/3:ℝ) = W*W := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hW.le, ← pow_two, ← Real.rpow_natCast]; norm_num
  rw [hφ y ⟨by linarith [hy.1], by linarith [hy.2]⟩, hγ y ⟨by linarith [hy.1], by linarith [hy.2]⟩,
    abs_mul, abs_of_pos (by positivity : 0 < W^2),
    show W*f (o+W*y)*(W^2*|deriv f (o+W*y)|) = W^3*(f (o+W*y)*|deriv f (o+W*y)|) by ring,
    Real.mul_rpow (by positivity) (by positivity), e]

end OracleCount.LineRisk
