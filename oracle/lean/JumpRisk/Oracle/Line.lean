module

public import JumpRisk.Oracle.Tangent
public import JumpRisk.Oracle.Law

/-! # A Lipschitz density that is a given line on one block

The comparison of an arbitrary partition with mesh partitions is known for densities in H¹. To use
it for a density that is close to a line on one block, the positive part of the line is extended
to a density in H¹[0,1]. Its slope on the block is at most that of the line. -/

open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot hiding bias
open SharpRisk

/-- The positive part does not increase distances. -/
theorem pos_sub (x y : ℝ) : |max 0 x - max 0 y| ≤ |x - y| := by
  have h := abs_max_sub_max_le_max 0 x 0 y
  rwa [sub_self, abs_zero, max_eq_right (abs_nonneg (x-y))] at h

/-- Distance to the interval [z, e]. -/
def gap (z e y : ℝ) : ℝ := max 0 (max (z-y) (y-e))

theorem gap_lip (z e : ℝ) : LipschitzWith 1 (gap z e) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h := pos_sub (max (z-x) (x-e)) (max (z-y) (y-e))
  have h2 := abs_max_sub_max_le_max (z-x) (x-e) (z-y) (y-e)
  have e1 : |z - x - (z - y)| = |x-y| := by rw [abs_sub_comm x y]; congr 1; ring
  have e2 : |x - e - (y - e)| = |x-y| := by congr 1; ring
  rw [e1, e2, max_self] at h2
  simpa [Real.dist_eq, gap] using h.trans h2

theorem gap_nonneg (z e y : ℝ) : 0 ≤ gap z e y := le_max_left _ _

theorem gap_eq {z e y : ℝ} (h : y ∈ Icc z e) : gap z e y = 0 :=
  max_eq_left (max_le (by linarith [h.1]) (by linarith [h.2]))

/-- Product of two bounded Lipschitz functions. -/
theorem lip_mul {u v : ℝ → ℝ} {K L A B : ℝ≥0} (hu : LipschitzWith K u) (hv : LipschitzWith L v)
    (hA : ∀ x, |u x| ≤ A) (hB : ∀ x, |v x| ≤ B) :
    LipschitzWith (K*B + A*L) fun x => u x * v x := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 := hu.dist_le_mul x y
  have h2 := hv.dist_le_mul x y
  simp only [Real.dist_eq] at h1 h2 ⊢
  have e : u x * v x - u y * v y = (u x - u y) * v x + u y * (v x - v y) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  push_cast
  calc _ ≤ (K*|x-y|)*B + A*(L*|x-y|) := by
        gcongr
        · exact hB x
        · exact hA y
    _ = _ := by ring

/-- A Lipschitz density is in H¹. -/
theorem lip_h1 {φ : ℝ → ℝ} {K : ℝ≥0} (h : LipschitzWith K φ) (h0 : ∀ x, 0 ≤ φ x)
    (hm : ∫ x in (0:ℝ)..1, φ x = 1) : H1Density φ := by
  refine ⟨h.lipschitzOnWith.absolutelyContinuousOnInterval, ?_, fun x _ => h0 x, hm⟩
  refine (intervalIntegrable_const (c := (K:ℝ)^2)).mono_fun
    ((measurable_deriv φ).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simp only [norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [Real.norm_of_nonneg K.coe_nonneg]
  exact norm_deriv_le_of_lipschitz h

/-- **Extension of a line.** -/
theorem line_dens {b a B : ℝ} {N J : ℕ} (hJ : J < N) (hN2 : 2 ≤ N) (hN : 3*B < N)
    (hB : ∀ y ∈ Icc ((J:ℝ)/N) (((J:ℝ)+1)/N), b + a*y ≤ B) (hB0 : 0 ≤ B) :
    ∃ φ g : ℝ → ℝ, Dens φ g ∧ (∀ y ∈ Icc ((J:ℝ)/N) (((J:ℝ)+1)/N), φ y = max 0 (b + a*y)) ∧
      ∀ l r, (J:ℝ)/N ≤ l → l ≤ r → r ≤ ((J:ℝ)+1)/N → ∫ x in l..r, g x ^ 2 ≤ a^2*(r-l) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le J).trans_lt hJ
  set z := (J:ℝ)/N
  set e := ((J:ℝ)+1)/N
  have hz0 : 0 ≤ z := by positivity
  have he1 : e ≤ 1 := block_end_le hJ
  have hze : e = z + 1/N := by simp only [z, e]; ring
  have hze' : z ≤ e := by rw [hze]; linarith [(by positivity : (0:ℝ) < 1/N)]
  let L (y : ℝ) : ℝ := max 0 (b + a*y)
  have hL : LipschitzWith ‖a‖₊ L := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h := pos_sub (b + a*x) (b + a*y)
    rw [show b + a*x - (b + a*y) = a*(x-y) by ring, abs_mul] at h
    simpa [Real.dist_eq] using h
  let c (y : ℝ) : ℝ := max z (min y e)
  have hc : LipschitzWith 1 c := (LipschitzWith.id.min_const e).const_max z
  have hcm (y : ℝ) : c y ∈ Icc z e := ⟨le_max_left _ _, max_le hze' (min_le_right _ _)⟩
  have hce {y : ℝ} (hy : y ∈ Icc z e) : c y = y := by
    simp only [c]; rw [min_eq_left hy.2, max_eq_right hy.1]
  let χ (y : ℝ) : ℝ := max 0 (1 - N*gap z e y)
  have hχ : LipschitzWith N χ := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h := pos_sub (1 - N*gap z e x) (1 - N*gap z e y)
    have h2 := (gap_lip z e).dist_le_mul x y
    rw [show 1 - N*gap z e x - (1 - N*gap z e y) = -(N*(gap z e x - gap z e y)) by ring, abs_neg,
      abs_mul, Nat.abs_cast] at h
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, NNReal.coe_natCast] at h2 ⊢
    exact h.trans (mul_le_mul_of_nonneg_left h2 hN0.le)
  have hLB (y : ℝ) : L (c y) ∈ Icc 0 B := ⟨le_max_left _ _, max_le hB0 (hB _ (hcm y))⟩
  have hχ1 (y : ℝ) : χ y ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (by
    have := mul_nonneg hN0.le (gap_nonneg z e y); linarith)⟩
  let u (y : ℝ) : ℝ := L (c y) * χ y
  have hu := lip_mul (hL.comp hc) hχ (A := B.toNNReal) (B := 1)
    (fun x => by
      rw [Real.coe_toNNReal _ hB0]; exact (abs_of_nonneg (hLB x).1).trans_le (hLB x).2)
    (fun x => by rw [abs_of_nonneg (hχ1 x).1]; exact (hχ1 x).2)
  change LipschitzWith _ u at hu
  have hu0 (y : ℝ) : 0 ≤ u y := mul_nonneg (hLB y).1 (hχ1 y).1
  -- the mass of the first part
  have hm : ∫ y in (0:ℝ)..1, u y ≤ 1 := by
    let S := Icc (z - 1/N) (e + 1/N)
    have h1 : ∀ y, u y ≤ S.indicator (fun _ => B) y := fun y => by
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy]
        exact (mul_le_of_le_one_right (hLB y).1 (hχ1 y).2).trans (hLB y).2
      · rw [indicator_of_notMem hy]
        have h2 : 1/N ≤ gap z e y := by
          by_contra! h3
          refine hy ⟨?_, ?_⟩
          · linarith [((le_max_left (z-y) (y-e)).trans (le_max_right 0 _)).trans_lt h3]
          · linarith [((le_max_right (z-y) (y-e)).trans (le_max_right 0 _)).trans_lt h3]
        have h3 : χ y = 0 := max_eq_left (by
          have := mul_le_mul_of_nonneg_left h2 hN0.le
          rw [mul_one_div_cancel hN0.ne'] at this; linarith)
        simp only [u, h3, mul_zero, le_refl]
    have hi : IntegrableOn (S.indicator fun _ => B) (Ioc (0:ℝ) 1) :=
      (integrable_const B).indicator measurableSet_Icc
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine (setIntegral_mono (hu.continuous.intervalIntegrable 0 1).1 hi h1).trans ?_
    rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      setIntegral_const, smul_eq_mul]
    have h2 : volume.real (S ∩ Ioc 0 1) ≤ 3/N := by
      refine (measureReal_mono inter_subset_left (by simp [S])).trans_eq ?_
      rw [Real.volume_real_Icc_of_le (by rw [hze]; linarith [(by positivity : (0:ℝ) < 1/N)]), hze]
      ring
    refine (mul_le_mul_of_nonneg_right h2 hB0).trans ?_
    rw [div_mul_eq_mul_div, div_le_one hN0]; exact hN.le
  have hg : 0 < ∫ y in (0:ℝ)..1, gap z e y := by
    refine intervalIntegral.integral_pos zero_lt_one (gap_lip z e).continuous.continuousOn
      (fun y _ => gap_nonneg z e y) ?_
    rcases Nat.eq_zero_or_pos J with h | h
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, lt_max_of_lt_right (lt_max_of_lt_right ?_)⟩
      have h1 : (2:ℝ) ≤ N := by exact_mod_cast hN2
      have : e = 1/N := by simp [e, h]
      rw [this, sub_pos, div_lt_one hN0]; linarith
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, lt_max_of_lt_right (lt_max_of_lt_left ?_)⟩
      rw [sub_zero]; exact div_pos (by exact_mod_cast h) hN0
  let κ := (1 - ∫ y in (0:ℝ)..1, u y) / ∫ y in (0:ℝ)..1, gap z e y
  have hκ : 0 ≤ κ := div_nonneg (by linarith) hg.le
  let φ (y : ℝ) : ℝ := u y + κ * gap z e y
  have hκl : LipschitzWith κ.toNNReal fun y => κ * gap z e y := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h := (gap_lip z e).dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at h
    rw [Real.coe_toNNReal _ hκ, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hκ]
    exact mul_le_mul_of_nonneg_left h hκ
  have hφ := hu.add hκl
  change LipschitzWith _ φ at hφ
  have hd := (lip_h1 hφ (fun y => add_nonneg (hu0 y) (mul_nonneg hκ (gap_nonneg z e y))) (by
    simp only [φ]
    rw [intervalIntegral.integral_add (hu.continuous.intervalIntegrable _ _)
      (hκl.continuous.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      div_mul_cancel₀ _ hg.ne']
    ring)).dens
  have hval : ∀ y ∈ Icc z e, φ y = L y := fun y hy => by
    simp only [φ, u, χ, hce hy, gap_eq hy, mul_zero, sub_zero, add_zero]
    rw [max_eq_right zero_le_one, mul_one]
  refine ⟨_, _, hd, fun y hy => ?_, fun l r hl hlr hr => ?_⟩
  · rw [ext_eq ⟨hz0.trans hy.1, hy.2.trans he1⟩]; exact hval y hy
  · have h1 := intervalIntegral.integral_mono_on_of_le_Ioo hlr (hd.sq l r)
      (intervalIntegrable_const (c := a^2)) fun y hy => by
        have hy' : y ∈ Ioo z e := ⟨hl.trans_lt hy.1, hy.2.trans_le hr⟩
        rw [indicator_of_mem (show y ∈ Ioc (0:ℝ) 1 from
          ⟨hz0.trans_lt hy'.1, hy'.2.le.trans he1⟩)]
        have h2 : φ =ᶠ[𝓝 y] L := by
          filter_upwards [Ioo_mem_nhds hy'.1 hy'.2] with t ht
          exact hval t (Ioo_subset_Icc_self ht)
        rw [h2.deriv_eq, ← sq_abs a]
        have h3 := norm_deriv_le_of_lipschitz hL (x₀ := y)
        rw [coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs] at h3
        exact sq_le_sq' (by linarith [(abs_le.mp h3).1]) (abs_le.mp h3).2
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h1

end OracleCount.JumpRisk
