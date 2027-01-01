module

public import SquareRisk.Facts.Cheap

/-! # An unbounded density in the class

`pole` is (4/5) x^(-1/5) on (0,1] and 0 elsewhere. Its square is (16/25) x^(-2/5). Each term of its
roughness of order 7/10 is at most a constant times the increment of x^(1/50). So the two theorems
of this folder apply to a density without a bound. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Facts
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk RoughRisk

variable {l r x : ℝ}

/-- **The example.** -/
def pole : ℝ → ℝ := cut fun x => 4/5 * x^(-(1/5):ℝ)

theorem pole_eq (hx : x ∈ Ioc (0:ℝ) 1) : pole x = 4/5 * x^(-(1/5):ℝ) := cut_eqOn _ hx

theorem pole_meas : Measurable pole :=
  ((measurable_id.pow_const _).const_mul _).indicator measurableSet_Ioc

theorem pole_nonneg (x : ℝ) : 0 ≤ pole x := by
  by_cases hx : x ∈ Ioc (0:ℝ) 1
  · rw [pole_eq hx]
    have := hx.1
    positivity
  · rw [pole, cut, indicator_of_notMem hx]

theorem pole_sq (hx : x ∈ Ioc (0:ℝ) 1) : sq pole x = 16/25 * x^(-(2/5):ℝ) := by
  rw [sq, pole_eq hx, mul_pow, ← Real.rpow_mul_natCast hx.1.le]; norm_num

theorem pole_four (hx : x ∈ Ioc (0:ℝ) 1) : sq pole x ^ 2 = 256/625 * x^(-(4/5):ℝ) := by
  rw [pole_sq hx, mul_pow, ← Real.rpow_mul_natCast hx.1.le]; norm_num

/-- It is a density with an integrable fourth power. -/
theorem pole_dens : QDens pole where
  meas := pole_meas
  nonneg := pole_nonneg
  four := by
    have h1 : IntervalIntegrable (fun x : ℝ => 256/625 * x^(-(4/5):ℝ)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
    have h2 : Integrable (fun x => ‖pole x‖^4) unitVol := by
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h1).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [← pole_four hx, Real.norm_of_nonneg (pole_nonneg x), sq]; ring
    refine (memLp_norm_rpow_iff (q := 4) pole_meas.aestronglyMeasurable (by norm_num)
      (by norm_num)).mp ?_
    rw [ENNReal.div_self (by norm_num) (by norm_num), memLp_one_iff_integrable]
    exact h2.congr (ae_of_all _ fun x => by norm_num)
  mass := by
    rw [intervalIntegral.integral_congr_ae (g := fun x => 4/5 * x^(-(1/5):ℝ))
      (ae_of_all _ fun x hx => pole_eq (by rwa [uIoc_of_le zero_le_one] at hx)),
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    norm_num

/-- **It has no bound**, even after a change on a null set. -/
theorem pole_unbounded (M : ℝ) : ¬ ∀ᵐ x ∂unitVol, pole x ≤ M := by
  intro h
  have h1 : Tendsto (fun x : ℝ => x^(-(1/5):ℝ)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by norm_num)
  obtain ⟨δ, hδ, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h1.eventually (eventually_gt_atTop (5/4*M)))
  have hδ' : (0:ℝ) < min δ 1 := lt_min hδ one_pos
  have h3 := (ae_restrict_iff' measurableSet_Ioc).mp h
  have h4 : volume (Ioo 0 (min δ 1)) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.mp h3)
    have a1 : x ∈ Ioc (0:ℝ) 1 := ⟨hx.1, hx.2.le.trans (min_le_right _ _)⟩
    have a2 : 5/4*M < x^(-(1/5):ℝ) := h2 ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
    simp only [mem_ofPred_eq, Classical.not_imp, not_le]
    exact ⟨a1, by rw [pole_eq a1]; linarith⟩
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h4
  linarith

/-- The bias on one interval. -/
theorem pole_bias (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    bias (sq pole) l r / (r-l) ≤ (7*(r^(-(7/5):ℝ)*(r-l)))^2 := by
  have h : Loc (sq pole) := ⟨pole_meas.pow_const 2, by
    have := (nice_cut pole_dens).two.sq
    have e : cut pole = pole := by rw [pole, cut, cut, indicator_indicator, inter_self]
    rwa [e] at this⟩
  have hL := sub_pos.mpr hlr
  have hr0 : 0 < r := hl.trans_lt hlr
  have e1 : r^(-(2/5):ℝ) = r^(-(7/5):ℝ)*r := by
    rw [← Real.rpow_add_one hr0.ne']; norm_num
  have e2 : r^(1/5:ℝ) = (r^(-(7/5):ℝ))^2*r^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_add hr0]
    norm_num
  set R := r^(-(7/5):ℝ)
  have hR : 0 < R := by positivity
  rw [div_le_iff₀ hL]
  rcases le_total (r/2) l with h1 | h1
  · have h0 : 0 < l := by linarith
    have key : ∀ y ∈ Icc l r, (sq pole y - sq pole r)^2 ≤ (2*(R*(r-l)))^2 := fun y hy => by
      have hy0 := h0.trans_le hy.1
      have a1 : r^(-(2/5):ℝ) ≤ y^(-(2/5):ℝ) :=
        Real.rpow_le_rpow_of_nonpos hy0 hy.2 (by norm_num)
      have a2 : y^(-(2/5):ℝ) ≤ r^(-(2/5):ℝ) * (r/y) := by
        have b1 : (r/y)^(2/5:ℝ) ≤ r/y := by
          conv_rhs => rw [← Real.rpow_one (r/y)]
          exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hy0).mpr hy.2) (by norm_num)
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left b1 (by positivity))
        rw [Real.div_rpow hr0.le hy0.le, Real.rpow_neg hr0.le, Real.rpow_neg hy0.le]
        field_simp
      have a3 : r^(-(2/5):ℝ) * (r/y) - r^(-(2/5):ℝ) ≤ 2*(R*(r-l)) := by
        have : r^(-(2/5):ℝ) * (r/y) - r^(-(2/5):ℝ) = R*(r/y)*(r-y) := by rw [e1]; field_simp
        rw [this, show 2*(R*(r-l)) = R*2*(r-l) by ring]
        have : r/y ≤ 2 := by rw [div_le_iff₀ hy0]; linarith [hy.1]
        gcongr
        · exact sub_nonneg.mpr hy.2
        · exact hy.1
      rw [pole_sq ⟨hy0, hy.2.trans hr⟩, pole_sq ⟨hr0, hr⟩]
      apply sq_le_sq'
      · nlinarith [mul_pos hR hL]
      · linarith
    have h2 := intervalIntegral.integral_mono_on hlr.le (h.sq_int (sq pole r) l r)
      (intervalIntegrable_const (c := (2*(R*(r-l)))^2)) key
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    refine (h.bias_le hlr _).trans (h2.trans ?_)
    rw [mul_comm]; gcongr; norm_num
  · have h2 := h.bias_le hlr 0
    simp only [sub_zero] at h2
    have h3 : ∫ y in l..r, sq pole y^2 ≤ ∫ y in (0:ℝ)..r, sq pole y^2 :=
      intervalIntegral.integral_mono_interval hl hlr.le le_rfl (ae_of_all _ fun _ => sq_nonneg _)
        (h.sq _ _)
    have h4 : ∫ y in (0:ℝ)..r, sq pole y^2 = 256/125 * r^(1/5:ℝ) := by
      rw [intervalIntegral.integral_congr_ae (g := fun x => 256/625 * x^(-(4/5):ℝ))
        (ae_of_all _ fun x hx => pole_four (by
          rw [uIoc_of_le hr0.le] at hx; exact ⟨hx.1, hx.2.trans hr⟩)),
        intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
      norm_num; ring
    rw [h4, e2] at h3
    refine h2.trans (h3.trans ?_)
    have h5 : r^3 ≤ (2*(r-l))^3 := by gcongr; linarith
    calc 256/125*(R^2*r^3) ≤ 256/125*(R^2*(2*(r-l))^3) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ R^2*(r-l)^3 := by positivity
        nlinarith

/-- x^(1/50) grows at least in proportion. -/
theorem root_grow (hl : 0 ≤ l) (hlr : l < r) :
    1/50*(r^(-(49/50):ℝ)*(r-l)) ≤ r^(1/50:ℝ) - l^(1/50:ℝ) := by
  have hr0 : 0 < r := hl.trans_lt hlr
  have h1 := rpow_one_add_le_one_add_mul_self (s := l/r - 1)
    (by linarith [div_nonneg hl hr0.le]) (by norm_num : (0:ℝ) ≤ 1/50) (by norm_num)
  rw [add_sub_cancel, Real.div_rpow hl hr0.le, div_le_iff₀ (by positivity)] at h1
  have e : r^(1/50:ℝ) = r^(-(49/50):ℝ)*r := by rw [← Real.rpow_add_one hr0.ne']; norm_num
  have e2 : (1 + 1/50*(l/r-1))*(r^(-(49/50):ℝ)*r) =
      r^(-(49/50):ℝ)*r - 1/50*(r^(-(49/50):ℝ)*(r-l)) := by field_simp; ring
  rw [e, e2] at h1
  rw [e]; linarith

/-- **The roughness of order 7/10 of its square is finite.** -/
theorem pole_rough : RoughLE (sq pole) (7/10) 350 := by
  intro S hS
  have h1 := hS.sum_mono (w := fun x => x^(1/50:ℝ)) fun a ha b _ hab =>
    Real.rpow_le_rpow ha.1 hab (by norm_num)
  norm_num at h1
  have h2 : ∑ I ∈ S, (bias (sq pole) I.1 I.2 / (I.2-I.1))^((7/10:ℝ)/2) * (I.2-I.1)^(1-7/10:ℝ) ≤
      ∑ I ∈ S, 350*(I.2^(1/50:ℝ) - I.1^(1/50:ℝ)) := by
    refine Finset.sum_le_sum fun I hI => ?_
    obtain ⟨a1, a2, a3⟩ := hS.sub I hI
    have hL := sub_pos.mpr a2
    have hr0 : 0 < I.2 := a1.trans_lt a2
    have h3 := Real.rpow_le_rpow (div_nonneg (bias_nonneg a2.le) hL.le) (pole_bias a1 a2 a3)
      (by norm_num : (0:ℝ) ≤ (7/10:ℝ)/2)
    have h4 : ((7*(I.2^(-(7/5):ℝ)*(I.2-I.1)))^2)^((7/10:ℝ)/2) =
        7^(7/10:ℝ)*(I.2^(-(49/50):ℝ)*(I.2-I.1)^(7/10:ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num)
        (by positivity), Real.mul_rpow (by positivity) hL.le, ← Real.rpow_mul hr0.le]
      norm_num
    have h5 : (7:ℝ)^(7/10:ℝ) ≤ 7 := by
      conv_rhs => rw [← Real.rpow_one 7]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h6 : (I.2-I.1)^(7/10:ℝ)*(I.2-I.1)^(1-7/10:ℝ) = I.2-I.1 := by
      rw [← Real.rpow_add hL]; norm_num
    rw [h4] at h3
    calc _ ≤ 7^(7/10:ℝ)*(I.2^(-(49/50):ℝ)*(I.2-I.1)^(7/10:ℝ)) * (I.2-I.1)^(1-7/10:ℝ) := by gcongr
      _ = 7^(7/10:ℝ)*(I.2^(-(49/50):ℝ)*(I.2-I.1)) := by rw [mul_assoc, mul_assoc, h6]
      _ ≤ 7*(I.2^(-(49/50):ℝ)*(I.2-I.1)) := by gcongr
      _ ≤ _ := by linarith [root_grow a1 a2]
  refine h2.trans ?_
  rw [← Finset.mul_sum]
  norm_num
  linarith

/-- The two theorems hold for it. -/
theorem pole_cheap : Cheap pole := squareCheap _ _ _ pole_dens (by norm_num) pole_rough

theorem pole_sloped : Sloped pole :=
  (squareSlope _ pole_dens (pole_rough.graded (by norm_num)).noGather).1

end OracleCount.SquareRisk.Facts
