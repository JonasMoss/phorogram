module

public import SquareRisk.Facts.Good

/-! # The integral of the slope, without a bound

The proof of `RoughRisk/Slope/Main.lean`. -/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Facts
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk RoughRisk

variable {f : ℝ → ℝ} {c e V : ℝ}

/-- **The bound for the slope.** -/
theorem slope_bound (h : Loc f) (hc : 0 ≤ c) (hce : c < e) (he : e ≤ 1)
    (hV : RoughOn f c e V) :
    ∫⁻ x in Ioo c e, ENNReal.ofReal ((RoughRisk.slope f x ^ 2 / 12) ^ (1/3:ℝ)) ≤ ENNReal.ofReal V := by
  have hN0 : Tendsto (fun N : ℕ => (e-c)/N) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat _,
      (eventually_gt_atTop 0).mono fun N hN =>
        div_pos (sub_pos.mpr hce) (by exact_mod_cast hN)⟩
  calc ∫⁻ x in Ioo c e, ENNReal.ofReal ((RoughRisk.slope f x ^ 2 / 12) ^ (1/3:ℝ))
      ≤ ∫⁻ x in Ioo c e, liminf (fun N => binSlope f c e N x) atTop := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).mpr ?_)
        filter_upwards [ae_slope h hc he hV] with x hs hx
        refine le_of_forall_lt fun y hy => ?_
        obtain ⟨z, hyz, hz⟩ := _root_.exists_between hy
        refine hyz.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
        have hzt : z ≠ ⊤ := (hz.trans ENNReal.ofReal_lt_top).ne
        rw [← ENNReal.ofReal_toReal hzt] at hz ⊢
        have hz1 := ENNReal.lt_ofReal_iff_toReal_lt (by simp) |>.mp hz
        rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg] at hz1
        set w := z.toReal
        have hw : 0 ≤ w := ENNReal.toReal_nonneg
        have ht : w^3 < RoughRisk.slope f x ^ 2 / 12 := by
          have := Real.rpow_lt_rpow hw hz1 (by norm_num : (0:ℝ) < 3)
          rw [← Real.rpow_mul (by positivity)] at this
          norm_num at this
          exact_mod_cast this
        filter_upwards [hN0.eventually (bias_ge (hs hx) h ht), eventually_gt_atTop 0] with N h1 hN
        have hN' : (0:ℝ) < N := by exact_mod_cast hN
        have hL : 0 < (e-c)/N := div_pos (sub_pos.mpr hce) hN'
        have hq : 0 < (x-c)/((e-c)/N) := div_pos (sub_pos.mpr hx.1) hL
        obtain ⟨i, hi⟩ : ∃ i : ℕ, ⌈(x-c)/((e-c)/N)⌉₊ = i+1 :=
          Nat.exists_eq_add_one.mpr (Nat.ceil_pos.mpr hq)
        have h2 : (x-c)/((e-c)/N) ≤ i+1 := by
          have := Nat.le_ceil ((x-c)/((e-c)/N)); rw [hi] at this; exact_mod_cast this
        have h3 : (i:ℝ) < (x-c)/((e-c)/N) := Nat.lt_ceil.mp (by omega)
        rw [div_le_iff₀ hL] at h2
        rw [lt_div_iff₀ hL] at h3
        have hiN : i < N := by
          have h4 : (N:ℝ)*((e-c)/N) = e - c := by field_simp
          have : (i:ℝ) < N := lt_of_mul_lt_mul_right (by linarith [hx.2]) hL.le
          exact_mod_cast this
        have h5 := h1 (c + i*((e-c)/N)) (by linarith) (by linarith)
        rw [show c + i*((e-c)/N) + (e-c)/N = c + (i+1)*((e-c)/N) by ring] at h5
        rw [binSlope]
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.mpr hiN))
        rw [indicator_of_mem (mem_Ioc.mpr ⟨by linarith, by linarith⟩)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← le_div_iff₀ (by positivity)] at h5
        calc w = (w^3) ^ (1/3:ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hw]; norm_num
          _ ≤ _ := Real.rpow_le_rpow (by positivity) h5 (by norm_num)
    _ ≤ liminf (fun N => ∫⁻ x in Ioo c e, binSlope f c e N x) atTop :=
        lintegral_liminf_le fun N => Finset.measurable_sum _ fun i _ =>
          measurable_const.indicator measurableSet_Ioc
    _ ≤ ENNReal.ofReal V := by
        refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
        filter_upwards [eventually_gt_atTop 0] with N hN
        exact (setLIntegral_le_lintegral _ _).trans (binSlope_int hc hce he hV hN)

end OracleCount.SquareRisk.Facts
