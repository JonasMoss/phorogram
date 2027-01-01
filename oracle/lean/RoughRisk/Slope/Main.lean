module

public import RoughRisk.Slope.Bound

/-! # Lemma 1 and the bound for J

`slopeExists`: under condition (A) a bounded density has a mean square slope almost everywhere, and
(f |slope|)^(2/3) is integrable. `slope_bound`: if the sums of b(I)^(2/3) are at most V, then
∫ (slope²/12)^(1/3) ≤ V. -/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.RoughRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk

variable {f : ℝ → ℝ} {M c e V x d : ℝ}

/-- The family of the N equal bins of [c,e]. -/
theorem equal_family (hc : 0 ≤ c) (hce : c < e) (he : e ≤ 1) {N : ℕ} (hN : 0 < N) :
    Family ((Finset.range N).image fun i : ℕ => (c + i*((e-c)/N), c + (i+1)*((e-c)/N))) ∧
    (∀ I ∈ (Finset.range N).image fun i : ℕ => (c + i*((e-c)/N), c + (i+1)*((e-c)/N)),
      c ≤ I.1 ∧ I.2 ≤ e) ∧
    Function.Injective fun i : ℕ => (c + i*((e-c)/N), c + (i+1)*((e-c)/N)) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hL : 0 < (e-c)/N := div_pos (sub_pos.mpr hce) hN'
  have h1 (i : ℕ) (hi : i < N) : c + (i+1)*((e-c)/N) ≤ e := by
    have h2 : ((i:ℝ)+1) ≤ N := by exact_mod_cast hi
    have h3 : (N:ℝ)*((e-c)/N) = e - c := by field_simp
    nlinarith
  have h2 (i : ℕ) : c ≤ c + i*((e-c)/N) := le_add_of_nonneg_right (by positivity)
  have hin : Function.Injective fun i : ℕ => (c + i*((e-c)/N), c + (i+1)*((e-c)/N)) := by
    intro i j hij
    have := (Prod.mk.inj hij).1
    simpa [hL.ne'] using this
  refine ⟨⟨fun I hI => ?_, fun I hI J hJ hIJ => ?_⟩, fun I hI => ?_, hin⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hI
    exact ⟨hc.trans (h2 i), by simp only; linarith, (h1 i (Finset.mem_range.mp hi)).trans he⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hJ
    refine Set.disjoint_left.mpr fun y hy hy' => hIJ ?_
    simp only [mem_Ioc] at hy hy'
    have a1 : (i:ℝ) < j+1 := lt_of_mul_lt_mul_right (by linarith [hy.1, hy'.2]) hL.le
    have a2 : (j:ℝ) < i+1 := lt_of_mul_lt_mul_right (by linarith [hy'.1, hy.2]) hL.le
    have a3 : i < j+1 := by exact_mod_cast a1
    have a4 : j < i+1 := by exact_mod_cast a2
    have : i = j := by omega
    rw [this]
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hI
    exact ⟨h2 i, h1 i (Finset.mem_range.mp hi)⟩

/-- The normalised biases of the N equal bins of [c,e], as a step function. -/
def binSlope (f : ℝ → ℝ) (c e : ℝ) (N : ℕ) (x : ℝ) : ℝ≥0∞ := ∑ i ∈ Finset.range N,
  (Ioc (c + i*((e-c)/N)) (c + (i+1)*((e-c)/N))).indicator (fun _ => ENNReal.ofReal
    ((bias f (c + i*((e-c)/N)) (c + (i+1)*((e-c)/N)) / ((e-c)/N)^3) ^ (1/3:ℝ))) x

theorem binSlope_int (hc : 0 ≤ c) (hce : c < e) (he : e ≤ 1) (hV : RoughOn f c e V) {N : ℕ}
    (hN : 0 < N) : ∫⁻ x, binSlope f c e N x ≤ ENNReal.ofReal V := by
  obtain ⟨h1, h2, h3⟩ := equal_family hc hce he hN
  have h4 := hV _ h1 h2
  rw [rough, Finset.sum_image h3.injOn] at h4
  have hL : 0 < (e-c)/N := div_pos (sub_pos.mpr hce) (by exact_mod_cast hN)
  have hb (i : ℕ) : 0 ≤ bias f (c + i*((e-c)/N)) (c + (i+1)*((e-c)/N)) :=
    bias_nonneg (by linarith)
  simp only [binSlope]
  rw [lintegral_finsetSum _ fun i _ => measurable_const.indicator measurableSet_Ioc]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h4)
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Real.rpow_nonneg (hb i) _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg (hb i) (by positivity)) _),
    Real.div_rpow (hb i) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
  congr 1
  norm_num
  field_simp
  ring_nf

/-- **The bound for the slope.** -/
theorem slope_bound (h : BDens f M) (hc : 0 ≤ c) (hce : c < e) (he : e ≤ 1)
    (hV : RoughOn f c e V) :
    ∫⁻ x in Ioo c e, ENNReal.ofReal ((slope f x ^ 2 / 12) ^ (1/3:ℝ)) ≤ ENNReal.ofReal V := by
  have hN0 : Tendsto (fun N : ℕ => (e-c)/N) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat _,
      (eventually_gt_atTop 0).mono fun N hN =>
        div_pos (sub_pos.mpr hce) (by exact_mod_cast hN)⟩
  calc ∫⁻ x in Ioo c e, ENNReal.ofReal ((slope f x ^ 2 / 12) ^ (1/3:ℝ))
      ≤ ∫⁻ x in Ioo c e, liminf (fun N => binSlope f c e N x) atTop := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).mpr ?_)
        filter_upwards [ae_slope h hc he hV] with x hs hx
        refine le_of_forall_lt fun y hy => ?_
        obtain ⟨z, hyz, hz⟩ := exists_between hy
        refine hyz.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
        have hzt : z ≠ ⊤ := (hz.trans ENNReal.ofReal_lt_top).ne
        rw [← ENNReal.ofReal_toReal hzt] at hz ⊢
        have hz1 := ENNReal.lt_ofReal_iff_toReal_lt (by simp) |>.mp hz
        rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg] at hz1
        set w := z.toReal
        have hw : 0 ≤ w := ENNReal.toReal_nonneg
        have ht : w^3 < slope f x ^ 2 / 12 := by
          have := Real.rpow_lt_rpow hw hz1 (by norm_num : (0:ℝ) < 3)
          rw [← Real.rpow_mul (by positivity)] at this
          norm_num at this
          exact_mod_cast this
        filter_upwards [hN0.eventually ((hs hx).bias_ge h ht), eventually_gt_atTop 0] with N h1 hN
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

end OracleCount.RoughRisk
