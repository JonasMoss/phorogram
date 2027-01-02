module

public import FixedBin.Floor
import Penalised.DKW
import Mathlib.Tactic

/-! Localization with a shrinking least width for oracle/note/fixed-bin/README.md,
“Setting”. DKW controls both bin masses, and the explicit population margin
keeps every near maximizer in the fixed interior with high probability. -/
open Filter Topology Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

private theorem cdf_left {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (densLaw f).real (Iio t) = F t := by
  rw [← h1.law_ext, measureReal_def, densLaw,
    withDensity_apply _ measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have h : (Iio t ∩ Ioc 0 1 : Set ℝ) =ᵐ[volume] Ioc 0 t := by
    filter_upwards [Measure.ae_ne volume t] with y hy
    exact ⟨fun h => ⟨h.2.1, h.1.le⟩, fun h => ⟨h.2.lt_of_ne hy, h.1, h.2.trans ht.2⟩⟩
  rw [Measure.restrict_congr_set h, ← integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall h1.dens.nonneg) h1.dens.cont.aestronglyMeasurable,
    ← intervalIntegral.integral_of_le ht.1]
  exact prim_ext_eq_F ht

/-- The positive gap outside the fixed interval does not depend on the floor. -/
private theorem exterior_gap {t : ℝ} (ht : 0 < t) (hu : t < 1) (hout : t ∉ cuts) :
    1/20000 ≤ 65/64 - M t := by
  have h : t < 1/10 ∨ 9/10 < t := by
    rw [cuts, mem_Icc, not_and_or, not_le, not_le] at hout
    exact hout
  have h₁ : 1/3 ≤ |t-first| := by
    unfold first
    rcases h with h | h <;> linarith [le_abs_self (t-1/2), neg_le_abs (t-1/2)]
  have h₂ : 1/3 ≤ |t-second| := by
    unfold second
    rcases h with h | h <;> linarith [le_abs_self (t-11/20), neg_le_abs (t-11/20)]
  refine le_trans ?_ (gap_bounds_of_interior ht hu).1
  rw [← abs_of_nonneg (show 0 ≤ (t-first)^4 by positivity), abs_pow, ← sq_abs]
  calc
    _ ≤ (1:ℝ)/25 * (1/3)^4 * (1/3)^2 := by norm_num
    _ ≤ _ := by gcongr

private theorem score_bound {w t : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2)
    (ht : t ∈ Icc w (1-w)) {n : ℕ} [NeZero n] {X : Data n}
    (hd : Penalised.discrepancy (densLaw f) X ≤ w/400000) :
    |empirical X t - M t| ≤ 1/100000 := by
  have : IsProbabilityMeasure (densLaw f) := h1.prob
  have h₀ : 0 < t := hw.trans_le ht.1
  have h₁ : 0 < 1-t := by linarith [ht.2]
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨h₀.le, by linarith⟩
  have hq : w/2 ≤ t*(1-t) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]
  have hf : F t ∈ Icc (0:ℝ) 1 := by
    constructor
    · simpa using F_strictMonoOn.monotoneOn (left_mem_Icc.mpr zero_le_one) ht' ht'.1
    · simpa using F_strictMonoOn.monotoneOn ht' (right_mem_Icc.mpr zero_le_one) ht'.2
  have he := (Penalised.leftCDF_sub_le_discrepancy (densLaw f) X t).trans hd
  rw [cdf_left ht'] at he
  have hm : |leftCDF X t + F t - 2*t| ≤ 2 := by
    obtain ⟨hp, hp'⟩ := leftCDF_mem X t
    rw [abs_le]
    constructor <;> linarith [hf.1, hf.2]
  have h : empirical X t - M t =
      (leftCDF X t-F t) * (leftCDF X t+F t-2*t) / (t*(1-t)) := by
    unfold empirical M score
    field_simp
    ring
  rw [h, abs_div, abs_of_pos (mul_pos h₀ h₁), abs_mul, div_le_iff₀ (mul_pos h₀ h₁)]
  linarith [mul_le_mul he hm (abs_nonneg _) (by positivity)]

private theorem dkw_limit {w : ℕ → ℝ} (hw : Widths w) :
    Tendsto (fun n : ℕ => 2 * Real.exp (-2 * (n:ℝ) * (w n/400000)^2)) atTop (𝓝 0) := by
  have h := hw.slow.atTop_div_const (by norm_num : (0:ℝ) < 400000)
  have hh := (h.atTop_mul_atTop₀ h).const_mul_atTop_of_neg (by norm_num : (-2:ℝ) < 0)
  have hc := (Real.tendsto_exp_atBot.comp hh).const_mul 2
  rw [mul_zero] at hc
  apply hc.congr
  intro n
  simp only [Function.comp_apply]
  congr 2
  linear_combination -2 * (w n / 400000)^2 * Real.sq_sqrt (Nat.cast_nonneg n)

theorem interior {w : ℕ → ℝ} (hw : Widths w) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ T : Data n → ℝ, FitsOn (w n) T →
      (samples n).real {X | T X ∉ cuts} ≤ ε := by
  have : IsProbabilityMeasure (densLaw f) := h1.prob
  filter_upwards [eventually_ge_atTop 100000, (dkw_limit hw).eventually (gt_mem_nhds he)]
    with n hn hd T hT
  have hn' : 1 ≤ n := by omega
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn'⟩
  obtain ⟨hw₀,hw₁⟩ := hw.feasible n hn'
  have htol : 1/(n:ℝ) ≤ 1/100000 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  refine le_trans (measureReal_mono ?_) ((Penalised.dkw (densLaw f) (n := n)
    (show 0 ≤ w n/400000 by positivity)).trans hd.le)
  intro X hout
  change w n/400000 < Penalised.discrepancy (densLaw f) X
  by_contra! hgood
  have hfirst : first ∈ Icc (w n) (1-w n) := by unfold first; constructor <;> linarith
  obtain ⟨ht, hfit⟩ := hT.2 X
  have hgap := exterior_gap (hw₀.trans_le ht.1) (by linarith [ht.2]) hout
  have ht' := (abs_le.mp (score_bound hw₀ hw₁ ht hgood)).2
  have hfirst' := (abs_le.mp (score_bound hw₀ hw₁ hfirst hgood)).1
  linarith [center_score (s := first) (.inl rfl), hfit first hfirst]

end OracleCount.FixedBin
