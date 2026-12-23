module

public import AlmostSure.OracleLoss
public import SharpRisk.FewBins
public import ScoreWeight.Base
import Mathlib.Tactic

/-! # More than any multiple of n^{1/3} bins is enough

`bins_enough`: if K_n / n^{1/3} → ∞, however slowly, then with probability tending to one some
histogram with at most K_n bins has loss at most (1+δ) times the least loss of all histograms.
`oracle_floor`: for a density that is not uniform the least loss is at least a n^{-2/3}, outside
events of probability C/n². `count_many`: histograms within every tolerance of the least loss have
at least c n^{2/3} occupied bins. All events are measurable (`WHP`, `Sure`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Threshold
open GeneralPilot SharpRisk SharpCount AlmostSure
variable {f : ℝ → ℝ}

/-- The constant of the sharp risk is positive unless f is uniform. -/
theorem sharp_pos (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    0 < sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) := by
  refine mul_pos sharpC_pos ?_
  have h0 : ∀ᵐ x ∂unitVol, 0 ≤ ScoreWeight.freeW f x := (ScoreWeight.h1_ae h).mono fun x hx =>
    Real.rpow_nonneg (mul_nonneg hx.1 (abs_nonneg _)) _
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (integral_nonneg_of_ae h0).lt_of_ne fun h1 => ?_
  have h2 := (integral_eq_zero_iff_of_nonneg_ae h0 (ScoreWeight.freeW_int h)).1 h1.symm
  refine GridGeneral.not_flat h.dens (fun h3 => ?_) ?_
  · obtain ⟨x, hx, hx1⟩ := hne
    exact hx1 ((ext_eq hx).symm.trans (h3 x hx))
  filter_upwards [h2, ScoreWeight.h1_ae h, GridGeneral.ext_ae f] with x h3 h4 h5
  rw [h5.2]
  by_contra hd
  have h6 := abs_pos.2 hd
  have hf : 0 < f x := h4.1.lt_of_ne fun h7 => h6.ne' (h4.2 h7.symm)
  have : 0 < (f x * |deriv f x|)^(2/3:ℝ) := by positivity
  exact this.ne' h3

/-- **The least loss has order n^{-2/3}** for every density that is not uniform. -/
theorem oracle_floor (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ a : ℝ, 0 < a ∧ Sure f fun n X => a * (n:ℝ)^(1/3:ℝ) ≤ n * oracleLoss f X := by
  have hL := sharp_pos h hne
  set L := sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)
  obtain ⟨c, hc⟩ := oracle_near h
  refine ⟨L/2, half_pos hL, (hc (L/12) (by positivity)).mono ?_⟩
  filter_upwards [mean_near h hc (ε := L/12) (by positivity), eventually_gt_atTop 0,
    (oracle_tendsto h).eventually_const_le (show 3*L/4 < L by linarith)] with n h1 hn h2 X h3
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (n:ℝ)^(1/3:ℝ))
  have h5 : (n:ℝ)^(2/3:ℝ) * (n:ℝ)^(1/3:ℝ) = n := by
    rw [← Real.rpow_add hn']; norm_num
  rw [mul_right_comm, h5] at h4
  linarith [(abs_le.mp h1).2, (abs_le.mp h3).1]

/-- With K_n / n^{1/3} → ∞ some histogram with at most K_n bins comes within δ n^{-2/3} of the least
loss. This is `binsNeeded_small` with a measurable event. -/
theorem near_enough (h : H1Density f) {K : ℕ → ℕ}
    (hK : Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    WHP f fun n X => ∃ C : Bins, FreePartition C ∧ C.card ≤ K n ∧
      histLoss f X C ≤ oracleLoss f X + δ * (n:ℝ)^(-(2/3):ℝ) := by
  have hp := sampleLaw_prob h
  obtain ⟨G, B, hP, -, hcard, H⟩ := few_bins_sharp hK
  obtain ⟨hm, hi, hl⟩ := H f h
  obtain ⟨C, -, hC⟩ := oracle_risk h
  have h0 := (hl.sub (oracle_tendsto h)).div_const δ
  rw [sub_self, zero_div] at h0
  intro η hη
  filter_upwards [hi, hcard, eventually_gt_atTop 0, h0.eventually_le_const hη] with n h2 h3 hn h4
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ho := (hC n hn).1
  set v := δ * (n:ℝ)^(-(2/3):ℝ) with hv
  have hv0 : 0 < v := by positivity
  let e (X : Fin n → ℝ) : ℝ := histLoss f X (B n X) - oracleLoss f X
  have he (X) : 0 ≤ e X := sub_nonneg.mpr (oracleLoss_le f X (hP n X).free)
  have hem : Measurable e := (hm n).sub (measurable_oracleLoss h n)
  have hM := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall he) (h2.sub ho) v
  refine ⟨{X | v ≤ e X}ᶜ, (measurableSet_le measurable_const hem).compl, ?_, fun X hX => ?_⟩
  · rw [compl_compl]
    have h6 : (sampleLaw f n).real {X | v ≤ e X} ≤ (∫ X, e X ∂sampleLaw f n) / v := by
      rw [le_div_iff₀ hv0, mul_comm]; exact hM
    have h7 : ∫ X, e X ∂sampleLaw f n = ∫ X, histLoss f X (B n X) ∂sampleLaw f n -
        ∫ X, oracleLoss f X ∂sampleLaw f n := integral_sub h2 ho
    refine h6.trans (le_of_eq_of_le ?_ h4)
    rw [h7, hv, Real.rpow_neg hn'.le]
    field_simp
  · have hX' : histLoss f X (B n X) - oracleLoss f X < v := not_le.mp hX
    refine ⟨B n X, (hP n X).free, ?_, by linarith⟩
    have h5 := h3 X
    rw [div_mul_cancel₀ _ (by positivity : (n:ℝ)^(1/3:ℝ) ≠ 0)] at h5
    exact_mod_cast h5

/-- **(a) More than any multiple of n^{1/3} bins is enough.** -/
theorem bins_enough (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {K : ℕ → ℕ}
    (hK : Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    WHP f fun n X => ∃ C : Bins, FreePartition C ∧ C.card ≤ K n ∧
      histLoss f X C ≤ (1 + δ) * oracleLoss f X := by
  obtain ⟨a, ha, h1⟩ := oracle_floor h hne
  refine ((near_enough h hK (show 0 < δ*a by positivity)).and
    (WHP.of_mostly fun _ hη => h1.mostly hη)).transfer ?_
  filter_upwards [eventually_gt_atTop 0] with n hn X ⟨⟨C, c1, c2, c3⟩, h2⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨C, c1, c2, c3.trans ?_⟩
  have h7 : a * (n:ℝ)^(-(2/3):ℝ) ≤ oracleLoss f X := by
    refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ h2) hn'
    have : (n:ℝ) * (n:ℝ)^(-(2/3):ℝ) = (n:ℝ)^(1/3:ℝ) := by
      nth_rw 1 [← Real.rpow_one (n:ℝ)]
      rw [← Real.rpow_add hn']; norm_num
    rw [mul_left_comm, this]
  nlinarith [mul_le_mul_of_nonneg_left h7 hδ.le]

/-- **(c) Near optimal histograms have many occupied bins.** The least number of occupied bins that
occurs within every positive tolerance of the least loss is at least c n^{2/3}. -/
theorem count_many (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ WHP f fun n X => c * (n:ℝ)^(2/3:ℝ) ≤ loCount f X := by
  have hp := sampleLaw_prob h
  obtain ⟨c, hc, h1⟩ := h1_lower_probability h hne
  refine ⟨c, hc, fun δ hδ => ?_⟩
  filter_upwards [h1.eventually_const_le (show 1-δ < 1 by linarith)] with n hn
  have hE : MeasurableSet {X : Fin n → ℝ | c * (n:ℝ)^(2/3:ℝ) ≤ loCount f X} :=
    measurableSet_le measurable_const (h.counts_measurable n).1
  refine ⟨_, hE, ?_, fun X hX => hX⟩
  rw [probReal_compl_eq_one_sub hE]
  change 1 - δ ≤ (sampleLaw f n).real _ at hn
  linarith

end OracleCount.Threshold
