module

public import JumpRisk.Line.Upper
public import JumpRisk.Line.LowerLimit
public import HalfRisk.Measurable

/-! # The oracle risk on the line and on the half-line

**Theorems** `lineOracleLimit` and `halfOracleLimit`: for every density of bounded variation on the
line or on the half-line, n^{2/3} times the oracle risk converges to C ∫ (f|f'|)^{2/3}. The
integral is finite, and there is no condition on the tails.

The half-line needs only an upper bound of its own. A density on the half-line, set to zero on the
negative side, has bounded variation on the line, and the lower bound on the line holds for all
partitions, so also for those of the half-line. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open LineRisk HalfRisk SharpRisk OnLine

variable {f v : ℝ → ℝ} {M V : ℝ} {n : ℕ}

namespace OnLine

theorem oracle_eq_knot (f : ℝ → ℝ) (X : Fin n → ℝ) : lineOracle f X = lineKnotLoss f X univ := by
  refine le_antisymm (lineKnotLoss_univ f X) ?_
  have : Nonempty {C : Bins // LineFit X C} := (exists_lineFit X).elim fun B hB => ⟨⟨B, hB⟩⟩
  exact le_ciInf fun C => lineKnotLoss_le f C.2 fun _ _ => ⟨mem_univ _, mem_univ _⟩

theorem line_integrable (h : LineV f M v V) (n : ℕ) :
    Integrable (lineOracle f (n := n)) (sampleLaw n (tailLaw f)) := by
  have := h.density.prob
  have : IsProbabilityMeasure (sampleLaw n (tailLaw f)) := by unfold sampleLaw; infer_instance
  refine Integrable.of_bound (measurable_lineOracle h.int h.sq).aestronglyMeasurable
    (∫ x, f x ^ 2) (Eventually.of_forall fun X => ?_)
  rw [Real.norm_of_nonneg (lineOracle_nonneg f X)]
  exact lineOracle_le_sq h.int h.sq h.nonneg X

/-- The upper bound for n times the risk, in the scale of the theorem. -/
theorem scaled_le {a c : ℝ} (hn : 0 < n) (h : n * a ≤ (n:ℝ)^(1/3:ℝ)*c) :
    (n:ℝ)^(2/3:ℝ) * a ≤ c := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [scaled_eq hn, div_le_iff₀ (by positivity)]
  linarith

theorem sample_nonneg (h : LineV (HalfRisk.cut f) M v V) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw n (tailLaw (HalfRisk.cut f)), ∀ i, 0 ≤ X i := by
  have := h.density.prob
  have h1 : ∀ᵐ x ∂tailLaw (HalfRisk.cut f), 0 ≤ x := by
    rw [tailLaw, ae_withDensity_iff h.meas.ennreal_ofReal]
    refine ae_of_all _ fun x h2 => ?_
    by_contra h3
    exact h2 (by rw [cut_neg (not_le.mp h3), ENNReal.ofReal_zero])
  exact ae_all_iff.mpr fun i => (measurePreserving_eval
    (fun _ : Fin n => tailLaw (HalfRisk.cut f)) i).quasiMeasurePreserving.ae h1

theorem half_aesm (h : LineV (HalfRisk.cut f) M v V) (n : ℕ) :
    AEStronglyMeasurable (halfOracle f (n := n)) (sampleLaw n (tailLaw (HalfRisk.cut f))) := by
  choose B hB0 hB hBm using fun k : ℕ => exists_measurable_half (n := n)
    (g := fun _ => HalfRisk.cut f) (fun _ => h.int) (fun _ => h.sq) measurable_const
    (fun _ _ => measurable_const) (show (0:ℝ) < 1/((k:ℝ)+1) by positivity)
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun k X => lineLoss (HalfRisk.cut f) X (B k X))
    (fun k => (hBm k _ h.int h.sq).aestronglyMeasurable) ?_
  filter_upwards [sample_nonneg h n] with X hX
  obtain ⟨B₀, hB₀⟩ := exists_halfFit hX
  have : Nonempty {B : Bins // HalfFit X B} := ⟨⟨B₀, hB₀⟩⟩
  have h1 : Tendsto (fun k : ℕ => halfOracle f X + 1/((k:ℝ)+1)) atTop (𝓝 (halfOracle f X)) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (halfOracle f X)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun k => ?_) fun k => ?_
  · simp only
    rw [← halfLoss_eq f (hB k X hX).1]
    exact halfOracle_le f (hB k X hX).1
  · simp only
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun C => ?_
    rw [halfLoss_eq f C.2, sub_le_iff_le_add]
    exact (hB k X hX).2 C C.2

theorem half_integrable (h : LineV (HalfRisk.cut f) M v V) (n : ℕ) :
    Integrable (halfOracle f (n := n)) (sampleLaw n (tailLaw (HalfRisk.cut f))) := by
  have := h.density.prob
  have : IsProbabilityMeasure (sampleLaw n (tailLaw (HalfRisk.cut f))) := by
    unfold sampleLaw; infer_instance
  refine Integrable.of_bound (half_aesm h n) (∫ x, HalfRisk.cut f x ^ 2) ?_
  filter_upwards [sample_nonneg h n] with X hX
  rw [Real.norm_of_nonneg (halfOracle_nonneg f X), halfOracle_eq]
  exact knotLoss_le_sq h subset_rfl hX

/-- The integrand of the limit, for a density set to zero on the negative side. -/
theorem rate_cut (f : ℝ → ℝ) : rate (HalfRisk.cut f) =ᵐ[volume]
    (Ici (0:ℝ)).indicator fun x => (f x * |deriv f x|)^(2/3:ℝ) := by
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
  rcases lt_or_ge x 0 with h | h
  · rw [indicator_of_notMem (notMem_Ici.mpr h), rate, cut_neg h, zero_mul,
      Real.zero_rpow (by norm_num)]
  · have h1 : HalfRisk.cut f =ᶠ[𝓝 x] f := by
      filter_upwards [Ioi_mem_nhds (h.lt_of_ne' hx)] with y hy using cut_eq (le_of_lt hy)
    rw [indicator_of_mem (mem_Ici.mpr h), rate, h1.deriv_eq, cut_eq h]

end OnLine

/-- **The oracle risk for densities of bounded variation on the line.** -/
theorem lineOracleLimit : LineOracleLimit := by
  intro f hf
  obtain ⟨M, v, V, h⟩ := of_line hf
  refine ⟨h.rate_int, fun n _ => line_integrable h n, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.line_upper (ε := ε/6) (by positivity), eventually_gt_atTop 0,
    line_lower h (fun n _ => line_integrable h n) (half_pos hε)] with n h1 hn h2
  simp only [← oracle_eq_knot] at h1
  have h3 := scaled_le hn h1
  change |_ - sharpC * ∫ x, rate f x| < ε
  rw [abs_lt]
  constructor <;> linarith

/-- **The oracle risk for densities of bounded variation on the half-line.** -/
theorem halfOracleLimit : HalfOracleLimit := by
  intro f hf
  obtain ⟨M, v, V, h⟩ := of_half hf
  have hr := rate_cut f
  have hl : halfLimit f = sharpC * ∫ x, rate (HalfRisk.cut f) x := by
    rw [integral_congr_ae hr, integral_indicator measurableSet_Ici, halfLimit]
  refine ⟨(integrable_indicator_iff measurableSet_Ici).mp (h.rate_int.congr hr),
    fun n _ => by rw [halfLaw_eq]; exact half_integrable h n, ?_⟩
  rw [Metric.tendsto_nhds, hl, halfLaw_eq]
  intro ε hε
  have h0 : below (HalfRisk.cut f) 0 = 0 := by
    rw [below, integral_Iic_eq_integral_Iio]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => cut_neg hx
  filter_upwards [h.half_upper h0 (sample_nonneg h) (fun x hx => cut_neg hx) (ε := ε/6)
    (by positivity), eventually_gt_atTop 0,
    line_lower h (fun n _ => line_integrable h n) (half_pos hε)] with n h1 hn h2
  simp only [← halfOracle_eq] at h1
  have h3 := scaled_le hn h1
  have h4 : ∫ X, lineOracle (HalfRisk.cut f) X ∂sampleLaw n (tailLaw (HalfRisk.cut f)) ≤
      ∫ X, halfOracle f X ∂sampleLaw n (tailLaw (HalfRisk.cut f)) := by
    refine integral_mono_ae (line_integrable h n) (half_integrable h n) ?_
    filter_upwards [sample_nonneg h n] with X hX
    obtain ⟨B₀, hB₀⟩ := exists_halfFit hX
    have : Nonempty {B : Bins // HalfFit X B} := ⟨⟨B₀, hB₀⟩⟩
    exact le_ciInf fun C => (lineOracle_le _ C.2.1).trans_eq (halfLoss_eq f C.2).symm
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OracleCount.JumpRisk
