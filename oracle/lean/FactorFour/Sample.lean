module
public import FactorFour.Local
public import Penalised.DKW
import Mathlib.Tactic

/-! The iid sample: the empirical process is centred and uniformly small, and the loss and
score of a measurable fit are bounded and integrable. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
open GeneralPilot Penalised
variable {k n : ℕ} {w : ℝ} {s t : Fin (k+1) → ℝ} {f : ℝ → ℝ}

theorem Density.prob (hf : Density f) : IsProbabilityMeasure (densLaw f) := by
  rw [← hf.h1.law_ext]; exact hf.h1.dens.prob

theorem cdf_real (hf : Density f) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    (densLaw f).real (Iio z) = F f z := by
  rw [← hf.h1.law_ext, measureReal_def, densLaw,
    withDensity_apply _ measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have h : (Iio z ∩ Ioc 0 1 : Set ℝ) =ᵐ[volume] Ioc 0 z := by
    filter_upwards [Measure.ae_ne volume z] with y hy
    exact ⟨fun h => ⟨h.2.1,le_of_lt h.1⟩, fun h => ⟨h.2.lt_of_ne hy,h.1,h.2.trans hz.2⟩⟩
  rw [Measure.restrict_congr_set h, ← integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall hf.h1.dens.nonneg) hf.h1.dens.cont.aestronglyMeasurable,
    ← intervalIntegral.integral_of_le hz.1]
  rfl

theorem G_le (hf : Density f) [NeZero n] (X : Fin n → ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    haveI := hf.prob; |G f X x| ≤ discrepancy (densLaw f) X := by
  have := hf.prob
  rw [G,← cdf_real hf hx]
  exact leftCDF_sub_le_discrepancy _ _ _

theorem left_mem (X : Fin n → ℝ) (t : ℝ) : leftCDF X t ∈ Icc (0:ℝ) 1 := by
  have h : ∀ i, (if X i < t then (1:ℝ) else 0) ∈ Icc (0:ℝ) 1 := fun i => by
    split_ifs <;> simp
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (h i).1) n.cast_nonneg,?_⟩
  refine div_le_one_of_le₀ ?_ n.cast_nonneg
  exact (Finset.sum_le_sum fun i _ => (h i).2).trans (by simp)

theorem left_meas {T : (Fin n → ℝ) → ℝ} (hT : Measurable T) :
    Measurable fun X : Fin n → ℝ => leftCDF X (T X) := by
  unfold leftCDF
  refine (Finset.measurable_fun_sum _ fun i _ => ?_).div_const _
  exact Measurable.ite (measurableSet_lt (measurable_pi_apply _) hT)
    measurable_const measurable_const

/-- A strict-left count does not change on a short interval to the left. -/
theorem left_const (X : Fin n → ℝ) (x : ℝ) : ∀ᶠ y in 𝓝[≤] x, leftCDF X y = leftCDF X x := by
  have h : ∀ᶠ y in 𝓝[≤] x, ∀ i, (X i < y ↔ X i < x) := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : X i < x
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hi)] with y hy
      exact ⟨fun _ => hi,fun _ => hy⟩
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact ⟨fun h => absurd (h.trans_le hy) hi,fun h => absurd h hi⟩
  filter_upwards [h] with y hy
  simp only [leftCDF,hy]

theorem disc_int (hf : Density f) (n : ℕ) [NeZero n] : haveI := hf.prob
    Integrable (fun X => discrepancy (densLaw f) X ^ 2) (sampleLaw f n) := by
  have := hf.prob
  refine (integrable_const (1:ℝ)).mono'
    ((measurable_discrepancy _).pow_const 2).aestronglyMeasurable (ae_of_all _ fun X => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hu : discrepancy (densLaw f) X ≤ 1 := kolmogorovSmirnovDist_le_one _ _
  nlinarith [(abs_nonneg _).trans (G_le hf X (x := 0) (by simp))]

theorem mp_int {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {φ : α → β} (h : MeasurePreserving φ μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    (∫ a, g (φ a) ∂μ) = ∫ b, g b ∂ν := by
  rw [← h.map_eq] at hg ⊢
  exact (integral_map h.measurable.aemeasurable hg).symm

theorem left_int (hf : Density f) (x : ℝ) : Integrable (fun X : Fin n → ℝ => leftCDF X x)
    (sampleLaw f n) := by
  have := hf.prob
  exact (integrable_const (1:ℝ)).mono' (left_meas measurable_const).aestronglyMeasurable
    (ae_of_all _ fun X => by rw [Real.norm_eq_abs,abs_of_nonneg (left_mem X x).1]; exact (left_mem X x).2)

theorem left_mean (hf : Density f) (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (∫ X : Fin n → ℝ, leftCDF X x ∂sampleLaw f n) = F f x := by
  have := hf.prob
  let I := (Iio x).indicator (fun _ : ℝ => (1:ℝ))
  have hi : Integrable I (densLaw f) := (integrable_const _).indicator measurableSet_Iio
  have hp (i : Fin n) : MeasurePreserving (fun X => X i) (sampleLaw f n) (densLaw f) :=
    measurePreserving_eval (fun _ : Fin n => densLaw f) i
  have hj (i : Fin n) : Integrable (fun X => I (X i)) (sampleLaw f n) :=
    ((hp i).integrable_comp hi.aestronglyMeasurable).mpr hi
  change (∫ X, (∑ i, I (X i)) / (n:ℝ) ∂sampleLaw f n) = _
  rw [integral_div, integral_finsetSum _ (fun i _ => hj i)]
  have he (i : Fin n) : (∫ X, I (X i) ∂sampleLaw f n) = F f x := by
    rw [mp_int (hp i) hi.aestronglyMeasurable]
    unfold I
    rw [integral_indicator measurableSet_Iio, setIntegral_const,smul_eq_mul,mul_one,cdf_real hf hx]
  simp_rw [he]
  simp [mul_div_cancel_left₀, Nat.ne_of_gt hn]

theorem freq_cdf (hw : 0 ≤ w) (ht : t ∈ Cuts k w) (X : Fin n → ℝ) (i : Fin k) :
    freq X t i = leftCDF X (t i.succ) - leftCDF X (t i.castSucc) :=
  sampleMass_eq X (mono hw ht (Fin.castSucc_le_succ i))

theorem score_fitted (hw : 0 < w) (ht : t ∈ Cuts k w) (X : Fin n → ℝ) :
    score X (fitted X t) = -∑ i, freq X t i^2 / width t i := by
  rw [fitted,score_step hw.le ht,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := width_pos hw ht i
  change (freq X t i / width t i)^2 * width t i - 2 * (freq X t i / width t i * freq X t i) = _
  field_simp
  ring

theorem loss_fitted (hf : Density f) (hw : 0 < w) (ht : t ∈ Cuts k w) (X : Fin n → ℝ) :
    loss f (fitted X t) = ∑ i, (freq X t i^2 - 2 * freq X t i * mass f t i) / width t i +
      ∫ x in (0:ℝ)..1, f x^2 := by
  rw [fitted,loss_step hf,test_step hw.le ht hf]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have := width_pos hw ht i
  change (freq X t i / width t i)^2 * width t i - 2 * (freq X t i / width t i * mass f t i) = _
  field_simp

variable {T : (Fin n → ℝ) → Fin (k+1) → ℝ}

private theorem small {a b l : ℝ} (hw : 0 < w) (hl : w ≤ l) (ha : |a| ≤ b) : |a/l| ≤ b/w := by
  rw [abs_div,abs_of_pos (hw.trans_le hl)]
  exact div_le_div₀ ((abs_nonneg _).trans ha) ha hw hl

theorem freq_abs (hw : 0 ≤ w) (ht : t ∈ Cuts k w) (X : Fin n → ℝ) (i : Fin k) :
    |freq X t i| ≤ 1 := by
  rw [freq_cdf hw ht,abs_le]
  have a := left_mem X (t i.succ)
  have b := left_mem X (t i.castSucc)
  constructor <;> linarith [a.1,a.2,b.1,b.2]

theorem mass_abs (hf : Density f) (hw : 0 ≤ w) (ht : t ∈ Cuts k w) (i : Fin k) :
    |mass f t i| ≤ 1 := by
  rw [mass_eq hf hw ht,abs_le]
  have a := F_mem hf (mem01 hw ht i.succ)
  have b := F_mem hf (mem01 hw ht i.castSucc)
  constructor <;> linarith [a.1,a.2,b.1,b.2]

theorem freq_meas (hw : 0 ≤ w) (hT : Measurable T) (hm : ∀ X, T X ∈ Cuts k w) (i : Fin k) :
    Measurable fun X => freq X (T X) i := by
  simp only [freq_cdf hw (hm _)]
  exact (left_meas ((measurable_pi_apply _).comp hT)).sub (left_meas ((measurable_pi_apply _).comp hT))

theorem score_int (hf : Density f) (hw : 0 < w) (hT : Measurable T) (hm : ∀ X, T X ∈ Cuts k w) :
    Integrable (fun X => score X (fitted X (T X))) (sampleLaw f n) := by
  have := hf.prob
  simp only [score_fitted hw (hm _)]
  have hc (j) : Measurable fun X => T X j := (measurable_pi_apply j).comp hT
  refine (integrable_finsetSum _ fun i _ => (integrable_const (1/w)).mono' ?_ ?_).neg
  · exact (((freq_meas hw.le hT hm i).pow_const 2).div
      ((hc _).sub (hc _))).aestronglyMeasurable
  · refine ae_of_all _ fun X => small hw ((hm X).2.2 i) ?_
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (freq_abs hw.le (hm X) X i)

theorem loss_int (hf : Density f) (hw : 0 < w) (hT : Measurable T) (hm : ∀ X, T X ∈ Cuts k w) :
    Integrable (fun X => loss f (fitted X (T X))) (sampleLaw f n) := by
  have := hf.prob
  simp only [loss_fitted hf hw (hm _),mass_eq hf hw.le (hm _)]
  have hc (j) : Measurable fun X => T X j := (measurable_pi_apply j).comp hT
  have hF : Measurable (F f) := (prim_cont hf.h1.dens.cont).measurable
  refine (integrable_finsetSum _ fun i _ => (integrable_const (3/w)).mono' ?_ ?_).add
    (integrable_const _)
  · exact ((((freq_meas hw.le hT hm i).pow_const 2).sub (((freq_meas hw.le hT hm i).const_mul 2).mul
      ((hF.comp (hc _)).sub (hF.comp (hc _))))).div ((hc _).sub (hc _))).aestronglyMeasurable
  · refine ae_of_all _ fun X => small hw ((hm X).2.2 i) ?_
    have a := freq_abs hw.le (hm X) X i
    have b := mass_abs hf hw.le (hm X) i
    rw [mass_eq hf hw.le (hm X)] at b
    refine (abs_sub _ _).trans ?_
    rw [abs_pow,abs_mul,abs_mul,abs_two]
    have h1 := pow_le_one₀ (n := 2) (abs_nonneg _) a
    have h2 := mul_le_mul a b (abs_nonneg _) zero_le_one
    linarith

/-- The training score of the fixed best histogram is unbiased. -/
theorem reference_mean (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) (hn : 0 < n) :
    Integrable (fun X : Fin n → ℝ => score X (average f s)) (sampleLaw f n) ∧
    (∫ X : Fin n → ℝ, score X (average f s) ∂sampleLaw f n) = test f (average f s) := by
  have := hf.prob
  have hi (i : Fin k) : Integrable (fun X : Fin n → ℝ => freq X s i) (sampleLaw f n) := by
    simp only [freq_cdf hw.le hs]
    exact (left_int hf _).sub (left_int hf _)
  have hm (i : Fin k) : (∫ X : Fin n → ℝ, freq X s i ∂sampleLaw f n) = mass f s i := by
    simp only [freq_cdf hw.le hs]
    rw [integral_sub (left_int hf _) (left_int hf _),left_mean hf hn (mem01 hw.le hs _),
      left_mean hf hn (mem01 hw.le hs _),mass_eq hf hw.le hs]
  have hj (i : Fin k) (a b : ℝ) : Integrable (fun X : Fin n → ℝ => a - 2*(b*freq X s i))
      (sampleLaw f n) := (integrable_const _).sub (((hi i).const_mul _).const_mul _)
  unfold average
  simp only [score_step hw.le hs]
  refine ⟨integrable_finsetSum _ fun i _ => hj i _ _,?_⟩
  rw [integral_finsetSum _ fun i _ => hj i _ _,test_step hw.le hs hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sub (integrable_const _) (((hi i).const_mul _).const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul,integral_const_mul,hm]

end OracleCount.FactorFour
