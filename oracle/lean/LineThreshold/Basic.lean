module

public import HalfRisk.Risk
public import LineRisk.Risk
public import HalfRisk.Couple
public import Threshold.Final

/-! # The threshold for the number of bins on ℝ and on [0,∞): definitions

Fits are `LineFit` on ℝ and `HalfFit` on [0,∞): finitely many disjoint finite bins that contain all
observations. All bins count, also the empty ones. The histogram is zero outside the bins. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.LineThreshold
open LineRisk HalfRisk SharpRisk
variable {μ : Measure ℝ} {f p : ℝ → ℝ} {D : Set ℝ}

/-- The density f on D is monotone for large |x|. On [0,∞) only the first line says something. -/
structure MonoTails (D : Set ℝ) (f : ℝ → ℝ) : Prop where
  right : ∃ R : ℝ, AntitoneOn f (D ∩ Ici R)
  left : ∃ R : ℝ, MonotoneOn f (D ∩ Iic R)

/-- P holds with probability tending to one for samples from μ. For a set that is not measurable
the outer probability of the complement is meant. -/
def Likely (μ : Measure ℝ) (P : ∀ n : ℕ, (Fin n → ℝ) → Prop) : Prop :=
  Tendsto (fun n : ℕ => sampleLaw n μ {X | ¬ P n X}) atTop (𝓝 0)

theorem Likely.mono {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop} (h : Likely μ P)
    (hPQ : ∀ᶠ n : ℕ in atTop, ∀ X, P n X → Q n X) : Likely μ Q :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le)
    (hPQ.mono fun _ h1 => measure_mono fun X hX hP => hX (h1 X hP))

theorem Likely.and {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop} (hP : Likely μ P) (hQ : Likely μ Q) :
    Likely μ fun n X => P n X ∧ Q n X := by
  have h1 := hP.add hQ
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => (measure_mono fun X hX => ?_).trans (measure_union_le _ _)
  by_cases h : P n X
  · exact .inr fun h2 => hX ⟨h, h2⟩
  · exact .inl h

theorem Likely.of_ae {P : ∀ n : ℕ, (Fin n → ℝ) → Prop}
    (h : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw n μ, P n X) : Likely μ P :=
  tendsto_const_nhds.congr' (h.mono fun _ h1 => (ae_iff.mp h1).symm)

/-- For large n the statement holds for at least one sample. -/
theorem Likely.exists_mem [IsProbabilityMeasure μ] {P : ∀ n : ℕ, (Fin n → ℝ) → Prop}
    (h : Likely μ P) : ∀ᶠ n : ℕ in atTop, ∃ X, P n X := by
  filter_upwards [h.eventually_lt_const zero_lt_one] with n hn
  by_contra! hno
  have h1 : {X : Fin n → ℝ | ¬ P n X} = univ := eq_univ_of_forall hno
  have : IsProbabilityMeasure (sampleLaw n μ) := by unfold sampleLaw; infer_instance
  rw [h1, measure_univ] at hn
  exact lt_irrefl _ hn

/-! ### Both cases at once -/

/-- The integrand of the limit. -/
def rate (p : ℝ → ℝ) (x : ℝ) : ℝ := (p x * |deriv p x|)^(2/3:ℝ)

/-- What the proofs use about the density p and the interval D that contains the bins. For D = ℝ it
is the density, and for D = [0,∞) it is the density continued by zero. -/
structure Setting (D : Set ℝ) (p : ℝ → ℝ) : Prop where
  density : SquareDensity p
  pos : ∀ x, 0 < p x → x ∈ D
  up : ∀ x ∈ D, ∀ y, x ≤ y → y ∈ D
  ac : ∀ u ∈ D, ∀ v, u ≤ v → AbsolutelyContinuousOnInterval p u v
  deriv_sq : ∀ u ∈ D, ∀ v, u ≤ v → IntervalIntegrable (fun x => deriv p x ^ 2) volume u v
  fits : ∀ n : ℕ, ∀ᵐ X ∂sampleLaw n (tailLaw p), ∃ B, LineFit X B ∧ KnotsIn D B
  rate_int : Integrable (rate p)
  rate_pos : 0 < sharpC * ∫ x, rate p x
  best_int : ∀ᶠ n : ℕ in atTop,
    Integrable (fun X : Fin n → ℝ => lineKnotLoss p X D) (sampleLaw n (tailLaw p))
  best_lim : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
    ∫ X, lineKnotLoss p X D ∂sampleLaw n (tailLaw p)) atTop (𝓝 (sharpC * ∫ x, rate p x))

theorem lineOracle_univ (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) :
    lineKnotLoss f X univ = lineOracle f X :=
  Equiv.iInf_congr (Equiv.subtypeEquivRight fun _ => and_iff_left fun _ _ => ⟨trivial, trivial⟩)
    fun _ => rfl

theorem line_setting (h : LineH1 f) : Setting univ f := by
  obtain ⟨h1, h2, h3, h4⟩ := line_sharp_risk h
  refine ⟨h.density, fun _ _ => trivial, fun _ _ _ _ => trivial, fun u _ v _ => h.ac u v,
    fun u _ v _ => h.deriv_sq.intervalIntegrable, fun n => Eventually.of_forall fun X => ?_, h1, h2,
    ?_, ?_⟩
  · obtain ⟨B, hB⟩ := exists_lineFit X
    exact ⟨B, hB, fun _ _ => ⟨trivial, trivial⟩⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    simp_rw [lineOracle_univ]; exact h3 n hn
  · simp_rw [lineOracle_univ]; exact h4

/-- The slope of the continued density. -/
theorem cut_deriv {x : ℝ} (hx : x ≠ 0) : deriv (cut f) x = HalfRisk.slope f x := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [HalfRisk.slope, indicator_of_notMem (notMem_Ioi.mpr h.le)]
    have h1 : cut f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy using cut_neg hy
    rw [h1.deriv_eq, deriv_const]
  · rw [HalfRisk.slope, indicator_of_mem (mem_Ioi.mpr h)]
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy using cut_eq (le_of_lt hy)

theorem cut_rate (f : ℝ → ℝ) : risk f =ᵐ[volume] rate (cut f) := by
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
  rw [risk, rate, cut_deriv hx]

theorem half_setting (h : HalfH1 f) : Setting (Ici 0) (cut f) := by
  obtain ⟨-, h2, h3, h4⟩ := half_sharp_risk h
  have h5 : halfLimit f = sharpC * ∫ x, rate (cut f) x := by
    rw [halfLimit_eq, integral_congr_ae (cut_rate f)]
  rw [halfLaw_eq] at h3 h4
  rw [h5] at h2 h4
  refine ⟨h.density, fun x hx => ?_, fun x hx y hxy => hx.trans hxy, fun u hu v huv => ?_,
    fun u hu v huv => ?_, fun n => ?_, (risk_int h).congr (cut_rate f), h2, ?_, ?_⟩
  · by_contra h6
    rw [cut_neg (notMem_Ici.mp h6)] at hx
    exact lt_irrefl _ hx
  · refine (ext_ac h u v).congr fun x hx => ?_
    rw [uIcc_of_le huv] at hx
    have h6 : 0 ≤ x := (mem_Ici.mp hu).trans hx.1
    rw [HalfRisk.ext_eq h6, cut_eq h6]
  · refine ((slope_sq h).congr ?_).intervalIntegrable
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
    rw [cut_deriv hx]
  · filter_upwards [sample_pos h n] with X hX
    obtain ⟨B, hB⟩ := exists_halfFit fun i => (hX i).le
    exact ⟨B, halfFit_iff.mp hB⟩
  · simp_rw [← halfOracle_eq]; exact Eventually.of_forall h3
  · simp_rw [← halfOracle_eq]; exact h4

end OracleCount.LineThreshold
