module
public import Penalised.Mean
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! Brownian increments at a deterministic affine clock, as continuous paths. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ} {s r : ℝ}

def clock (W : ℝ≥0 → Ω → ℝ) (s r : ℝ) (t : ℝ≥0) (ω : Ω) :=
  (√r)⁻¹ * (W (s.toNNReal + r.toNNReal*t) ω - W s.toNNReal ω)

def scaledPath (W : ℝ≥0 → Ω → ℝ) (s r : ℝ) (ω : Ω) : Path := by
  classical
  exact if h : Continuous (clock W s r · ω) then
    ⟨fun t => clock W s r t.toNNReal ω, h.comp continuous_real_toNNReal⟩ else 0

private theorem clock_brownian (h : IsBrownianReal W μ) (s : ℝ) (hr : 0 < r) :
    IsBrownianReal (clock W s r) μ := by
  unfold clock
  simpa only [ Real.coe_toNNReal _ hr.le] using
    (h.shift s.toNNReal).smul (Real.toNNReal_pos.mpr hr).ne'

private theorem scaledPath_clock (h : IsBrownianReal W μ) (s : ℝ) (hr : 0 < r) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ, scaledPath W s r ω t = clock W s r t.toNNReal ω := by
  filter_upwards [(clock_brownian h s hr).cont] with ω hω t
  simp [scaledPath, hω]

theorem scaledPath_ae (h : IsBrownianReal W μ) (hs : 0 ≤ s) (hr : 0 < r) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ, 0 ≤ t → scaledPath W s r ω t =
      (W (s+r*t).toNNReal ω - W s.toNNReal ω)/√r := by
  filter_upwards [scaledPath_clock h s hr] with ω hω t ht
  rw [hω, clock, inv_mul_eq_div,Real.toNNReal_add hs (mul_nonneg hr.le ht),
    Real.toNNReal_mul hr.le]

private theorem rat_embedding : MeasurableEmbedding (fun X : Path => fun t : ℚ => X t) := by
  apply Measurable.measurableEmbedding (measurable_pi_iff.mpr fun _ =>
    ContinuousMap.measurable_eval _)
  intro X Y h
  exact DFunLike.coe_injective (Rat.denseRange_cast.equalizer X.continuous Y.continuous h)

theorem scaledPath_aemeasurable (h : IsBrownianReal W μ) (_hs : 0 ≤ s) (hr : 0 < r) :
    AEMeasurable (scaledPath W s r) μ := by
  apply rat_embedding.aemeasurable_comp_iff.mp
  apply aemeasurable_pi_iff.mpr
  intro t
  exact ((clock_brownian h s hr).toIsPreBrownianReal.aemeasurable (t:ℝ).toNNReal).congr
    ((scaledPath_clock h s hr).mono fun ω hω => (hω _).symm)

private def traces (X : Path) (t : ℝ≥0) := X t

private theorem meas_traces : Measurable traces :=
  measurable_pi_iff.mpr fun _ => ContinuousMap.measurable_eval _

private theorem traces_law {X : Ω → Path} (hm : AEMeasurable X μ)
    (h : IsPreBrownianReal (fun t ω => X ω t) μ) :
    IsProjectiveLimit (α := fun _ : ℝ≥0 => ℝ)
      ((μ.map X).map traces) BrownianReal.projectiveFamily := by
  intro I
  rw [Measure.map_map I.measurable_restrict meas_traces,
    AEMeasurable.map_map_of_aemeasurable (I.measurable_restrict.comp meas_traces).aemeasurable hm]
  exact (h.hasLaw I).map_eq

theorem scaledPath_map (h : IsBrownianReal W μ) (hs : 0 ≤ s) (hr : 0 < r) :
    μ.map (scaledPath W s r) = wiener := by
  have hm := scaledPath_aemeasurable h hs hr
  have hp : IsPreBrownianReal (fun t : ℝ≥0 => fun ω => scaledPath W s r ω t) μ := by
    apply (clock_brownian h s hr).toIsPreBrownianReal.congr
    intro t
    filter_upwards [scaledPath_clock h s hr] with ω hω
    rw [hω,Real.toNNReal_coe]
  have he := (traces_law hm hp).unique
    (traces_law (aemeasurable_id (μ := wiener)) wiener_brownian.toIsPreBrownianReal)
  rw [Measure.map_id] at he
  let g := fun (b : ℝ≥0 → ℝ) (q : ℚ) => b (q:ℝ).toNNReal - b 0
  have mg : Measurable g := measurable_pi_iff.mpr fun q =>
    (measurable_pi_apply _).sub (measurable_pi_apply _)
  have he' : g ∘ traces = (fun X : Path => fun t : ℚ => X t) ∘ shift 0 := by
    funext X q
    simp [g,traces,shift,Real.coe_toNNReal']
  have hx := congrArg (Measure.map g) he
  rw [Measure.map_map mg meas_traces, Measure.map_map mg meas_traces, he',
    ← Measure.map_map rat_embedding.measurable (stationary_shift 0).measurable,
    ← Measure.map_map rat_embedding.measurable (stationary_shift 0).measurable,
    (stationary_shift 0).map_eq] at hx
  have hfix : shift 0 ∘ scaledPath W s r =ᵐ[μ] scaledPath W s r := by
    filter_upwards [scaledPath_clock h s hr] with ω hω
    ext t
    have heq : (max t 0).toNNReal = t.toNNReal := by
      apply NNReal.eq
      simp [Real.coe_toNNReal']
    simp [Function.comp,shift,hω,clock,heq]
  rw [AEMeasurable.map_map_of_aemeasurable (stationary_shift 0).measurable.aemeasurable hm,
    Measure.map_congr hfix] at hx
  exact rat_embedding.map_injective hx

end OracleCount.Penalised.Local
