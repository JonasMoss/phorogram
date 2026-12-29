module

public import FixedBin.Basic
public import Penalised.EmpiricalKMT
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf
import Mathlib.Tactic

/-! # Even odds for the two Gaussian center scores

See oracle/note/fixed-bin/README.md, “Why every optimum can win” and “An explicit
degree-six density”. The two scores here use the *same* Brownian bridge.
The variance formula isolates a strictly positive contribution from the
interval between the cuts in the population CDF clock. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open TauCeti.Probability

noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

def centerDiff (W : ℝ≥0 → ℝ) : ℝ :=
  (-P (2*first-1)/2) * Penalised.bridgeAt W (F first) -
  (-P (2*second-1)/2) * Penalised.bridgeAt W (F second)

theorem center_times : 0 < F first ∧ F first < F second ∧ F second < 1 := by
  have hf : F first = 7/16 := by norm_num [F,first,V,P]
  have hs : F second = 11/20 - 3 * Real.sqrt 11 / 160 := by
    unfold F second V P c d
    ring
  rw [hf, hs]
  have h : Real.sqrt 11 ≤ 4 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  constructor
  · norm_num
  constructor <;> linarith [Real.sqrt_nonneg 11]

section Bridge
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ≥0 → Ω → ℝ}

private def scaled (W : ℝ≥0 → Ω → ℝ) (a A : ℝ) : Ω → ℝ :=
  fun ω => A * (W a.toNNReal ω - a * W 1 ω)

omit [IsProbabilityMeasure μ] in
private lemma scaled_mem (hw : IsPreBrownianReal W μ) (a A : ℝ) : MemLp (scaled W a A) 2 μ :=
  (((hw.isGaussianProcess.hasGaussianLaw_eval a.toNNReal).memLp_two.sub
    ((hw.isGaussianProcess.hasGaussianLaw_eval 1).memLp_two.const_mul a))).const_mul A

omit [IsProbabilityMeasure μ] in
private lemma scaled_mean (hw : IsPreBrownianReal W μ) (a A : ℝ) :
    ∫ ω, scaled W a A ω ∂μ = 0 := by
  unfold scaled
  rw [integral_const_mul, integral_sub (hw.integrable_eval _) ((hw.integrable_eval 1).const_mul a),
    integral_const_mul, hw.integral_eval, hw.integral_eval]
  ring

private lemma scaled_cov (hw : IsPreBrownianReal W μ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) (A B : ℝ) :
    cov[scaled W a A, scaled W b B; μ] = A*B*a*(1-b) := by
  have h (u : ℝ≥0) := (hw.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  unfold scaled
  rw [covariance_const_mul_left, covariance_const_mul_right]
  change A * (B * cov[W a.toNNReal - (fun ω => a * W 1 ω),
    W b.toNNReal - (fun ω => b * W 1 ω); μ]) = _
  rw [covariance_sub_sub (h _) ((h 1).const_mul a) (h _) ((h 1).const_mul b)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, hw.covariance_eval,
    NNReal.coe_min, NNReal.coe_one, Real.coe_toNNReal _ ha, Real.coe_toNNReal _ (ha.trans hab),
    min_eq_left hab, min_eq_left (hab.trans hb), min_eq_right hb, min_self]
  ring

private lemma bridge_law (hw : IsPreBrownianReal W μ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) (A B : ℝ) :
    HasLaw (scaled W a A - scaled W b B)
      (gaussianReal 0 (a*(1-b)*(A-B)^2 + A^2*a*(b-a) + B^2*(b-a)*(1-b)).toNNReal) μ := by
  have hg : IsGaussianProcess (fun _ : Unit => scaled W a A - scaled W b B) μ := by
    apply hw.isGaussianProcess.of_isGaussianProcess
    intro _
    exact ⟨{a.toNNReal,b.toNNReal,1},
      { toFun x := A * (x ⟨a.toNNReal,by simp⟩ - a * x ⟨1,by simp⟩) -
          B * (x ⟨b.toNNReal,by simp⟩ - b * x ⟨1,by simp⟩)
        map_add' := by intros; simp; ring
        map_smul' := by intros; simp; ring }, fun _ => rfl⟩
  have hg' : HasGaussianLaw (scaled W a A - scaled W b B) μ := hg.hasGaussianLaw_eval ()
  have h₁ := scaled_mem hw a A
  have h₂ := scaled_mem hw b B
  refine ⟨hg'.aemeasurable, ?_⟩
  rw [hg'.map_eq_gaussianReal, integral_sub' (h₁.integrable (by norm_num))
      (h₂.integrable (by norm_num)), scaled_mean hw, scaled_mean hw, sub_zero,
    ← covariance_self hg'.aemeasurable, covariance_sub_sub h₁ h₂ h₁ h₂,
    covariance_comm (scaled W b B) (scaled W a A),
    scaled_cov hw ha le_rfl (hab.trans hb), scaled_cov hw ha hab hb,
    scaled_cov hw (ha.trans hab) le_rfl hb]
  congr 2
  ring

end Bridge

/-- The center score difference has one fixed, nondegenerate Gaussian law on
every space used in the KMT coupling. -/
theorem center_law :
    ∃ v : ℝ≥0, 0 < v ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {W : ℝ≥0 → Ω → ℝ}, IsBrownianReal W μ →
      HasLaw (fun ω => centerDiff (fun t => W t ω)) (gaussianReal 0 v) μ := by
  let a := F first
  let b := F second
  let A := -P (2*first-1)/2
  let B := -P (2*second-1)/2
  obtain ⟨ha, hab, hb⟩ : 0 < a ∧ a < b ∧ b < 1 := center_times
  refine ⟨(a*(1-b)*(A-B)^2 + A^2*a*(b-a) + B^2*(b-a)*(1-b)).toNNReal, ?_, ?_⟩
  · have hs : 0 < A^2 := by norm_num [A, P, first]
    have ht : 0 < b-a := sub_pos.mpr hab
    have hu : 0 < 1-b := sub_pos.mpr hb
    exact Real.toNNReal_pos.mpr (add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (by positivity) (by positivity)) (by positivity))
  · intro Ω _ μ _ W hw
    exact bridge_law hw.toIsPreBrownianReal ha.le hab.le hb.le A B

/-- Both signs have probability at least one half minus ε, even after
discarding a fixed interval around the origin. -/
theorem center_odds {ε : ℝ} (he : 0 < ε) :
    ∃ z > (0 : ℝ), ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {W : ℝ≥0 → Ω → ℝ}, IsBrownianReal W μ →
      1/2 - ε ≤ μ.real {ω | z < centerDiff (fun t => W t ω)} ∧
      1/2 - ε ≤ μ.real {ω | centerDiff (fun t => W t ω) < -z} := by
  obtain ⟨v, hv, hlaw⟩ := center_law
  have hc := (hasDerivAt_cdf_gaussianReal 0 hv.ne' 0).continuousAt
  have hm : ProbabilityTheory.cdf (gaussianReal 0 v) 0 < 1/2 + ε := by
    rw [cdf_gaussianReal_self 0 hv.ne']
    linarith
  obtain ⟨z,hz,hsmall⟩ := ((show ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z from self_mem_nhdsWithin).and
    ((hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const hm)).exists
  have htail : 1/2 - ε ≤ (gaussianReal 0 v).real (Ioi z) := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf]
    linarith
  refine ⟨z,hz,?_⟩
  intro Ω _ μ _ W hw
  have h := hlaw hw
  have hn := gaussianReal_neg h
  rw [neg_zero] at hn
  constructor
  · exact (h.measureReal_eq (p := fun x => z < x) measurableSet_Ioi).symm ▸ htail
  · simp only [show ∀ x : ℝ, x < -z ↔ z < -x from fun _ => lt_neg]
    exact (hn.measureReal_eq (p := fun x => z < x) measurableSet_Ioi).symm ▸ htail

end OracleCount.FixedBin
