module

public import PseudoRegular.PathSure
import Mathlib.Tactic

/-!
# Passing one-sided bounds in outer probability to bounds on limiting means

A quadratic envelope controls the error on the exceptional sets. The
argument uses a measurable hull, so the good event may quantify over all
curves simultaneously.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem pathSure_bad_integral {Y U : Ω → ℝ} {v z d : ℝ}
    (hy : Integrable Y P) (hu : Integrable (fun ω => U ω ^ 2) P)
    (hz : ∀ᵐ ω ∂P, Y ω ≤ U ω) (hv : z ≤ v) (hd : 0 < d)
    (hb : P.real {ω | ¬ Y ω ≤ v} ≤ d^2) :
    (∫ ω, Y ω ∂P) ≤ v + d * ((∫ ω, U ω ^ 2 ∂P) + z ^ 2 + 1) := by
  let S := toMeasurable P {ω | ¬ Y ω ≤ v}
  have hs : MeasurableSet S := measurableSet_toMeasurable _ _
  have hmeas : P.real S ≤ d^2 := by
    simpa only [S,measureReal_def,measure_toMeasurable] using hb
  have hb' : ∀ᵐ ω ∂P, Y ω ≤ v + d * (U ω ^ 2 + z^2) + S.indicator (fun _ => d⁻¹) ω := by
    filter_upwards [hz] with ω hω
    by_cases h : ω ∈ S
    · rw [indicator_of_mem h]
      have h1 := sq_nonneg (d * U ω - 1/2)
      have h2 := sq_nonneg (d * z + 1/2)
      have h3 : U ω - z ≤ d * (U ω^2 + z^2) + d⁻¹ := by
        apply le_of_mul_le_mul_left _ hd
        rw [mul_add,mul_inv_cancel₀ hd.ne']
        nlinarith only [h1,h2]
      linarith
    rw [indicator_of_notMem h,add_zero]
    have hp : Y ω ≤ v := not_not.mp fun he => h (subset_toMeasurable P _ he)
    exact hp.trans (le_add_of_nonneg_right (by positivity))
  have hv' : Integrable (fun _ : Ω => v) P := integrable_const _
  have h2 : Integrable (fun ω => U ω ^ 2 + z^2) P := hu.add (integrable_const _)
  have h3 : Integrable (S.indicator (fun _ => d⁻¹)) P := (integrable_const _).indicator hs
  have hf : Integrable (fun x => v + d * (U x ^ 2 + z ^ 2)) P := hv'.add (h2.const_mul d)
  refine (integral_mono_ae hy (hf.add h3) hb').trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hf h3,integral_add hv' (h2.const_mul d),
    integral_const_mul,integral_add hu (integrable_const _),integral_indicator hs,
    setIntegral_const,smul_eq_mul,integral_const,integral_const,probReal_univ,one_smul,one_smul]
  have h4 : P.real S * d⁻¹ ≤ d := by rw [← div_eq_mul_inv,div_le_iff₀ hd,← sq]; exact hmeas
  linarith

/-- A uniform second-moment bound for a one-sided envelope suffices to
pass a high-probability comparison along multiples to the limiting means. -/
theorem PathSure.integral_limit_le {Y U : ℕ → Ω → ℝ} {v : ℕ → ℝ} {y z M : ℝ}
    (hq : PathSure P (fun K ω => Y K ω ≤ v K))
    (hy : ∀ K, Integrable (Y K) P)
    (hu : ∀ᶠ K in atTop, Integrable (fun ω => U K ω ^ 2) P ∧
      (∫ ω, U K ω ^ 2 ∂P) ≤ M)
    (henv : ∀ᶠ K in atTop, ∀ᵐ ω ∂P, Y K ω ≤ U K ω)
    (hv : ∀ᶠ K in atTop, z ≤ v K)
    (hmean : Tendsto (fun K => ∫ ω, Y K ω ∂P) atTop (𝓝 y))
    (hz : Tendsto v atTop (𝓝 z)) : y ≤ z := by
  suffices ha : ∀ d : ℝ, 0 < d → y ≤ z + d * (M + z^2 + 1) by
    have ht : Tendsto (fun d : ℝ => z + d * (M + z^2 + 1)) (𝓝[>] 0) (𝓝 z) := by
      simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).mul_const (M + z^2 + 1)).const_add z
    exact ge_of_tendsto ht (mem_of_superset self_mem_nhdsWithin fun _ h => ha _ h)
  intro d hd
  obtain ⟨D,hD,hb⟩ := hq (d^2) (by positivity)
  have hmul : Tendsto (fun k : ℕ => k*D) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hD) tendsto_id
  refine le_of_tendsto_of_tendsto (hmean.comp hmul)
    ((hz.add_const (d * (M + z^2 + 1))).comp hmul) ?_
  filter_upwards [hmul.eventually hu,hmul.eventually henv,
    hmul.eventually hv,hmul.eventually hb] with k h1 h2 h3 h4
  refine (pathSure_bad_integral (hy _) h1.1 h2 h3 hd (h4 (dvd_mul_left _ _))).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h1.2 le_rfl) le_rfl) hd.le)

end OracleCount.PseudoRegular
