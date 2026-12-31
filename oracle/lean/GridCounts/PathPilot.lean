module
public import GridCounts.PathStrong
public import GridCounts.LocalSingleFixed
public import KernelSlope.UniformDensity
import Mathlib.Tactic

/-! # The path coupling and the slope in the same experiment

For oracle/notes/ratio-one-general.md, §4, (4.1). Use one path kernel
per interval for every deterministic slope and every admissible cutoff.
Only the coupling with the independent pair can depend on the slope.
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open GeneralPilot
open KernelSlope

/-- Agreement with an independent Gaussian path and a copy of the true slope. -/
def WindowAgreement (f : ℝ → ℝ) (n : ℕ) (l r ε : ℝ)
    (J : Measure (LocalPoints × WindowPath l r)) [IsProbabilityMeasure J]
    (S : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ L : Measure ((WindowPath l r × ℝ) × (WindowPath l r × ℝ)), IsProbabilityMeasure L ∧
    L.map Prod.fst = (J.condKernel ∥ₖ (Kernel.id : Kernel ℝ ℝ)) ∘ₘ
      ((iidLaw (densLaw f) n).map (fun X => (localRecord (Ico l r) (draw n X),S X))) ∧
    L.map Prod.snd = J.snd.prod ((iidLaw (densLaw f) n).map S) ∧
    L.real {z | z.1 ≠ z.2} ≤ ε

/-- Strong approximation and (4.1) for both choices of slope. -/
def PilotWindow (f : ℝ → ℝ) (n : ℕ) (l r C ε ζ b x : ℝ) : Prop :=
  ∃ (J : Measure (LocalPoints × WindowPath l r)) (_ : IsProbabilityMeasure J),
    StrongWindow f n l r C ε ε J ∧
    (∀ s : ℝ, WindowAgreement f n l r ε J (fun _ => s)) ∧
    ∀ χ, LocalCutoff ζ x χ → WindowAgreement f n l r ε J (cutSlope χ b x)

theorem pilot_path_uniform {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝[>] 0))
    (htb : Tendsto (fun n => cubeTime n * b n) atTop atTop) :
    ∃ C > (0:ℝ), ∀ {ζ R ε : ℝ}, 0 < ζ → 0 ≤ R → 0 < ε → ∀ᶠ n in atTop,
      ∀ {x l r : ℝ}, x ∈ Icc ζ (1-ζ) → 0 ≤ l → l ≤ r → r ≤ 1 →
        x-R/cubeTime n ≤ l → r ≤ x+R/cubeTime n → PilotWindow f n l r C ε ζ (b n) x := by
  obtain ⟨C,hC,h⟩ := poisson_path_uniform (smooth_h1_density hf fun t ht => (hp t ht).le)
  refine ⟨C,hC,?_⟩
  intro ζ R ε hz hR he
  filter_upwards [h R ε he, fixed_single_window hf.continuousOn hR he,
    gaussian_single_window hf.continuousOn hp hb htb hz hR he] with n hn hd hg
  intro x l r hx hl hlr hr h1 h2
  have hw : ∀ t ∈ Ico l r, |x-t| ≤ R/cubeTime n :=
    fun _ ht => abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  obtain ⟨J,hJ,hj⟩ := hn hl hlr hr (by rw [mul_div_assoc]; linarith)
  refine ⟨J,hJ,hj,fun s => ?_,fun χ hχ => ?_⟩
  · exact (hd measurableSet_Ico hw s).disintegrate measurableSet_Ico measurable_const hj.record
  · exact (hg hx measurableSet_Ico hw hχ).disintegrate measurableSet_Ico
      (measurable_cutSlope hχ.meas _ _ _) hj.record

end OracleCount.GridCone
