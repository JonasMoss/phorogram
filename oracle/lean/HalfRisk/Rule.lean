module

public import HalfRisk.Knots
public import KernelCv.Half
public import KernelCv.Rule

/-! # One histogram rule with the sharp risk for every density in H¹[0,∞)

`half_cv_rule`: fit the histogram to the reflected, cross-validated kernel estimate, all from the
same sample. The rule does not depend on f, and n^{2/3} times its risk tends to `halfLimit f` for
every density in H¹[0,∞). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HalfRisk
open GeneralPilot LineRisk SharpRisk
open KernelCv hiding HalfH1 halfLaw HalfPilotRisk
variable {k f : ℝ → ℝ}

/-- The two definitions of the class agree. -/
theorem HalfH1.kernelCv (h : HalfH1 f) : KernelCv.HalfH1 f :=
  ⟨h.nonneg, h.ac, h.total, h.sq, h.deriv_sq⟩

/-- The two definitions of an accurate pilot agree. -/
theorem pilotRisk_of_kernelCv {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (h : KernelCv.HalfPilotRisk f g) : HalfPilotRisk f g := ⟨h.l2, h.int, h.lim⟩

/-- **One rule for every density in H¹[0,∞).** Let k be a symmetric kernel and τ n > 0 with
n^{2/3} τ n → 0. There are widths s n and histograms B n, functions of the sample only. The width
s n minimizes the cross-validation score, all bins lie in [0,∞), and on samples in [0,∞) B n
contains all observations and is within τ n of the best such fit to the estimate with that width.
For every density in H¹[0,∞), n^{2/3} times the risk of B n tends to `halfLimit f`, and the mean
excess over the oracle is o(n^{-2/3}). The value f(0) may be positive. -/
theorem half_cv_rule (hk : SymKernel k) {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ (s : ∀ n : ℕ, (Fin n → ℝ) → Fin (levels n)) (B : ∀ n : ℕ, (Fin n → ℝ) → Bins),
      (∀ n, CvSelect halfVol (reflected k) n (s n)) ∧
      (∀ n X, ∀ e ∈ B n X, 0 ≤ e.1) ∧
      (∀ n X, (∀ i, 0 ≤ X i) →
        HalfKnotFit (cvPilot (reflected k) n (s n) X) X univ (τ n) (B n X)) ∧
      ∀ f : ℝ → ℝ, HalfH1 f →
        (∀ n, Measurable fun X => halfLoss f X (B n X)) ∧
        (∀ᶠ n in atTop, Integrable (fun X => halfLoss f X (B n X)) (sampleLaw n (halfLaw f))) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, halfLoss f X (B n X) ∂sampleLaw n (halfLaw f))
          atTop (𝓝 (halfLimit f)) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
          ∫ X, (halfLoss f X (B n X) - halfOracle f X) ∂sampleLaw n (halfLaw f)) atTop (𝓝 0) := by
  obtain ⟨s, hs, hpilot⟩ := half_cv_exists hk
  let g (n : ℕ) (X : Fin n → ℝ) : ℝ → ℝ := cvPilot (reflected k) n (s n) X
  have hI (n : ℕ) (X : Fin n → ℝ) : Integrable (g n X) := by
    have hr (t : ℝ) : Integrable fun x => reflected k (width (s n X)) x t :=
      (scaled_integrable hk (width_pos _) t).add (scaled_integrable hk (width_pos _) (-t))
    exact (integrable_finsetSum _ fun i _ => hr (X i)).div_const _
  have hL (n : ℕ) (X : Fin n → ℝ) : MemLp (g n X) 2 volume :=
    linPilot_memLp (fun t => (scaled_memLp hk (width_pos _) t).add
      (scaled_memLp hk (width_pos _) (-t))) X
  have hsq (n : ℕ) (X : Fin n → ℝ) (x : ℝ) :
      cut (g n X) x ^ 2 = (Ici (0:ℝ)).indicator (fun x => g n X x ^ 2) x :=
    cut_comp (g n X) (u := fun y => y^2) (by simp) x
  choose B hB0 hB hm using fun n => exists_measurable_half (g := fun X => cut (g n X))
    (fun X => (hI n X).integrableOn.integrable_indicator measurableSet_Ici)
    (fun X => (cut_memLp ((hL n X).restrict _)).integrable_sq)
    (by
      simp only [hsq, integral_indicator measurableSet_Ici]
      exact (cvPilot_int_meas (μ := volume.restrict (Ici 0)) (reflected_joint hk) (hs n).meas).2)
    (fun l r => by
      simp only [cut, integral_indicator measurableSet_Ici]
      exact (cvPilot_int_meas (μ := (volume.restrict (Ico l r)).restrict (Ici 0))
        (reflected_joint hk) (hs n).meas).1) (hτ0 n)
  have hfit (n : ℕ) (X : Fin n → ℝ) (hX : ∀ i, 0 ≤ X i) :
      HalfKnotFit (g n X) X univ (τ n) (B n X) := by
    obtain ⟨h1, h2⟩ := hB n X hX
    refine ⟨h1, fun _ _ => ⟨mem_univ _, mem_univ _⟩, fun C hC _ => ?_⟩
    rw [halfLoss_eq _ h1, halfLoss_eq _ hC]
    exact h2 C hC
  refine ⟨s, B, hs, hB0, hfit, fun f h => ?_⟩
  have hm' (n : ℕ) : Measurable fun X => halfLoss f X (B n X) := by
    simp only [fun X => halfLoss_cut f X (hB0 n X)]
    exact hm n _ h.density.integrable h.density.sq
  refine ⟨hm', half_pilot_risk h (pilotRisk_of_kernelCv (hpilot f h.kernelCv))
    (fun n => (hτ0 n).le) hτ (fun n => ?_) fun n => (hm' n).aestronglyMeasurable⟩
  rw [halfLaw_eq]
  exact (sample_pos h n).mono fun X hX => hfit n X fun i => (hX i).le

end OracleCount.HalfRisk
