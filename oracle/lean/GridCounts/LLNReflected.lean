module
public import GridCounts.LLNFlags
import Mathlib.Tactic

/-! # Good and bad windows for a reflected pilot

For oracle/notes/ratio-one-general.md §5, Step 4. Keep the rare global
slope failure separate. On its complement the sample slope bound holds
even in flagged windows, so the sample count estimate applies there.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

theorem lln_reflected_flags {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    {G b : ℕ → ℝ} {L : ℝ≥0} {ζ R C β₀ : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hg : LLNGrid G) (hb : FifthRange b) (hz : 0 < ζ) (hR : 0 < R)
    (hC : 0 < C) (A : ℝ) (hβ : 0 ≤ β₀) :
    ∃ D ≥ (0:ℝ), ∃ M ≥ (0:ℝ), ∃ H > (0:ℝ),
      ∀ δ τ : ℝ, 0 < δ → 0 < τ → ∀ᶠ n in atTop,
      ∃ U, MeasurableSet U ∧ (iidLaw (densLaw f) n).real U ≤ 8/(n:ℝ) ∧
      ∀ {ι : Type} [Fintype ι] {w : ι → CountWindow (cubeTime n) (G n/cubeTime n) R}
        (a : CountExperiment f n C A w), (∀ i, (w i).x ∈ Icc ζ (1-ζ)) →
        (∀ i, ζ ≤ (w i).l) → (∀ i, (w i).r ≤ 1-ζ) →
        ∃ E : ι → Set ((Fin n → ℝ) × (∀ j, (w j).Path)), (∀ i, MeasurableSet (E i)) ∧
          (∀ i, a.law.real (E i) ≤ δ) ∧ ∀ i z, z.1 ∉ U →
          ∀ χ, LocalCutoff ζ (w i).x χ →
          let T := cubeTime n
          let K := stepBudget n T (G n) (w i).l (w i).l (w i).r D β₀ z.1
          let u := log (n:ℝ)/T
          let g := kernelPilot (b n) z.1
          let q := stepLine f (w i).x (cutSlope χ (b n) (w i).x z.1)
          BoundedSlope (w i).l (w i).r D g ∧ (z ∉ E i →
            (G n/T)*(H*K*stepRate (G n/T) 1 u (stepOmega M n)) ≤ τ ∧
            StepWindow n T (G n) (w i).l (w i).l (w i).r β₀ H K u (stepOmega M n)
              (leftCDF z.1) (stepGaussian f T (z.2 i)) g q) := by
  obtain ⟨D,hD,M,hM,hpilot⟩ := step_pilot_slopes hf (fun x hx => (hp x hx).le) hl hb hz hR
  obtain ⟨H,hH,hflags⟩ := lln_price_flags hf hp hg hR hC A hD hβ
    (.of_forall (stepOmega_nonneg hM)) (hg.omega_limit hM)
  refine ⟨D,hD,M,hM,H,hH,?_⟩
  intro δ τ hδ hτ
  filter_upwards [hpilot,hflags δ τ hδ hτ] with n hU he
  obtain ⟨_,U,hu,hμ,hs⟩ := hU
  refine ⟨U,hu,hμ,?_⟩
  intro ι _ w a hx hl' hr
  obtain ⟨E,hm,hpE,hE⟩ := he a
  refine ⟨E,hm,hpE,?_⟩
  intro i z hz' χ hχ
  obtain ⟨hg',hq,hd⟩ := hs z.1 hz' (hx i) hχ (hl' i)
    ((w i).grid.length_bound (w i).pos).1.le (hr i) (w i).grid.lower (w i).grid.upper
  exact ⟨hg',fun hv => ⟨(hE i z hv).1,(hE i z hv).2 hg' hq hd⟩⟩

end OracleCount.GridCone
