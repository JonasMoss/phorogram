module
public import GridCounts.GMomentMeans
import Mathlib.Tactic

/-! # Uniform mean brackets for the reflected pilot

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3).
One exceptional set of samples covers every center, every admissible
cutoff, every grid in the window and every price in the given range.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {G : ℕ → ℝ}
  {a R δ β₀ η : ℝ} {L : ℝ≥0}

/-- A deterministic slope tolerance, independent of the grid and window. -/
theorem uniform_window_means (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hg : SampleRegime cubeTime G) (ha : a < 7/11)
    (hG : ∀ᶠ n : ℕ in atTop, G n ≤ (n:ℝ)^a)
    (hR : 0 ≤ R) (hδ : 0 < δ) (hb : 0 ≤ β₀) (hη : 0 < η) :
    ∃ ρ > (0:ℝ), ∀ᶠ n in atTop,
      let T := cubeTime n
      let Λ := G n/T
      ∀ {x s : ℝ}, x ∈ Ioo (0:ℝ) 1 → δ ≤ |deriv f x| → √Λ*|s-deriv f x| ≤ ρ →
        WindowMeans f T Λ x R s β₀ η := by
  obtain ⟨ε,he,hm⟩ := tv_to_means hf hp hl hg ha hG hR hδ hb hη
  obtain ⟨ρ,hρ,ht⟩ := uniform_grid_tv hf hp hl hg hR hδ he
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hm,ht] with n hm' ht'
  intro T Λ x s hx hσ hs
  exact hm' hx hσ (ht' hx hs)

def ReflectedMeans (f : ℝ → ℝ) (b G : ℕ → ℝ) (ζ R δ β₀ : ℝ) : Prop :=
  ∀ η > (0:ℝ), ∀ᶠ n in atTop,
    ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧ (iidLaw (densLaw f) n).real bad ≤ 8/(n:ℝ) ∧
      ∀ X ∉ bad, ∀ {x : ℝ} {χ : ℝ → ℝ}, x ∈ Icc ζ (1-ζ) → LocalCutoff ζ x χ →
        δ ≤ |deriv f x| →
        WindowMeans f (cubeTime n) (G n/cubeTime n) x R (cutSlope χ (b n) x X) β₀ η

/-- Equation (5.3) with the fifth-root pilot on both polynomial grid ranges. -/
theorem reflected_means {b : ℕ → ℝ} {ζ : ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hg : SampleRegime cubeTime G) (ha : a < 7/11)
    (hG : ∀ᶠ n : ℕ in atTop, G n ≤ (n:ℝ)^a)
    (hb : FifthRange b) (hz : 0 < ζ) (hR : 0 ≤ R) (hδ : 0 < δ) (hβ : 0 ≤ β₀) :
    ReflectedMeans f b G ζ R δ β₀ := by
  have htv := reflected_grid_tv hf hp hl hb hg (by linarith : a ≤ 2/3) hG hz hR hδ
  intro η hη
  obtain ⟨ε,he,hm⟩ := tv_to_means hf hp hl hg ha hG hR hδ hβ hη
  filter_upwards [hm,htv ε he] with n hm' ht
  obtain ⟨bad,hme,hprob,hgood⟩ := ht
  refine ⟨bad,hme,hprob,?_⟩
  intro X hX x χ hx hc hσ
  exact hm' ⟨hz.trans_le hx.1,hx.2.trans_lt (sub_lt_self _ hz)⟩ hσ (hgood X hX hx hc)

end OracleCount.GridCone
