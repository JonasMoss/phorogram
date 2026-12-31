module
public import GridCounts.PriceWeighted
import Mathlib.Tactic

/-! # Centered counts at zero price

For oracle/notes/ratio-one-general.md §5, the proof of Theorem 1.
Specialize the time-normalized signed-price estimate to zero price.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {G b : ℕ → ℝ}
  {R D C A η ε ζ₀ : ℝ}

/-- Step 4 at zero price. Both slope rules use the same experiment, for
any number of separated windows up to T, including no windows. -/
theorem ratio_weighted_lln (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u) (hg : LLNGrid G)
    (hb : Tendsto b atTop (𝓝[>] 0))
    (hlog : Tendsto (fun n => b n * log (n:ℝ)) atTop (𝓝 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/log (n:ℝ)) atTop atTop)
    (hR : 0 < R) (hD : 0 ≤ D) (hη : 0 < η) (hε : 0 < ε) (hζ₀ : 0 < ζ₀) :
    ∃ ζ ∈ Ioc 0 ζ₀, ∃ C > (0:ℝ), ∃ A > (0:ℝ), ∀ᶠ n in atTop,
      ∀ {ι : Type} [Fintype ι] (w : ι → CountWindow (cubeTime n) (G n/cubeTime n) R),
      (Fintype.card ι : ℝ) ≤ cubeTime n →
      (∀ i j, i ≠ j → 1/cubeTime n ≤ |(w i).x-(w j).x|) →
      (∀ i, (w i).x ∈ Icc ζ (1-ζ)) →
      Nonempty (CountExperiment f n C A w) ∧
      ∀ (a : CountExperiment f n C A w),
        (∀ s : ι → ℝ, (∀ i, |s i| ≤ D) →
          a.law.real {z | η * cubeTime n <
            |∑ i, a.fluctuation (fun j _ => s j) (fun _ => 0) i z|} ≤ ε) ∧
        (∀ χ : ι → ℝ → ℝ, (∀ i, LocalCutoff ζ (w i).x (χ i)) →
          a.law.real {z | η * cubeTime n <
            |∑ i, a.fluctuation (fun j => cutSlope (χ j) (b n) (w j).x) (fun _ => 0) i z|} ≤ ε) := by
  obtain ⟨ζ,hz,C,hC,A,hA,h⟩ := price_weighted_lln hf hp hg hb hlog hnb hR hD
    (le_refl 0) hη hε hζ₀
  refine ⟨ζ,hz,C,hC,A,hA,?_⟩
  filter_upwards [h] with n hn
  intro ι _ w hc hsep hx
  obtain ⟨ha,hr⟩ := hn w hc hsep hx
  exact ⟨ha,fun a => hr a (fun _ => 0) (fun _ => by simp)⟩

end OracleCount.GridCone
