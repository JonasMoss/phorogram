module

public import TameBins.GapLastMain
public import TameBins.NormalAudit
public import TameBins.TameGap
import Mathlib.Tactic

/-!
# The gap law for definable densities, and two borderline densities

* `gapLaw_tame`: the gap law for every density that is definable in an o-minimal structure whose
  definable functions are analytic off finitely many points.
* `logSq_smallGap`, `logPole_smallGap`: the tail and the pole `1/(x log² x)`. Here `√|f'|` is not
  integrable at the critical end, so `Agree.gapLaw_root` says nothing.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
@[expose] public section
namespace TameBins
open Gap (HasGapLaw)

variable {f : ℝ → ℝ} {D : Set ℝ}

/-- **Without flat intervals the gap is of smaller order than `√n`.** -/
theorem smallGap_all (hf : Shape f) (hg : GapEnds f) (hD : IsDomain f D)
    (h0 : Flats f fun k : Fin 0 => k.elim0) : SmallGap f D := by
  obtain ⟨v, -, h⟩ := Last.gapLaw
  exact smallGap_of_law (h f D hf hg hD) h0

/-- **The gap law for definable densities.** One `v` serves all structures and all densities.
Without flat intervals the gap is of smaller order than `√n`, also in mean square. -/
theorem gapLaw_tame.{u, w} : ∃ v : ℝ≥0, 0 < v ∧
    ∀ (L : FirstOrder.Language.{u, w}) [L.Structure ℝ], OMinimal L →
      (∀ g, DefinableFun L g → {x | ¬AnalyticAt ℝ g x}.Finite) →
      ∀ f D, DefinableFun L f → Density f → IsDomain f D → HasGapLaw v f D ∧
        (Flats f (fun k : Fin 0 => k.elim0) → SmallGap f D ∧
          Tendsto (fun n : ℕ =>
            (∫ X, ((greatest f D X : ℝ) - least f D X) ^ 2 ∂samples f n) / n) atTop (𝓝 0)) := by
  obtain ⟨v, hv, h⟩ := Last.gapLaw
  refine ⟨v, hv, fun L _ hL hA f D hd hf hD => ?_⟩
  have h1 : HasGapLaw v f D := h f D (tame_shape L hL f hd hf) (tame_gapEnds L hL hA f hd hf) hD
  exact ⟨h1, fun h0 => ⟨smallGap_of_law h1 h0, (smallGap_of_law h1 h0).second_moment⟩⟩

/-- **The tail `1/(x log² x)`** on `x > e`. -/
theorem logSq_smallGap (hD : IsDomain logSq D) : SmallGap logSq D :=
  smallGap_all logSq_inClass.1 logSq_inClass.2.2.1 hD logSq_flats

/-- **The pole `1/(x log² x)`** on `(0, 1/e)`. -/
theorem logPole_smallGap (hD : IsDomain logPole D) : SmallGap logPole D :=
  smallGap_all logPole_inClass.1 logPole_inClass.2.2.1 hD logPole_flats

end TameBins
