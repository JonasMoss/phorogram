module
public import Count.Mixture
import Mathlib.Tactic

/-! # A shift of the two window scores

For oracle/notes/ratio-one-general.md, §4, Lemma 4. A shift v is
available with mass m if the score and its translate share a
subdistribution of that mass. The two weights select it.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

abbrev ScorePair := ℝ × ℝ

def HasSlide (Q : Measure ℝ) (Y : ℝ → ScorePair) (m : ℝ) (v : ScorePair) : Prop :=
  ∃ w w' : ℝ → ℝ, Measurable w ∧ (∀ t, w t ∈ Icc (0:ℝ) 1) ∧ (∫ t, w t ∂Q) = m ∧
    Measurable w' ∧ (∀ t, w' t ∈ Icc (0:ℝ) 1) ∧ (∫ t, w' t ∂Q) = m ∧
    ∀ H : ScorePair → ℝ, Measurable H → (∀ s, H s ∈ Icc (0:ℝ) 1) →
      (∫ t, w t * H (Y t) ∂Q) = ∫ t, w' t * H (Y t + v) ∂Q

def ScoreSlides (Q : Measure ℝ) (Y : ℝ → ScorePair) (m d : ℝ) : Prop :=
  ∀ h : ℝ, |h| ≤ d → HasSlide Q Y m (h,0) ∧ HasSlide Q Y m (0,h)

end OracleCount.GridCone
