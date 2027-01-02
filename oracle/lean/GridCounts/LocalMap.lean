module
public import GridCounts.LocalIdeal
import Mathlib.Tactic

/-! # Transforming a score pair after the window comparison

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Measurable
transformations of the scores preserve the error bound when the
reference law uses their true marginal.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def idealGap (P : Measure ℝ) (n : ℕ) (A B : Set ℝ)
    (S : (Fin n → ℝ) → ScorePair) (e : ℝ) : Prop :=
  ∀ E : Set (LocalPair × ScorePair), MeasurableSet E →
    |(iidLaw P n).real {X | (windowPair A B X,S X) ∈ E} -
      ((poissonPair P n A B).prod ((iidLaw P n).map S)).real E| ≤ e

theorem idealGap.map {P : Measure ℝ} [IsProbabilityMeasure P] {n : ℕ} {A B : Set ℝ}
    {S : (Fin n → ℝ) → ScorePair} {e : ℝ}
    (h : idealGap P n A B S e) (hs : Measurable S) {g : ScorePair → ScorePair}
    (hg : Measurable g) : idealGap P n A B (g ∘ S) e := by
  intro E he
  have := (Measure.isProbabilityMeasure_map_iff (μ := iidLaw P n)
    hs.aemeasurable).mpr inferInstance
  have hm : Measurable (Prod.map (id : LocalPair → LocalPair) g) :=
    measurable_id.prodMap hg
  have hf := Measure.map_prod_map (poissonPair P n A B) ((iidLaw P n).map S)
    measurable_id hg
  rw [Measure.map_id, Measure.map_map hg hs] at hf
  rw [hf,map_measureReal_apply hm he]
  exact h _ (he.preimage hm)

end OracleCount.GridCone
