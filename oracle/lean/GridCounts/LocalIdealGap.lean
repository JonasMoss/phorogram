module
public import GridCounts.LocalPairTV
public import GridCounts.LocalSlide
import Mathlib.Tactic

/-! # A proxy for the score law

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Compare the
joint sample law with independent scores drawn from a proxy law.
Testing only the scores gives the same bound on their marginal.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def jointGap (P : Measure ℝ) (n : ℕ) (A B : Set ℝ)
    (S : (Fin n → ℝ) → ScorePair) (L : Measure ScorePair) (e : ℝ) : Prop :=
  ∀ E : Set (LocalPair × ScorePair), MeasurableSet E →
    |(iidLaw P n).real {X | (windowPair A B X,S X) ∈ E} -
      (((iidLaw P n).map (windowPair A B (n := n))).prod L).real E| ≤ e

theorem jointGap.marginal {P : Measure ℝ} [IsProbabilityMeasure P] {n : ℕ} {A B : Set ℝ}
    {S : (Fin n → ℝ) → ScorePair} {L : Measure ScorePair} [IsProbabilityMeasure L] {e : ℝ}
    (h : jointGap P n A B S L e) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hs : Measurable S) {D : Set ScorePair} (hd : MeasurableSet D) :
    |((iidLaw P n).map S).real D - L.real D| ≤ e := by
  have hm := measurable_windowPair (n := n) ha hb
  have hw := h (univ ×ˢ D) (MeasurableSet.univ.prod hd)
  rw [map_measureReal_apply hs hd]
  change |(iidLaw P n).real {X | S X ∈ D} - L.real D| ≤ e
  simpa only [Set.mem_prod,Set.mem_univ,true_and,measureReal_def,Measure.prod_prod,
    Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ,one_mul] using hw

end OracleCount.GridCone
