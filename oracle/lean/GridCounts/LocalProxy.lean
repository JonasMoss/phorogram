module
public import GridCounts.LocalIdeal
public import GridCounts.LocalSpliceLaw
import Mathlib.Tactic

/-! # From a spliced score comparison to the joint law

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Test with the
indicator of each event in the two records and scores. The splice
preserves the original law and leaves both window records unchanged.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem local_proxy {P : Measure ℝ} [IsProbabilityMeasure P] {n : ℕ} {A B : Set ℝ}
    {S L : (Fin n → ℝ) → ScorePair} {e : ℝ} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hp : P.real (A ∪ B) < 1) (hs : Measurable S) (hl : Measurable L)
    (h : ∀ H : (Fin n → ℝ) → ScorePair → ℝ, Measurable (Function.uncurry H) →
      (∀ X s, H X s ∈ Icc (0:ℝ) 1) →
      |(∫ z, H z.1 (S (splice (A ∪ B) z.1 z.2))
          ∂(iidLaw P n).prod (iidLaw (outsideLaw P (A ∪ B)) n)) -
        ∫ z, H z.1 (L z.2) ∂(iidLaw P n).prod (iidLaw (outsideLaw P (A ∪ B)) n)| ≤ e) :
    jointGap P n A B S ((iidLaw (outsideLaw P (A ∪ B)) n).map L) e := by
  intro E he
  have := outside_probability P (ha.union hb) hp
  have hw := measurable_windowPair (n := n) ha hb
  have hm := splice_preserving P (ha.union hb) hp n
  let H := fun (X : Fin n → ℝ) (s : ScorePair) => E.indicator
    (1 : LocalPair × ScorePair → ℝ) (windowPair A B X,s)
  have hH : Measurable (Function.uncurry H) :=
    (measurable_const.indicator he).comp ((hw.comp measurable_fst).prodMk measurable_snd)
  have h1 := h H hH (fun X s => by
    by_cases hh : (windowPair A B X,s) ∈ E <;> simp [H,hh])
  change |(iidLaw P n).real ((fun X => (windowPair A B X,S X)) ⁻¹' E) - _| ≤ e
  rw [← hm.measureReal_preimage (he.preimage (hw.prodMk hs)).nullMeasurableSet,
    Measure.map_prod_map _ _ hw hl, map_measureReal_apply (hw.prodMap hl) he,
    ← integral_indicator_one ((he.preimage (hw.prodMk hs)).preimage hm.measurable),
    ← integral_indicator_one (he.preimage (hw.prodMap hl))]
  refine le_of_eq_of_le ?_ h1
  congr 2
  apply integral_congr_ae
  obtain ⟨F,_,hf⟩ := localRecord_pair_factor ha hb
  filter_upwards [splice_record P (ha.union hb) hp n] with z hz
  have hpair : windowPair A B (splice (A ∪ B) z.1 z.2) = windowPair A B z.1 := by
    unfold windowPair
    rw [← hf,← hf,hz]
  change H (splice (A ∪ B) z.1 z.2) _ = H z.1 _
  unfold H
  rw [hpair]

end OracleCount.GridCone
