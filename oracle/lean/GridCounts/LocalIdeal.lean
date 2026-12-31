module
public import GridCounts.LocalIdealGap
import Mathlib.Tactic

/-! # Replacing a proxy by the actual score marginal

For oracle/notes/ratio-one-general.md, §4, Lemma 4. The estimate
for the proxy is used twice, once for the joint law and once for
the marginal. Poissonizing the window records costs their mass.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

section Product

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {e : ℝ}

theorem local_prod_right {P : Measure α} [IsProbabilityMeasure P]
    {Q Q' : Measure β} [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    (h : ∀ D : Set β, MeasurableSet D → |Q.real D - Q'.real D| ≤ e)
    {E : Set (α × β)} (he : MeasurableSet E) :
    |(P.prod Q).real E - (P.prod Q').real E| ≤ e := by
  have hi (L : Measure β) [IsProbabilityMeasure L] :
      Integrable (E.indicator (1 : α × β → ℝ)) (P.prod L) :=
    (integrable_const _).indicator he
  rw [← integral_indicator_one he,← integral_indicator_one he,
    integral_prod _ (hi Q),integral_prod _ (hi Q'),
    ← integral_sub (hi Q).integral_prod_left (hi Q').integral_prod_left,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := e) (ae_of_all _ fun x => ?_)).trans_eq
    (by rw [probReal_univ,mul_one])
  have hs := he.preimage ((measurable_const (a := x)).prodMk measurable_id)
  rw [Real.norm_eq_abs]
  have hu := h _ hs
  rw [← integral_indicator_one hs,← integral_indicator_one hs] at hu
  exact hu

theorem local_prod_left {P P' : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Q : Measure β} [IsProbabilityMeasure Q]
    (h : ∀ D : Set α, MeasurableSet D → |P.real D - P'.real D| ≤ e)
    {E : Set (α × β)} (he : MeasurableSet E) :
    |(P.prod Q).real E - (P'.prod Q).real E| ≤ e := by
  rw [← Measure.prod_swap,← Measure.prod_swap (μ := Q) (ν := P'),
    map_measureReal_apply measurable_swap he,map_measureReal_apply measurable_swap he]
  exact local_prod_right h (he.preimage measurable_swap)

end Product

theorem local_ideal {P : Measure ℝ} [IsProbabilityMeasure P] {n : ℕ} {A B : Set ℝ}
    {S : (Fin n → ℝ) → ScorePair} {L : Measure ScorePair} [IsProbabilityMeasure L] {e : ℝ}
    (hn : 0 < n) (ha : MeasurableSet A) (hb : MeasurableSet B) (hd : Disjoint A B)
    (hs : Measurable S) (h : jointGap P n A B S L e)
    {E : Set (LocalPair × ScorePair)} (he : MeasurableSet E) :
    |(iidLaw P n).real {X | (windowPair A B X,S X) ∈ E} -
      ((poissonPair P n A B).prod ((iidLaw P n).map S)).real E| ≤ 2*e + P.real (A ∪ B) := by
  let W := (iidLaw P n).map (windowPair A B)
  let M := (iidLaw P n).map S
  have hm := measurable_windowPair (n := n) ha hb
  have : IsProbabilityMeasure W :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have := poissonPair_prob P n ha hb
  have hw (D : Set LocalPair) (hD : MeasurableSet D) :
      |W.real D - (poissonPair P n A B).real D| ≤ P.real (A ∪ B) := by
    unfold W
    rw [map_measureReal_apply hm hD]
    exact local_pair_tv P hn ha hb hd hD
  rw [two_mul]
  refine (abs_sub_le _ ((W.prod M).real E) _).trans
    (add_le_add ?_ (local_prod_left hw he))
  refine (abs_sub_le _ ((W.prod L).real E) _).trans (add_le_add (h E he) ?_)
  rw [abs_sub_comm]
  exact local_prod_right (fun _ hD => h.marginal ha hb hs hD) he

end OracleCount.GridCone
