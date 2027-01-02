module
public import GridCounts.LocalRecordPair
public import GridCounts.LocalTV
import Mathlib.Tactic

/-! # Poisson approximation in two windows

For oracle/notes/ratio-one-general.md, §4, Lemma 4. The independent
Poisson configurations have the same intensities as the fixed sample.
Every measurable statistic of the two windows inherits the error bound.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

abbrev LocalPair := LocalPoints × LocalPoints

def windowPair (A B : Set ℝ) {n : ℕ} (X : Fin n → ℝ) : LocalPair :=
  (localRecord A (draw n X),localRecord B (draw n X))

def poissonPair (P : Measure ℝ) (n : ℕ) (A B : Set ℝ) : Measure LocalPair :=
  ((poissonSample P n).map (localRecord A)).prod ((poissonSample P n).map (localRecord B))

variable {P : Measure ℝ} [IsProbabilityMeasure P] {A B : Set ℝ} {n : ℕ}

theorem measurable_windowPair (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Measurable (windowPair A B (n := n)) :=
  ((measurable_localRecord ha).prodMk (measurable_localRecord hb)).comp (measurable_draw n)

theorem poissonPair_prob (P : Measure ℝ) [IsProbabilityMeasure P] (n : ℕ)
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    IsProbabilityMeasure (poissonPair P n A B) := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := poissonSample P n)
    (measurable_localRecord ha).aemeasurable).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := poissonSample P n)
    (measurable_localRecord hb).aemeasurable).mpr inferInstance
  unfold poissonPair
  infer_instance

theorem local_pair_tv (P : Measure ℝ) [IsProbabilityMeasure P] (hn : 0 < n)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hd : Disjoint A B)
    {E : Set LocalPair} (he : MeasurableSet E) :
    |(iidLaw P n).real (windowPair A B ⁻¹' E) - (poissonPair P n A B).real E| ≤ P.real (A ∪ B) := by
  obtain ⟨F,hm,hf⟩ := localRecord_pair_factor ha hb
  have h := local_tv (P := P) hn (ha.union hb) (he.preimage hm)
  have hw : localRecord (A ∪ B) ⁻¹' (F ⁻¹' E) =
      (fun w => (localRecord A w,localRecord B w)) ⁻¹' E := by
    ext w
    simp only [mem_preimage,hf]
  rw [hw] at h
  rw [poissonPair,← localRecord_pair_law P n ha hb hd,measureReal_def (μ :=
    (poissonSample P n).map (fun w => (localRecord A w,localRecord B w))),
    Measure.map_apply ((measurable_localRecord ha).prodMk (measurable_localRecord hb)) he]
  exact h

/-- The slope pair may be any deterministic vector. -/
theorem local_fixed_slopes (P : Measure ℝ) [IsProbabilityMeasure P] (hn : 0 < n)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hd : Disjoint A B) (s : ℝ × ℝ)
    {E : Set (LocalPair × (ℝ × ℝ))} (he : MeasurableSet E) :
    |(iidLaw P n).real {X | (windowPair A B X,s) ∈ E} -
      (poissonPair P n A B).real {w | (w,s) ∈ E}| ≤ P.real (A ∪ B) :=
  local_pair_tv P hn ha hb hd (he.preimage (measurable_id.prodMk (measurable_const (a := s))))

end OracleCount.GridCone
