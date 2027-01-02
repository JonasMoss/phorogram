module
public import GridCounts.StableSideBridge
public import GridCounts.StableSideSum
public import GridCounts.ConeSampleSites
import Mathlib.Tactic

/-! # A lattice point close to a given chord

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Condition on the previous trace and the next increment. The
endpoint singularities in the bridge density are summable even
when the height tolerance is much smaller than a typical step.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {t u B a l b c : ℝ}

def sideContact (u s h : ℝ) (W : ℝ → ℝ) (b c : ℝ) : Prop :=
  c-b ≤ s ∧ ∃ z ∈ latticeSites 0 u ∩ Icc (b+u) (c-u),
    |W z - splitChord W z b c| ≤ h

theorem measurableSet_sideContact (hu : 0 < u) (s h b c : ℝ) :
    MeasurableSet {W : ℝ → ℝ | sideContact u s h W b c} := by
  unfold sideContact
  rw [ofPred_and,ofPred_exists]
  simp_rw [← exists_prop,ofPred_exists]
  refine (MeasurableSet.const _).inter (MeasurableSet.biUnion
    (sampleSites_finite 0 (b+u) (c-u) hu).countable ?_)
  intro z _
  unfold splitChord
  exact measurableSet_le (by fun_prop) measurable_const

theorem side_contact_bound (ht : 0 < t) (hu : 0 < u) (hut : u*t^5 = 1)
    (ha : 0 < a) (hB : 0 < B) (hl : l ≤ b) (hbc : b < c)
    (E : Set ((ℝ → ℝ) × ℝ)) (hE : MeasurableSet E) :
    lineLaw.real {p | (slopeTrace l b p, linePath p c - linePath p b) ∈ E ∧
      sideContact u (B/t^2) (a/(8*√B)/t^4) (linePath p) b c} ≤
    lineLaw.real {p | (slopeTrace l b p, linePath p c - linePath p b) ∈ E} * a := by
  by_cases hw : c-b ≤ B/t^2
  · let I := (sampleSites_finite 0 (b+u) (c-u) hu).toFinset
    let G := {p | (slopeTrace l b p, linePath p c - linePath p b) ∈ E}
    let A := a/(8*√B)
    let F (z : ℝ) := {p | p ∈ G ∧ |linePath p z - splitChord (linePath p) z b c| ≤ A/t^4}
    have hI {z} (hz : z ∈ I) := (sampleSites_finite 0 (b+u) (c-u) hu).mem_toFinset.mp hz
    have hi (z) (hz : z ∈ I) : b < z ∧ z < c := by
      obtain ⟨_,h₁,h₂⟩ := hI hz
      constructor <;> linarith
    have hA : 0 < A := by unfold A; positivity
    have h (z) (hz : z ∈ I) : lineLaw.real (F z) ≤
        lineLaw.real G * (2*(A/t^4)/√((z-b)*(c-z)/(c-b))) :=
      side_bridge hl (hi z hz).1 (hi z hz).2 (by positivity) E hE
    refine (measureReal_mono (μ := lineLaw) (s₂ := ⋃ z ∈ I, F z) ?_ (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le I F).trans
      ((Finset.sum_le_sum h).trans ?_))
    · rintro p ⟨hp,_,z,hz,h⟩
      exact mem_biUnion ((sampleSites_finite 0 (b+u) (c-u) hu).mem_toFinset.mpr hz) ⟨hp,h⟩
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    refine (side_sum ht hu hut hA hB hbc hw I hi
      (fun z hz v hv => lattice_sep 0 hu _ (hI hz).1 _ (hI hv).1)
      (fun z hz => by linarith only [(hI hz).2.1])
      (fun z hz => by linarith only [(hI hz).2.2])).trans_eq ?_
    unfold A
    field_simp
  · simp only [sideContact,hw,false_and,and_false,ofPred_false,measureReal_empty]
    exact mul_nonneg measureReal_nonneg ha.le

end OracleCount.GridCone
