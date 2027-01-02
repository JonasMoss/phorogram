module
public import GridCounts.StableSideSites
public import GridCounts.StableRimSum
import Mathlib.Tactic

/-! # Contacts near the endpoints of a chord

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The contact need only be near one endpoint. The chord itself can
have arbitrary positive length.
-/

open Real Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {t u s A a l b c : ℝ}

def rimContact (u s h : ℝ) (W : ℝ → ℝ) (b c : ℝ) : Prop :=
  ∃ z ∈ latticeSites 0 u ∩ Icc (b+u) (c-u),
    (z-b ≤ s ∨ c-z ≤ s) ∧ |W z - splitChord W z b c| ≤ h

theorem measurableSet_rimContact (hu : 0 < u) (s h b c : ℝ) :
    MeasurableSet {W : ℝ → ℝ | rimContact u s h W b c} := by
  unfold rimContact
  rw [ofPred_exists]
  simp_rw [← exists_prop,ofPred_exists]
  refine MeasurableSet.biUnion (sampleSites_finite 0 (b+u) (c-u) hu).countable ?_
  intro z _
  refine MeasurableSet.iUnion fun _ => ?_
  unfold splitChord
  exact measurableSet_le (by fun_prop) measurable_const

theorem rim_contact_bound (ht : 0 < t) (hu : 0 < u) (hut : u*t^5 = 1)
    (_ha : 0 < a) (hs : 0 < s) (hA : 0 < A) (hsmall : 16*A*√s ≤ a)
    (hl : l ≤ b) (hbc : b < c) (E : Set ((ℝ → ℝ) × ℝ)) (hE : MeasurableSet E) :
    lineLaw.real {p | (slopeTrace l b p, linePath p c - linePath p b) ∈ E ∧
      rimContact u (s/t^2) (A/t^4) (linePath p) b c} ≤
    lineLaw.real {p | (slopeTrace l b p, linePath p c - linePath p b) ∈ E} * a := by
  let S := sampleSites_finite 0 (b+u) (c-u) hu
  let I := S.toFinset.filter fun z => z-b ≤ s/t^2 ∨ c-z ≤ s/t^2
  let G := {p | (slopeTrace l b p, linePath p c - linePath p b) ∈ E}
  let F (z : ℝ) := {p | p ∈ G ∧ |linePath p z - splitChord (linePath p) z b c| ≤ A/t^4}
  have hI {z} (hz : z ∈ I) := S.mem_toFinset.mp (Finset.mem_filter.mp hz).1
  have hd (z) (hz : z ∈ I) : u ≤ min (z-b) (c-z) ∧ min (z-b) (c-z) ≤ s/t^2 := by
    obtain ⟨_,h₁,h₂⟩ := hI hz
    exact ⟨le_min (by linarith only [h₁]) (by linarith only [h₂]),
      min_le_iff.mpr (Finset.mem_filter.mp hz).2⟩
  have h (z) (hz : z ∈ I) : lineLaw.real (F z) ≤
      lineLaw.real G * (2*(A/t^4)/√((z-b)*(c-z)/(c-b))) := by
    obtain ⟨hz₁,hz₂⟩ := lt_min_iff.mp (hu.trans_le (hd z hz).1)
    exact side_bridge hl (sub_pos.mp hz₁) (sub_pos.mp hz₂) (by positivity) E hE
  refine (measureReal_mono (μ := lineLaw) (s₂ := ⋃ z ∈ I, F z) ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le I F).trans ((Finset.sum_le_sum h).trans ?_))
  · rintro p ⟨hp,z,hz,hr,hz'⟩
    exact mem_biUnion (Finset.mem_filter.mpr ⟨S.mem_toFinset.mpr hz,hr⟩) ⟨hp,hz'⟩
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  exact (rim_sum ht hu hut hs hA hbc I
    (fun z hz v hv => lattice_sep 0 hu _ (hI hz).1 _ (hI hv).1) hd).trans hsmall

end OracleCount.GridCone
