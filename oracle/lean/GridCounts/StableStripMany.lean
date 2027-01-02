module
public import GridCounts.StableStripMoment
public import GridCounts.StableSideRare
import Mathlib.Tactic

/-! # Counting every contact in a lattice bin

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A bin is marked when at least N distinct interior lattice sites lie
within height H of its chord. The count is invariant under translation
of the observed heights.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {u l r b c : ℝ}

def stripGrid (hu : 0 < u) (b c : ℝ) :=
  (sampleSites_finite 0 (b+u) (c-u) hu).toFinset

theorem stripGrid_mem (hu : 0 < u) {z : ℝ} (hz : z ∈ stripGrid hu b c) :
    z ∈ latticeSites 0 u ∩ Icc (b+u) (c-u) :=
  (sampleSites_finite _ _ _ hu).mem_toFinset.mp hz

def stripPoints (hu : 0 < u) (H : ℝ) (W : ℝ → ℝ) (b c : ℝ) :=
  (stripGrid hu b c).filter fun z => |W z - splitChord W z b c| ≤ H

def stripMany (hu : 0 < u) (s H : ℝ) (N : ℕ) (W : ℝ → ℝ) (b c : ℝ) : Prop :=
  c-b ≤ s ∧ N ≤ (stripPoints hu H W b c).card

theorem measurableSet_stripMany (hu : 0 < u) (s H : ℝ) (N : ℕ) (b c : ℝ) :
    MeasurableSet {W | stripMany hu s H N W b c} := by
  let C (z : ℝ) := {W : ℝ → ℝ | |W z - splitChord W z b c| ≤ H}
  have hc (z) : MeasurableSet (C z) := by
    unfold C splitChord
    exact measurableSet_le (by fun_prop) measurable_const
  have hh : (fun W => (stripPoints hu H W b c).card) =
      fun W => ∑ z ∈ stripGrid hu b c, (C z).indicator (fun _ => (1:ℕ)) W := by
    ext W
    simp [stripPoints,Set.indicator,C]
  have hm : Measurable (fun W => (stripPoints hu H W b c).card) := by
    rw [hh]
    exact Finset.measurable_sum _ fun z _ => measurable_const.indicator (hc z)
  exact (MeasurableSet.const _).inter (measurableSet_le (measurable_const (a:=N)) hm)

theorem stripMany_trace (hu : 0 < u) (s H : ℝ) (N : ℕ)
    (hb : b ∈ Icc l r) (hc : c ∈ Icc l r) (p : Path × Path) :
    stripMany hu s H N (slopeTrace l r p) b c ↔ stripMany hu s H N (linePath p) b c := by
  have he : stripPoints hu H (slopeTrace l r p) b c = stripPoints hu H (linePath p) b c := by
    refine Finset.filter_congr fun z hz => ?_
    obtain ⟨_,h₁,h₂⟩ := stripGrid_mem hu hz
    have h : z ∈ Icc l r := ⟨by linarith [hb.1],by linarith [hc.2]⟩
    have ht (v) (hv : v ∈ Icc l r) : slopeTrace l r p v = linePath p v - linePath p l :=
      by simp [slopeTrace,max_eq_right hv.1,min_eq_right hv.2]
    rw [splitChord,ht _ h,ht _ hb,ht _ hc,splitChord,sub_sub_sub_cancel_right]
    ring_nf
  unfold stripMany
  rw [he]

end OracleCount.GridCone
