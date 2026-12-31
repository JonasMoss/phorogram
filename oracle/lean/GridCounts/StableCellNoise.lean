module
public import GridCounts.StableCellSelect
public import GridCounts.StableCellOsc
import Mathlib.Tactic

/-! # Controlling noise on all subintervals of a time cell

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Test each oscillation relative to its own left endpoint.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def cellNoise (u a D r : ℝ) (n : ℕ) (W : ℝ → ℝ) : Prop :=
  ∃ i : ℕ, i < n ∧ cellOsc u (a+i*D) D r W

theorem cellNoise_trace {u a D r : ℝ} {n : ℕ} (hD : 0 < D) (p : Path × Path) :
    cellNoise u a D r n (slopeTrace a (a+n*D) p) ↔ cellNoise u a D r n (linePath p) := by
  refine exists_congr fun i => and_congr_right fun hi => cellOsc_trace
    (le_add_of_nonneg_right (by positivity)) ?_ p
  have hh : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  linarith only [mul_le_mul_of_nonneg_right hh hD.le]

theorem cellNoise_small {u D r : ℝ} {n J : ℕ} (hu : 0 < u) (hD : 0 < D)
    (hsmall : n*(2*exp (1-r)) ≤ (1/8:ℝ)^(2*J+2)) (a : ℝ) :
    let L := n*D
    cellSmall a L J (fun i => {W | cellNoise u (a+i*L) D r n W}) := by
  intro L
  constructor
  · intro i
    let A := a+i*L
    have he : {W | cellNoise u A D r n W} =
        ⋃ j ∈ range n, {W | cellOsc u (A+j*D) D r W} := by
      ext W
      simp [cellNoise]
    change MeasurableSet {W | cellNoise u A D r n W}
    rw [he]
    exact MeasurableSet.biUnion ((range n).countable_toSet) fun _ _ => cellOsc_measurable hu _ _ _
  intro i
  let A := a+i*L
  let F (j : ℕ) := {p | cellOsc u (A+j*D) D r (linePath p)}
  have hsub : cellEvent a L (fun i => {W | cellNoise u (a+i*L) D r n W}) i ⊆
      ⋃ j ∈ range n, F j := by
    intro p hp
    change cellNoise u A D r n (slopeTrace A (a+(i+1:ℝ)*L) p) at hp
    rw [show a+(i+1:ℝ)*L = A+n*D by unfold A L; ring, cellNoise_trace hD] at hp
    obtain ⟨j,hj,hh⟩ := hp
    exact Set.mem_biUnion (mem_range.mpr hj) hh
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le (range n) F).trans
    ((sum_le_sum (fun (j : ℕ) (_ : j ∈ range n) => cellOsc_bound hu hD (A+j*D) r)).trans ?_))
  simpa using hsmall

end OracleCount.GridCone
