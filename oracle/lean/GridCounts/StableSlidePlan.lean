module
public import GridCounts.StableSlideDisjoint
import Mathlib.Tactic

/-! # A time shift bound for near ties in a cell

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A single shifted sample can pay for only one initial position. The probability of any eligible conflict is bounded by the probability of a forced visit divided by the number of positions, up to a Gaussian density factor.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

/-- The tested piece has length H. It starts at any a in A and is moved to z.
The original cell is (b,c+H), and the interval after removing the piece is (b,c). -/
structure SlidePlan (T : Set ℝ) (r D γ b c H z : ℝ) (A I Q : Finset ℝ) : Prop where
  left : 0 ≤ b
  width : 0 < D
  duration : 0 ≤ H
  end_lt : z < c
  early : z-b ≤ (c-b)/4
  time : ∀ a ∈ A, b < a ∧ a < z ∧ z-b ≤ 4*(a-b) ∧ z-a ≤ D/4 ∧ 32*γ < D^2*(z-a)
  sep : ∀ a ∈ A, ∀ d ∈ A, a < d → 32*γ < D^2*(d-a)
  start : ∀ a ∈ A, ∀ p ∈ I, a ≤ p ∧ p ≤ a+H ∧ p+(z-a) ∈ T ∩ Icc 0 r
  later : ∀ a ∈ A, ∀ d ∈ A, a < d → ∀ p ∈ I, p+(d-a) ∈ Q
  floor : ∀ a ∈ A, ∀ q ∈ Q, a ≤ q ∧ q ≤ a+H ∧ q ∈ T ∩ Icc 0 r

variable {T : Set ℝ} {r D γ b c H z : ℝ} {v : (ℝ → ℝ) → ℤ} {A I Q : Finset ℝ}

theorem SlidePlan.mass (h : SlidePlan T r D γ b c H z A I Q)
    (hf : (T ∩ Icc 0 r).Finite) (hv : Measurable v) :
    let S := T \ Set.Ioo b (c+H)
    ∑ a ∈ A, lineLaw.real (slideView b c H a ⁻¹' slideStart S r D γ b c H a z v I Q) ≤
      2*exp 1 * lineLaw.real {w | slideHit T r b (c+H) γ w} := by
  intro S
  have hf' : (S ∩ Icc 0 r).Finite := hf.subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
  let F (a) := slideView b c H z ⁻¹' slideCopy S r D γ a (z-a) v I Q
  have hm (a) (_ : a ∈ A) : MeasurableSet (F a) :=
    (measurableSet_slideCopy hf' h.width hv _).preimage (measurable_slideView _ _ _ _)
  have hd (a) (ha : a ∈ A) (d) (hd : d ∈ A) (had : a < d) : Disjoint (F a) (F d) := by
    have hda : d-a ≤ D/4 := by linarith only [(h.time a ha).2.2.2.1,(h.time d hd).2.1]
    exact Disjoint.preimage _ (slideCopy_disjoint h.width had hda
      (h.sep a ha d hd had) (h.later a ha d hd had))
  have hpair : Set.PairwiseDisjoint (A : Set ℝ) F := by
    intro a ha d hd' hne
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact hd a ha d hd' hlt
    exact (hd d hd' a ha hlt).symm
  have hu : (⋃ a ∈ A, F a) ⊆ {w | slideHit T r b (c+H) γ w} := by
    intro w hw
    simp only [Set.mem_iUnion,exists_prop] at hw
    obtain ⟨a,ha,hmem⟩ := hw
    obtain ⟨hba,haz,_,hh,hcost⟩ := h.time a ha
    exact slideCopy_hit hf (by linarith only [hba,haz,h.end_lt,h.duration]) h.width haz hh
      (by linarith only [hcost]) (h.start a ha) hmem
  have hsum := measureReal_mono (μ := lineLaw) hu (measure_ne_top _ _)
  rw [measureReal_biUnion_finset hpair hm] at hsum
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*exp 1))
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨hba,haz,hne,_⟩ := h.time a ha
  exact slideCopy_mass hf' h.width hv h.left hba haz h.early hne h.duration I Q

end OracleCount.GridCone
