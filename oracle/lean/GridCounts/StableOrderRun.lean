module
public import GridCounts.StableOrderBad
import Mathlib.Tactic

/-! # Consecutive bins with a fixed vertical order

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Count a missing knot if every vertex of either polygon over the next
M bins has the same strict vertical order, with a prescribed margin.
One exceptional bin affects at most M starting knots.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def orderedKnots (W : ℝ → ℝ) (h : ℝ) (M : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (missedKnots x j y m).filter fun i => i+1+M ≤ j ∧
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ v < M, aboveBin W h σ (x (i+v+1)) (x (i+v+2)) y m

variable {S : Set ℝ} {l r h : ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ} {j m i M : ℕ}

theorem Route.orderedKnots_mem (hx : Route S l r x j) (hy : Route S l r y m)
    (hh : 0 < h) (hM : 0 < M) (hi : i ∈ missedKnots x j y m)
    (hg : ∀ v < M, i+v ∉ orderBad W h x j y m) :
    i ∈ orderedKnots W h M x j y m := by
  obtain ⟨σ,hσ,h₀⟩ := (hx.order_step hy hh hi (hg 0 hM)).2.1
  have run (v : ℕ) (hv : v ≤ M) : i+v ∈ missedKnots x j y m ∧
      aboveAt W h σ (x (i+v+1)) y m := by
    induction v with
    | zero => exact ⟨hi,h₀⟩
    | succ v ih =>
      obtain ⟨hv',ha⟩ := ih (Nat.le_of_succ_le hv)
      obtain ⟨hn,_,hb⟩ := hx.order_step hy hh hv' (hg _ hv)
      exact ⟨hn,(hb σ hσ ha).2.1⟩
  have hj := (mem_filter.mp (run M le_rfl).1).2.1
  refine mem_filter.mpr ⟨hi,by omega,σ,hσ,?_⟩
  intro v hv
  obtain ⟨hi',ha⟩ := run v hv.le
  exact (hx.order_step hy hh hi' (hg v hv)).2.2 σ hσ ha

theorem Route.orderedKnots_count (hx : Route S l r x j) (hy : Route S l r y m)
    (W : ℝ → ℝ) (hh : 0 < h) (hM : 0 < M) :
    (missedKnots x j y m).card ≤ (orderedKnots W h M x j y m).card +
      M*(orderBad W h x j y m).card := by
  let B := orderBad W h x j y m
  let I := fun v => B.image (fun k => k-v)
  have hcov : missedKnots x j y m ⊆ orderedKnots W h M x j y m ∪ (range M).biUnion I := by
    intro i hi
    by_cases h' : ∀ v < M, i+v ∉ B
    · exact mem_union_left _ (hx.orderedKnots_mem hy hh hM hi h')
    push Not at h'
    obtain ⟨v,hv,hb⟩ := h'
    exact mem_union_right _ (mem_biUnion.mpr ⟨v,mem_range.mpr hv,
      mem_image.mpr ⟨i+v,hb,Nat.add_sub_cancel _ _⟩⟩)
  refine (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans ((sum_le_sum (fun v (_ : v ∈ range M) =>
    show (I v).card ≤ B.card from card_image_le)).trans ?_)
  simp [B]

end OracleCount.GridCone
