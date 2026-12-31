module
public import GridCounts.StableRampBad
public import GridCounts.StableRampChainPath
import Mathlib.Tactic

/-! # From increment discrepancies to oscillations of the height gap

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each exceptional cell has a subinterval witnessing an increment discrepancy. Finiteness of the initial grid allows a finite depth bound depending on the sample.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def rampCells (S : Set ℝ) (r γ H d : ℝ) (n : ℕ) (W : ℝ → ℝ) :=
  (range n).filter fun i : ℕ =>
    ∃ x j y m, turnNear S 0 r γ W x j ∧ turnNear S 0 r γ W y m ∧
      ∃ z ∈ Icc (i*d) (((i:ℝ)+1)*d),
        512*H < |(rampHeight W x j z - rampHeight W y m z) -
          (rampHeight W x j (i*d) - rampHeight W y m (i*d))|

variable {S : Set ℝ} {r γ H d : ℝ} {n i : ℕ} {W : ℝ → ℝ}

theorem rampCells_cover (hd : 0 < d) (hH : 0 < H) (hi : i ∈ rampCells S r γ H d n W) :
    ∃ a : ℕ, i ∈ (rampBad S r γ (H/2^a) (d/256^a) (n*256^a) W).image
      (fun l : ℕ => l / 256^a) := by
  obtain ⟨hi,x,j,y,m,hx,hy,z,hz,hgap⟩ := mem_filter.mp hi
  have hi' := mem_range.mp hi
  by_contra hn
  refine hgap.not_ge (hx.1.rampHeight_chain hy.1 W hd hH i ?_ hz)
  intro a l hl hl' e
  by_contra! he
  have hn' : l < n*256^a := hl'.trans_le (Nat.mul_le_mul_right _ hi')
  have hp : 0 < (256:ℕ)^a := by positivity
  have heq : l/256^a = i := le_antisymm
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr hl')) ((Nat.le_div_iff_mul_le hp).mpr hl)
  exact hn ⟨a,mem_image.mpr ⟨l,mem_filter.mpr
    ⟨mem_range.mpr hn',x,j,y,m,hx,hy,he⟩,heq⟩⟩

theorem rampCells_card (S : Set ℝ) (r γ : ℝ) (hd : 0 < d) (hH : 0 < H) (n : ℕ) (W : ℝ → ℝ) :
    ∃ N : ℕ, (rampCells S r γ H d n W).card ≤
      ∑ a ∈ range N, (rampBad S r γ (H/2^a) (d/256^a) (n*256^a) W).card := by
  let C := rampCells S r γ H d n W
  let B (a : ℕ) := rampBad S r γ (H/2^a) (d/256^a) (n*256^a) W
  let P (a : ℕ) := (B a).image fun l => l / 256^a
  have he : ∀ i, ∃ a, i ∈ C → i ∈ P a := by
    intro i
    by_cases hi : i ∈ C
    · obtain ⟨a,ha⟩ := rampCells_cover hd hH hi
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose A hA using he
  let N := C.sup A+1
  refine ⟨N,(card_le_card (show C ⊆ (range N).biUnion P from ?_)).trans
    (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))⟩
  exact fun i hi => mem_biUnion.mpr
    ⟨A i,mem_range.mpr (Nat.lt_succ_of_le (le_sup hi)),hA i hi⟩

end OracleCount.GridCone
