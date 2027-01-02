module
public import GridCounts.StableCellRun
public import GridCounts.StableDeleteTest
import Mathlib.Tactic

/-! # Counting starts of runs of short bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Charge starts in ordinary cells to thin bins by double counting. In exceptional cells, use the minimum width to pack the remaining starts.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem Route.shortRuns_le {u D r b s l c d : ℝ} {W : ℝ → ℝ} {x : ℕ → ℝ}
    {j n P C M m : ℕ} (hx : Route (latticeSites 0 u) 0 l x j)
    (hD : 0 < D) (hn : 0 < n) (hs : 0 < s) (hC : D ≤ C*s) (hb : D ≤ b)
    (hL : n*D = m*(65537*b)) (hc : 0 < c) (hc' : c*(n*D) ≤ √D)
    (hv : ∀ i ≤ j, ∀ k ≤ j, |W (x i)-W (x k)| ≤ c*|x i-x k|)
    (hm : 0 < M) (hM : 4*C*P ≤ M) :
    (shortRuns b M x j).card ≤ 5*((deleteExceptions W s d x j).card+1) +
      C*n*((occupiedCells (n*D) x j).filter (cellBad u D r b n P m W)).card := by
  let T := insert (j-1) (deleteExceptions W s d x j)
  have hT (i) (hi : i < j) (h : i ∉ T) : s ≤ x (i+1)-x i := by
    have hne : i ≠ j-1 := fun he => h (mem_insert.mpr (Or.inl he))
    exact le_of_not_gt fun he => h (mem_insert.mpr (Or.inr
      (mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl he.le⟩)))
  let L := n*D
  let f (i : ℕ) := ⌊x (i+1)/L⌋₊
  let bad := cellBad u D r b n P m W
  let U := shortRuns b M x j
  let I := U.filter fun i => bad (f i)
  let G := U.filter fun i => ¬ bad (f i)
  have hj (i) (hi : i ∈ U) : i < j := mem_range.mp (mem_filter.mp hi).1
  have hf (i) (hi : i ∈ U) : f i*L ≤ x (i+1) ∧ x (i+1) < f i*L+L := by
    have hz : 0 ≤ x (i+1) := hx.left ▸
      hx.mono.monotoneOn (Nat.zero_le j) (show i+1 ≤ j from hj i hi) (Nat.zero_le _)
    simpa [f] using cell_floor (show 0 < L by unfold L; positivity) hz
  have hg : G.card ≤ 4*T.card := by
    refine many_thin_le (N := M) hm ?_
    intro i hi
    obtain ⟨hmem,hgood⟩ := mem_filter.mp hi
    exact hx.cell_thin hD hs hC hb hL hc hc' hv hM hmem (hf i hmem) hgood hT
  have hcap : L ≤ ((C*n:ℕ):ℝ)*s := by
    push_cast
    exact (mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg n)).trans_eq (by ring)
  have hp : (I \ T).card ≤ C*n*((occupiedCells L x j).filter bad).card := by
    refine (hx.pack_cells hs hcap _ f (fun k => k*L) ?_).trans
      (Nat.mul_le_mul_left _ (card_le_card ?_))
    · intro i hi
      obtain ⟨h,h'⟩ := mem_sdiff.mp hi
      have hmem := (mem_filter.mp h).1
      exact ⟨hj i hmem,hT i (hj i hmem) h',hf i hmem⟩
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨hmem,hbad⟩ := mem_filter.mp (mem_sdiff.mp hi).1
    exact mem_filter.mpr ⟨mem_image.mpr ⟨i+1,
      mem_range.mpr (Nat.succ_lt_succ (hj i hmem)),rfl⟩,hbad⟩
  have hsum : I.card+G.card = U.card := card_filter_add_card_filter_not (s := U) _
  have ht : T.card ≤ (deleteExceptions W s d x j).card+1 := card_insert_le _ _
  have hsub := card_le_card (inter_subset_right (s₁ := I) (s₂ := T))
  have he := card_sdiff_add_card_inter I T
  change U.card ≤ 5*((deleteExceptions W s d x j).card+1) + C*n*((occupiedCells L x j).filter bad).card
  omega

end OracleCount.GridCone
