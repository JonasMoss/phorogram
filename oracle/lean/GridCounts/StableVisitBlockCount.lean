module
public import GridCounts.StableVisitOffset
public import GridCounts.StableCellBudget
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic

/-! # Counting occupied blocks uniformly in their offset

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Every occupied cell of width N b can meet at most two of the shifted
blocks. The same exceptional set therefore serves all offsets.
-/

open Real MeasureTheory Filter Finset
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def visitBlocks (b : ℝ) (N r : ℕ) (x : ℕ → ℝ) (j : ℕ) :=
  (range j).image fun i => visitBlock b N r (x i)

theorem visitBlocks_le {N r : ℕ} (hN : 0 < N) (hr : r < N) (b : ℝ) (x : ℕ → ℝ) (j : ℕ) :
    (visitBlocks b N r x j).card ≤ 2*(occupiedCells (N*b) x j).card := by
  let C := occupiedCells (N*b) x j
  have hsub : visitBlocks b N r x j ⊆ C ∪ C.image (·+1) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    let p := ⌊x i/b⌋₊
    have hc : p/N ∈ C := by
      refine mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi)),?_⟩
      rw [mul_comm (N:ℝ),← div_div,Nat.floor_div_natCast]
    have hl : p/N ≤ (p+r)/N := Nat.div_le_div_right (Nat.le_add_right _ _)
    have hu : (p+r)/N ≤ p/N+1 := by
      rw [← Nat.add_div_right p hN]
      exact Nat.div_le_div_right (Nat.add_le_add_left hr.le _)
    change (p+r)/N ∈ _
    rcases hl.eq_or_lt with he|he
    · exact mem_union_left _ (he ▸ hc)
    exact mem_union_right _ (mem_image.mpr ⟨_,hc,by omega⟩)
  rw [two_mul]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl card_image_le))

theorem stable_visit_blocks {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ b : ℝ, 0 < b → ∀ N : ℕ, 0 < N → (N:ℝ)*b ≤ 1 →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
            turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
              ∀ r < N, ((visitBlocks b N r x j).card:ℝ) ≤ K/√(N*b) := by
  obtain ⟨C,hC,hw⟩ := stable_cell_mean hR
  refine ⟨2*C/q,by positivity,?_⟩
  filter_upwards [hw] with u hw k hk hl hr b hb N hN h
  obtain ⟨V,hV,hm,ha⟩ := hw k hk hl hr (N*b) (by positivity) (by linarith)
  let B := C/√(N*b)/q
  have hB : 0 < B := by unfold B; positivity
  have ht : lineLaw.real {p | B ≤ V p} ≤ q := by
    refine le_of_mul_le_mul_left
      ((mul_meas_ge_le_integral_of_nonneg (ha.mono fun p hp => hp.1) hV B).trans
        (hm.trans_eq (div_mul_cancel₀ _ hq.ne').symm)) hB
  let Z := {p | ¬ ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
    turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
      ((occupiedCells (N*b) x j).card:ℝ) ≤ V p}
  have hZ : lineLaw Z = 0 := ae_iff.mp (ha.mono fun p hp => hp.2)
  refine ⟨{p | B ≤ V p} ∪ Z,(measureReal_union_le _ _).trans ?_,?_⟩
  · rwa [measureReal_def (s:=Z),hZ,ENNReal.toReal_zero,add_zero]
  intro p hp x j hx r hR'
  have hp' : p ∉ Z := fun hz => hp (Or.inr hz)
  have hpV : V p < B := not_le.mp fun he => hp (Or.inl he)
  have hc : ((visitBlocks b N r x j).card:ℝ) ≤ 2*((occupiedCells (N*b) x j).card:ℝ) := by
    exact_mod_cast visitBlocks_le hN hR' b x j
  refine hc.trans ((mul_le_mul_of_nonneg_left
    (((not_not.mp hp') hx).trans hpV.le) (by norm_num)).trans_eq ?_)
  unfold B
  ring

end OracleCount.GridCone
