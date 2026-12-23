module

public import Tolerance.CalmCells
public import Tolerance.CalmThin
public import Tolerance.TreeTally
import Mathlib.Tactic

/-! # The number of bins after the mergers

The knots of the new partition are counted by the visited cells that are not calm. At the last
depth, where a cell expects about one observation, the knots in such cells are counted by the
observations. -/

open MeasureTheory Set Real OracleCount.Dyadic OracleCount.GridH1
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance
variable {f g : ℝ → ℝ} {lam w : ℝ} {n N M p : ℕ} {X : Fin n → ℝ} {B Q : Bins}

/-- The cell in probability time of a point in a cell of A. -/
theorem time_cell (hf : PosDens f g lam) {A : Finset ℕ} {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1)
    (hA : cellOf N x ∈ A) : cellOf (N+p) (prim f x) ∈ timeCells f N p A := by
  have h3 := cellOf_mem (N := N) h0
  have h4 : 0 < prim f x := by have := hf.strict h0; rwa [prim_zero] at this
  have h5 : prim f x ≤ 1 := by have := hf.strict.monotone h1; rwa [hf.prim_one] at this
  exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨_, hA, Finset.mem_Icc.mpr
    ⟨cellOf_mono _ (hf.strict.monotone h3.1.le), cellOf_mono _ (hf.strict.monotone h3.2)⟩⟩,
    Finset.mem_range.mpr (cellOf_lt h4 h5)⟩

/-- Knots in cells of length about 1/n are counted by the observations. -/
theorem tally_count (hf : PosDens f g lam) (hn : 0 < n) (hB : FreePartition B) (hN : NoGap X B)
    (A : Finset ℕ) {W : Finset ℕ}
    (hW : W = ((posKnots B).image (prim f)).image (cellOf (N+p)) ∩ timeCells f N p A) :
    ((posKnots B).filter fun x => cellOf N x ∈ A).card ≤
      2*∑ l ∈ W, countIn (treeCell (N+p) 0 l) (times f X) + 2*W.card := by
  set S := (posKnots B).filter fun x => cellOf N x ∈ A
  have hS (x) (hx : x ∈ S) : x ∈ posKnots B ∧ (0 < x ∧ x ≤ 1) ∧ cellOf N x ∈ A := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    exact ⟨h1, posKnots_mem hB h1, h2⟩
  have hmap : ∀ x ∈ S, cellOf (N+p) (prim f x) ∈ W := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := hS x hx
    rw [hW]
    exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ h1),
      time_cell hf h2.1 h2.2 h3⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine (Finset.sum_le_sum (g := fun l => 2*countIn (treeCell (N+p) 0 l) (times f X) + 2)
    fun l _ => ?_).trans_eq (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
        mul_comm W.card])
  have hI : (prim f ⁻¹' treeCell (N+p) 0 l).OrdConnected :=
    ordConnected_Ioc.preimage_mono hf.strict.monotone
  refine (Finset.card_le_card fun x hx => ?_).trans ((full_count hB hN hn hI).trans_eq ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4, -⟩ := hS x h1
    refine Finset.mem_filter.mpr ⟨h3, ?_⟩
    have h5 : 0 < prim f x := by have := hf.strict h4.1; rwa [prim_zero] at this
    have h6 := cellOf_mem (N := N+p) h5
    rw [h2] at h6
    change prim f x ∈ treeCell (N+p) 0 l
    unfold treeCell
    simpa [left, right, width] using h6
  · congr 2
    rw [Finset.card_filter]
    rfl

/-- **The count of the new partition**, for given bounds of the visited cells. -/
theorem thin_count (hf : PosDens f g lam) (hn : 0 < n) (hB : FreePartition B) (hN : NoGap X B)
    (hQ : FreePartition Q) (hK : posKnots Q ⊆ posKnots B)
    (hC : ∀ l x r, (l,x) ∈ Q → (x,r) ∈ Q → ¬ InCalm g w l r) (hp : (1/2:ℝ)^p ≤ lam)
    {V : ℕ → ℝ} {Z r : ℝ} (hV : ∀ N ≤ M, ((((posKnots B).image (prim f)).image (cellOf (N+p)) ∩
      timeCells f N p (roughCells g w N)).card:ℝ) ≤ V N)
    (hnode : (nodes (M+p) (((posKnots B).image (prim f)).image (cellOf (M+p)) ∩
      timeCells f M p (roughCells g w M)):ℝ) ≤ r*V M)
    (hZ : ∑ l ∈ ((posKnots B).image (prim f)).image (cellOf (M+p)) ∩
      timeCells f M p (roughCells g w M), (countIn (treeCell (M+p) 0 l) (times f X):ℝ) ≤
        4*Z + 8*(nodes (M+p) (((posKnots B).image (prim f)).image (cellOf (M+p)) ∩
          timeCells f M p (roughCells g w M)):ℝ)) :
    (Q.card:ℝ) ≤ 3 + 8*∑ N ∈ Finset.range M, V N + 8*Z + (16*r+2)*V M := by
  have hPB (x) (hx : x ∈ posKnots B) := posKnots_mem hB hx
  have h1 := rough_knots (g := g) (w := w) (P := posKnots Q) (fun x hx => hPB x (hK hx))
    (fun N j hj S hS hSj => calm_two hQ hC (fun l r l' r' h h1 h2 => h.mono h1 h2)
      (a := left N j) (b := right N j) ⟨N, j, hj, le_rfl, le_rfl⟩ hS fun x hx => by
        have h2 := cellOf_mem (N := N) (hPB x (hK (hS hx))).1
        rw [hSj x hx] at h2
        exact ⟨h2.1.le, h2.2⟩) M
  have h2 := card_knots hQ
  have h3 (N) (hN' : N ∈ Finset.range M) :
      (((posKnots Q).image (cellOf N) ∩ roughCells g w N).card:ℝ) ≤ 2*V N := by
    have h4 := (Finset.card_le_card (Finset.inter_subset_inter_right (u := roughCells g w N)
      (Finset.image_subset_image (f := cellOf N) hK))).trans
        (visited_time (N := N) (p := p) hf hPB hp (roughCells g w N))
    have h5 := hV N (Finset.mem_range.mp hN').le
    refine (Nat.cast_le.mpr h4).trans ?_
    push_cast
    linarith
  have h4 := Finset.sum_le_sum h3
  rw [← Finset.mul_sum] at h4
  have h5 := (Finset.card_le_card (Finset.filter_subset_filter
    (fun x => cellOf M x ∈ roughCells g w M) hK)).trans
      (tally_count (X := X) hf hn hB hN (roughCells g w M) (p := p) rfl)
  have h6 := hV M le_rfl
  have h1' : (Q.card:ℝ) ≤ 3 + 4*∑ N ∈ Finset.range M,
      (((posKnots Q).image (cellOf N) ∩ roughCells g w N).card:ℝ) +
      ((posKnots Q).filter fun x => cellOf M x ∈ roughCells g w M).card := by
    exact_mod_cast (by omega : Q.card ≤ 3 + 4*∑ N ∈ Finset.range M,
      ((posKnots Q).image (cellOf N) ∩ roughCells g w N).card +
      ((posKnots Q).filter fun x => cellOf M x ∈ roughCells g w M).card)
  have h5' := (Nat.cast_le (α := ℝ)).mpr h5
  push_cast at h5'
  linarith

end OracleCount.Tolerance
