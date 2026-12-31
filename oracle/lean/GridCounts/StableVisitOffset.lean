module
public import GridCounts.StableCellCount
import Mathlib.Tactic

/-! # Offsetting blocks to avoid most visits at their boundaries

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Average over offsets of blocks of N cells. Each visited site lies in
an end cell for at most two offsets, and a site outside the end cells
stays in the same block under any shift of at most one cell width.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def visitBlock (b : ℝ) (N r : ℕ) (z : ℝ) :=
  (⌊z/b⌋₊ + r)/N

def visitBoundary (b : ℝ) (N r : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range m).filter fun i => (⌊y i/b⌋₊ + r)%N = 0 ∨ (⌊y i/b⌋₊ + r)%N = N-1

theorem visit_boundary_sum (b : ℝ) (y : ℕ → ℝ) (m : ℕ) {N : ℕ} :
    ∑ r ∈ range N, (visitBoundary b N r y m).card ≤ 2*m := by
  have hsingle (a c : ℕ) : ((range N).filter fun r => (a+r)%N = c).card ≤ 1 := by
    refine card_le_one.mpr fun r hr s hs => ?_
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    obtain ⟨hs,hf⟩ := mem_filter.mp hs
    have h : r%N = s%N := Nat.ModEq.add_left_cancel' a (he.trans hf.symm)
    rwa [Nat.mod_eq_of_lt (mem_range.mp hr),Nat.mod_eq_of_lt (mem_range.mp hs)] at h
  have hsum : ∑ r ∈ range N, (visitBoundary b N r y m).card ≤ 2*m := by
    let P (r i : ℕ) := (⌊y i/b⌋₊ + r)%N = 0 ∨ (⌊y i/b⌋₊ + r)%N = N-1
    have h (r : ℕ) : (visitBoundary b N r y m).card =
        ∑ i ∈ range m, if P r i then 1 else 0 := by rw [sum_boole]; rfl
    simp_rw [h]
    rw [sum_comm,show 2*m = ∑ _i ∈ range m, 2 by simp [mul_comm]]
    refine sum_le_sum fun i _ => ?_
    rw [sum_boole,Nat.cast_id]
    unfold P
    rw [filter_or]
    exact (card_union_le _ _).trans (Nat.add_le_add (hsingle _ _) (hsingle _ _))
  exact hsum

theorem visit_offset (b : ℝ) (y : ℕ → ℝ) (m : ℕ) {N : ℕ} (hN : 0 < N) :
    ∃ r < N, N*(visitBoundary b N r y m).card ≤ 2*m := by
  have hsum := visit_boundary_sum (N:=N) b y m
  obtain ⟨r,hr,hm⟩ := (range N).exists_min_image (fun r => (visitBoundary b N r y m).card)
    ⟨0,mem_range.mpr hN⟩
  refine ⟨r,mem_range.mp hr,?_⟩
  simpa only [sum_const,card_range,smul_eq_mul] using (sum_le_sum hm).trans hsum

theorem visit_offset_pair (b : ℝ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ)
    {N : ℕ} (hN : 0 < N) :
    ∃ r < N, N*((visitBoundary b N r x j).card + (visitBoundary b N r y m).card) ≤
      2*j + 2*m := by
  obtain ⟨r,hr,hm⟩ := (range N).exists_min_image
    (fun r => (visitBoundary b N r x j).card + (visitBoundary b N r y m).card)
    ⟨0,mem_range.mpr hN⟩
  have hsum := Nat.add_le_add (visit_boundary_sum (N:=N) b x j) (visit_boundary_sum (N:=N) b y m)
  rw [← sum_add_distrib] at hsum
  refine ⟨r,mem_range.mp hr,?_⟩
  simpa only [sum_const,card_range,smul_eq_mul] using (sum_le_sum hm).trans hsum

theorem visitBlock_eq {z w b : ℝ} {N r : ℕ} (hb : 0 < b) (hN : 0 < N) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (h : |z-w| ≤ b) (h₁ : (⌊z/b⌋₊+r)%N ≠ 0) (h₂ : (⌊z/b⌋₊+r)%N ≠ N-1) :
    visitBlock b N r z = visitBlock b N r w := by
  have aux (a c : ℝ) (ha : 0 ≤ a) (hac : a ≤ c+b) : ⌊a/b⌋₊ ≤ ⌊c/b⌋₊+1 := by
    apply Nat.le_of_lt_succ
    rw [Nat.floor_lt (div_nonneg ha hb.le)]
    push_cast
    have hc := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one (c/b))
    exact (div_lt_iff₀ hb).mpr (by linarith)
  obtain ⟨hl,hr⟩ := abs_le.mp h
  have h₃ := aux z w hz (by linarith)
  have h₄ := aux w z hw (by linarith)
  have h₅ := Nat.mod_lt (⌊z/b⌋₊+r) hN
  have h₆ := Nat.mod_add_div (⌊z/b⌋₊+r) N
  unfold visitBlock
  symm
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm]
    omega
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm]
  omega

end OracleCount.GridCone
