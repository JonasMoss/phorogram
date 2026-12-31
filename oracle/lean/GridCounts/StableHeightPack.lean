module
public import GridCounts.StableMatch
import Mathlib.Tactic

/-! # Packing interior knots into rival bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A knot with incoming width at least s occupies the last s units
before it. If a rival bin contains this interval, the bin can pay
a charge proportional to s for every such knot assigned to it.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset
open scoped Classical

variable {S : Set ℝ} {l r a b s d : ℝ} {x y : ℕ → ℝ} {j m : ℕ}

theorem Route.height_pack (hx : Route S l r x j) (I : Finset ℕ) (hab : a ≤ b)
    (h : ∀ i ∈ I, i+2 ≤ j ∧ s ≤ x (i+1) - x i ∧ a+s ≤ x (i+1) ∧ x (i+1) ≤ b) :
    (I.card:ℝ)*s ≤ b-a := by
  induction I using Finset.induction_on_max generalizing b with
  | empty => simpa using sub_nonneg.mpr hab
  | insert k I lt ih =>
    obtain ⟨hk,hs,ha,hb⟩ := h k (mem_insert_self _ _)
    have hp := ih (show a ≤ x (k+1)-s by linarith only [ha]) (by
      intro i hi
      obtain ⟨hi',hs',ha',_⟩ := h i (mem_insert_of_mem hi)
      refine ⟨hi',hs',ha',?_⟩
      have hle := hx.mono.monotoneOn (show i+1 ≤ j by omega) (show k ≤ j by omega)
        (show i+1 ≤ k from lt i hi)
      linarith only [hle,hs])
    rw [card_insert_of_notMem (fun hk => (lt k hk).false), Nat.cast_add, Nat.cast_one]
    linarith only [hp,hb]

theorem Route.height_charge (hx : Route S l r x j) (hy : Route S l r y m)
    (I : Finset ℕ) (E : ℕ → ℝ) (hd : 0 ≤ d) (he : ∀ n < m, 0 ≤ E n)
    (h : ∀ i ∈ I, i+2 ≤ j ∧ s ≤ x (i+1) - x i ∧ ∃ n < m,
      y n+s ≤ x (i+1) ∧ x (i+1) ≤ y (n+1) ∧ (y (n+1)-y n)*d ≤ E n) :
    (I.card:ℝ)*s*d ≤ ∑ n ∈ range m, E n := by
  choose! f hf hl hr hc using fun i hi => (h i hi).2.2
  have hf' (i) (hi : i ∈ I) : f i ∈ range m := mem_range.mpr (hf i hi)
  rw [mul_assoc, ← nsmul_eq_mul, ← sum_const, ← sum_fiberwise_of_maps_to hf']
  refine sum_le_sum fun n hn => ?_
  let J := I.filter fun i => f i = n
  rcases J.eq_empty_or_nonempty with hJ|⟨i,hi⟩
  · rw [show I.filter (fun i => f i = n) = ∅ from hJ, sum_empty]
    exact he n (mem_range.mp hn)
  obtain ⟨hi',hi''⟩ := mem_filter.mp hi
  rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  have hp : (J.card:ℝ)*s ≤ y (n+1)-y n := by
    refine hx.height_pack J (hy.inc n (mem_range.mp hn)).le ?_
    intro k hk
    obtain ⟨hk',hk''⟩ := mem_filter.mp hk
    rw [← hk'']
    exact ⟨(h k hk').1,(h k hk').2.1,hl k hk',hr k hk'⟩
  exact (mul_le_mul_of_nonneg_right hp hd).trans (hi'' ▸ hc i hi')

end OracleCount.GridCone
