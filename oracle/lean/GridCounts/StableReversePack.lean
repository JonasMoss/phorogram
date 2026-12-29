module
public import GridCounts.StableBlockCover
import Mathlib.Tactic

/-! # Packing rival knots close to an optimal chord

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A near knot in the middle would give a profitable split. Divide the
two remaining endpoint intervals into cells of width s. Each cell
contains at most one knot whose incoming width is at least s.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def nearKnot (W : ℝ → ℝ) (H s : ℝ) (x : ℕ → ℝ) (k : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range m).filter fun i => x k < y (i+1) ∧ y (i+1) < x (k+1) ∧
    |W (y (i+1)) - splitChord W (y (i+1)) (x k) (x (k+1))| ≤ H ∧ s ≤ y (i+1) - y i

private theorem Route.reverse_pack {S : Set ℝ} {l r s : ℝ} {y : ℕ → ℝ} {m C : ℕ}
    (hy : Route S l r y m) (hs : 0 < s) (a : ℝ) (I : Finset ℕ)
    (h : ∀ i ∈ I, i < m ∧ s ≤ y (i+1) - y i ∧ a ≤ y (i+1) ∧ y (i+1) < a + C*s) :
    I.card ≤ C := by
  let f (i : ℕ) := ⌊(y (i+1)-a)/s⌋₊
  have hp (i) (hi : i ∈ I) : 0 ≤ (y (i+1)-a)/s :=
    div_nonneg (sub_nonneg.mpr (h i hi).2.2.1) hs.le
  have hm : StrictMonoOn f (I : Set ℕ) := by
    intro i hi j hj hij
    have he := hy.mono.monotoneOn (show i+1 ≤ m from (h i hi).1)
      (h j hj).1.le (show i+1 ≤ j from hij)
    have hlo := (le_div_iff₀ hs).mp (Nat.floor_le (hp i hi))
    have hhi := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one ((y (j+1)-a)/s))
    have hlt : (f i : ℝ) < (f j : ℝ) := by
      apply lt_of_mul_lt_mul_right _ hs.le
      unfold f
      linarith only [he,hlo,hhi,(h j hj).2.1]
    exact Nat.cast_lt.mp hlt
  rw [← card_range C]
  refine card_le_card_of_injOn f (fun i hi => mem_range.mpr ?_) hm.injOn
  exact (Nat.floor_lt (hp i hi)).mpr ((div_lt_iff₀ hs).mpr (by linarith only [(h i hi).2.2.2]))

theorem Route.nearKnot_le {S : Set ℝ} {l r H s : ℝ} {x y : ℕ → ℝ} {W : ℝ → ℝ} {j m k C : ℕ}
    (_hx : Route S l r x j) (hy : Route S l r y m) (hb : BestPath S (fee W id 0) x j)
    (hk : k < j) (hs : 0 < s) (hC : 0 < C) (hH : 4*H ≤ ((C:ℝ)*s)^2) :
    (nearKnot W H s x k y m).card ≤ 2*C := by
  let I := nearKnot W H s x k y m
  let d := (C:ℝ)*s
  have hd : 0 < d := by unfold d; positivity
  rw [two_mul,← card_filter_add_card_filter_not (s := I) (fun i => y (i+1) < x k+d)]
  apply Nat.add_le_add
  · refine hy.reverse_pack hs (x k) _ ?_
    intro i hi
    obtain ⟨hi,ht⟩ := mem_filter.mp hi
    obtain ⟨hi,hl,_,_,hw⟩ := mem_filter.mp hi
    exact ⟨mem_range.mp hi,hw,hl.le,ht⟩
  refine hy.reverse_pack hs (x (k+1)-d) _ ?_
  intro i hi
  obtain ⟨hi,ht⟩ := mem_filter.mp hi
  obtain ⟨hi,hl,hr,hh,hw⟩ := mem_filter.mp hi
  have him := mem_range.mp hi
  refine ⟨him,hw,?_,by rwa [show (C:ℝ)*s = d from rfl,sub_add_cancel]⟩
  by_contra! hlt
  have h₁ : d ≤ y (i+1)-x k := by linarith only [ht]
  have h₂ : d ≤ x (k+1)-y (i+1) := by linarith only [hlt]
  have he := (hb.split_exterior hk (hy.mem _ him) hl hr).trans hh
  unfold splitRadius at he
  change 4*H ≤ d^2 at hH
  nlinarith only [mul_le_mul h₁ h₂ hd.le (hd.le.trans h₁),he,hH,mul_pos hd hd]

end OracleCount.GridCone
