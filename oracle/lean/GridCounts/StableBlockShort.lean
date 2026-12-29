module
public import GridCounts.StableDeleteRare
import Mathlib.Tactic

/-! # Space on both sides of a central knot

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
If one half of a block is too short, at least half its bins are tiny.
Counting these bins with multiplicity removes the block length from
the bound on the number of exceptional starts.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def blockReady (D : ℝ) (d : ℕ) (x : ℕ → ℝ) (i : ℕ) : Prop :=
  x i + D ≤ x (i+d/2) ∧ x (i+d/2) + D ≤ x (i+d)

variable {S : Set ℝ} {l r s D : ℝ} {x : ℕ → ℝ} {i j m : ℕ}

private theorem Route.short_half (hx : Route S l r x j) (hs : 0 < s)
    (hD : 2*D ≤ (m:ℝ)*s) (T : Finset ℕ)
    (ht : ∀ k < j, x (k+1)-x k ≤ s → k ∈ T)
    (a : ℕ) (ha : i ≤ a) (hb : a ≤ i+m) (hj : i+2*m ≤ j)
    (h : x (a+m) < x a + D) :
    m ≤ 2*(T.filter fun k => i ≤ k ∧ k < i+2*m).card := by
  have hw : ∑ _k ∈ Ico a (a+m), s ≤
      ∑ k ∈ Ico a (a+m), (x (k+1)-x k + if k ∈ T then s else 0) := by
    refine sum_le_sum fun k hk => ?_
    obtain ⟨_,hk⟩ := mem_Ico.mp hk
    have hkj : k < j := by omega
    have hp := hx.inc k hkj
    split
    · linarith
    · rename_i hkt
      have hh : s < x (k+1)-x k := lt_of_not_ge fun he => hkt (ht k hkj he)
      linarith
  rw [sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, sum_add_distrib,
    sum_Ico_sub x (Nat.le_add_right _ _), ← sum_filter, sum_const, nsmul_eq_mul] at hw
  have hsub : ((Ico a (a+m)).filter fun k => k ∈ T) ⊆
      T.filter fun k => i ≤ k ∧ k < i+2*m := by
    intro k hk
    obtain ⟨hk,ht'⟩ := mem_filter.mp hk
    obtain ⟨hl,hr⟩ := mem_Ico.mp hk
    exact mem_filter.mpr ⟨ht',by omega⟩
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (card_le_card hsub))
  have hc : (m:ℝ) ≤ 2*(((Ico a (a+m)).filter fun k => k ∈ T).card:ℝ) := by
    apply le_of_mul_le_mul_right _ hs
    linarith only [hw,hD,h]
  exact_mod_cast hc

private theorem block_multiplicity (T U : Finset ℕ) (d : ℕ) :
    (∑ i ∈ U, (T.filter fun k => i ≤ k ∧ k < i+d).card) ≤ T.card*d := by
  have hf (i) : (T.filter fun k => i ≤ k ∧ k < i+d).card =
      ∑ k ∈ T, if i ≤ k ∧ k < i+d then 1 else (0:ℕ) := by simp only [sum_boole,Nat.cast_id]
  simp_rw [hf]
  rw [sum_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun k _ => ?_
  rw [sum_boole, Nat.cast_id]
  refine le_trans (card_le_card_of_injOn (t:=range d) (fun i => k-i) ?_ ?_) (card_range d).le
  · intro i hi
    obtain ⟨_,hki,hik⟩ := mem_filter.mp hi
    exact mem_range.mpr (show k-i < d by omega)
  · intro i hi v hv he
    have hi' := (mem_filter.mp hi).2.1
    have hv' := (mem_filter.mp hv).2.1
    change k-i = k-v at he
    omega

theorem Route.blockShort_le (hx : Route S l r x j) (W : ℝ → ℝ) (v : ℝ) (hs : 0 < s)
    {m : ℕ} (hm : 0 < m) (hD : 2*D ≤ (m:ℝ)*s) :
    ((range j).filter fun i => i+2*m ≤ j ∧ ¬ blockReady D (2*m) x i).card ≤
      8*((deleteExceptions W s v x j).card+1) := by
  let T := insert (j-1) (deleteExceptions W s v x j)
  let U := (range j).filter fun i => i+2*m ≤ j ∧ ¬ blockReady D (2*m) x i
  have ht (k) (hk : k < j) (hw : x (k+1)-x k ≤ s) : k ∈ T := by
    by_cases he : k = j-1
    · exact mem_insert.mpr (Or.inl he)
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl hw⟩)
  have hh (i) (hi : i ∈ U) : m ≤ 2*(T.filter fun k => i ≤ k ∧ k < i+2*m).card := by
    obtain ⟨_,hj,hn⟩ := mem_filter.mp hi
    rw [blockReady,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hn
    by_cases h : x i + D ≤ x (i+m)
    · have hr := lt_of_not_ge fun h' => hn ⟨h,h'⟩
      rw [show i+2*m = i+m+m by omega] at hr
      exact hx.short_half hs hD T ht (i+m) (by omega) le_rfl hj hr
    exact hx.short_half hs hD T ht i le_rfl (by omega) hj (lt_of_not_ge h)
  have hc := sum_le_sum hh
  rw [sum_const,smul_eq_mul,← mul_sum] at hc
  have hp := hc.trans (Nat.mul_le_mul_left 2 (block_multiplicity T U (2*m)))
  rw [show 2*(T.card*(2*m)) = 4*T.card*m by ring] at hp
  have he : T.card ≤ (deleteExceptions W s v x j).card+1 := card_insert_le _ _
  exact (Nat.le_of_mul_le_mul_right hp hm).trans (by omega)

end OracleCount.GridCone
