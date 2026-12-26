module

public import PseudoRegular.PhaseAlign
import Mathlib.Tactic

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
variable {m j : ℕ}

private theorem cycle_last {w : ℕ} (hw : 0 < w) {h : ℝ} (hh : 0 ≤ h) :
    (∑ k ∈ range w, if 1-h ≤ (k:ℝ)/w then (1:ℝ) else 0) ≤ h*w := by
  rw [← sum_range_reflect,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  refine le_trans ?_ (Nat.floor_le (show 0 ≤ h*w by positivity))
  apply Nat.cast_le.mpr
  apply le_trans (Finset.card_le_card (t := range ⌊h*w⌋₊) ?_) (card_range _).le
  intro k hk
  obtain ⟨hk,he⟩ := mem_filter.mp hk
  have hu := mem_range.mp hk
  rw [le_div_iff₀ (by positivity),Nat.cast_sub (show k ≤ w-1 by omega),
    Nat.cast_sub hw,Nat.cast_one] at he
  apply mem_range.mpr
  apply Nat.le_floor
  push_cast
  linarith

private theorem cycle_blocks (i q w : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ range (q*w), g (i+k) =
      ∑ a ∈ range q, ∑ k ∈ range w, g (i+a*w+k) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
    simp [Nat.add_assoc]

/-- Count the last h cycles of each bin. The right endpoint is excluded,
so there is no rounding loss even on a coarse grid. -/
theorem phase_count (r : ScanRun m j) {h : ℝ} (hh : 0 ≤ h) :
    (∑ k ∈ range m, if r.i ≤ k ∧ k < r.i+r.q*r.w ∧ 1-h ≤ r.cycle k then (1:ℝ) else 0)
      ≤ h*(↑(r.q*r.w):ℝ) := by
  let g (k : ℕ) := if r.i ≤ k ∧ k < r.i+r.q*r.w ∧ 1-h ≤ r.cycle k then (1:ℝ) else 0
  have h0 (k : ℕ) (hk : ¬(r.i ≤ k ∧ k < r.i+r.q*r.w)) : g k = 0 := by
    unfold g
    rw [ite_eq_right (fun he => hk ⟨he.1,he.2.1⟩)]
  have hs : ∑ k ∈ range r.i, g k = 0 :=
    sum_eq_zero fun k hk => h0 k (fun he => not_lt_of_ge he.1 (mem_range.mp hk))
  have he := sum_subset (range_mono r.fit) (f := g)
    (fun k _ hk => h0 k (fun he => hk (mem_range.mpr he.2)))
  change ∑ k ∈ range m, g k ≤ _
  rw [← he,sum_range_add,hs,zero_add,cycle_blocks]
  refine (sum_le_card_nsmul _ _ (h*r.w) ?_).trans_eq ?_
  · intro a ha
    refine le_trans (le_of_eq ?_) (cycle_last r.hw hh)
    refine sum_congr rfl fun k hk => ?_
    have h1 := Nat.mul_le_mul_right r.w (show a+1 ≤ r.q from mem_range.mp ha)
    rw [Nat.succ_mul] at h1
    have h2 := mem_range.mp hk
    have h3 : (r.i+a*r.w+k-r.i)%r.w = k := by
      rw [show r.i+a*r.w+k-r.i = k+a*r.w by omega,Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt h2]
    simp only [g,ScanRun.cycle,h3,show r.i ≤ r.i+a*r.w+k by omega,
      show r.i+a*r.w+k < r.i+r.q*r.w by omega,true_and]
  · rw [card_range,nsmul_eq_mul,Nat.cast_mul]
    ring

end OracleCount.PseudoRegular
