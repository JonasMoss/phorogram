module
public import GridCounts.TieMinimum
import Mathlib.Tactic

/-! # A rise in width before a long bin

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Without a qualifying rise, each step backwards loses at most H in width.
The preceding N bins would then already use the full span allowance.
-/

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem Route.width_rise {S : Set ℝ} {r D H Z : ℝ} {y : ℕ → ℝ} {m N k : ℕ}
    (hy : Route S 0 r y m) (hD : 0 < D) (hH : 0 < H) (hN : 0 < N)
    (hHN : H*(N+1:ℝ) ≤ D/2) (hZ : Z ≤ N*D/2) (hnk : N ≤ k) (hk : k < m)
    (hw : D < y (k+1)-y k) (hz : y (k+1)-y (k-N) ≤ Z) :
    ∃ a : ℕ, k-N ≤ a ∧ a < k ∧ H ≤ y (a+2)-y (a+1) ∧
      y (a+1)-y a + 3*H/4 ≤ y (a+2)-y (a+1) := by
  by_contra! h
  let w (a : ℕ) := y (a+1)-y a
  have step (a : ℕ) (ha : k-N ≤ a) (hak : a < k) : w (a+1) ≤ w a + H := by
    unfold w
    rcases lt_or_ge (y (a+2)-y (a+1)) H with hs|hs
    · linarith only [hs,hy.inc a (hak.trans hk)]
    · linarith only [h a ha hak hs,hH]
  have back (n : ℕ) (hn : n ≤ N) : D < w (k-n) + H*n := by
    induction n with
    | zero => simpa [w] using hw
    | succ n ih =>
      have hs := step (k-(n+1)) (by omega) (by omega)
      rw [show k-(n+1)+1 = k-n by omega] at hs
      rw [Nat.cast_succ]
      linarith only [hs,ih (by omega)]
  have wide (a : ℕ) (ha : a ∈ Ico (k-N) k) : D/2 ≤ w a := by
    obtain ⟨hl,hr⟩ := mem_Ico.mp ha
    have hs := back (k-a) (by omega)
    rw [show k-(k-a) = a by omega] at hs
    have hn : ((k-a:ℕ):ℝ) ≤ N := by exact_mod_cast (show k-a ≤ N by omega)
    linarith only [hs,mul_le_mul_of_nonneg_left hn hH.le,hH,hHN]
  have hsum := sum_le_sum wide
  have hstart : k-N < k := by omega
  unfold w at hsum
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show k-(k-N) = N by omega,
    sum_Ico_sub y hstart.le] at hsum
  linarith only [hsum,hZ,hz,hD,hw]

end OracleCount.GridCone
