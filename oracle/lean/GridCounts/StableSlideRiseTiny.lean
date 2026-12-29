module
public import GridCounts.TieMinimum
import Mathlib.Tactic

/-! # A rise in width across a string of tiny bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Follow the bins of width at least b. Without a qualifying rise, each increase
to a width above D/2 is at most F. The horizontal span pays for these increases.
-/

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem Route.width_rise_over_tiny {S : Set ℝ} {r D F b : ℝ} {y : ℕ → ℝ} {m i k : ℕ}
    (hy : Route S 0 r y m) (hD : 0 < D) (hF : 0 < F) (hb : 0 < b)
    (hik : i < k) (hk : k < m) (hi : b ≤ y (i+1)-y i) (hsmall : y (i+1)-y i ≤ D/2)
    (hw : D < y (k+1)-y k) (hz : 4*F*(y (k+1)-y i) ≤ D^2) :
    ∃ a c : ℕ, i ≤ a ∧ a < c ∧ c ≤ k ∧ b ≤ y (a+1)-y a ∧
      (∀ u, a < u → u < c → y (u+1)-y u < b) ∧ F ≤ y (c+1)-y c ∧
      y (a+1)-y a + 3*F/4 ≤ y (c+1)-y c := by
  by_contra h
  have bound (j : ℕ) (hij : i ≤ j) (hjk : j ≤ k) :
      D*(y (j+1)-y j) ≤ D^2/2 + 2*F*(y (j+1)-y i) := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases le_or_gt (y (j+1)-y j) (D/2) with hs|hs
      · have ht := hy.mono (show i ≤ m by omega) (show j+1 ≤ m by omega) (show i < j+1 by omega)
        linarith only [mul_le_mul_of_nonneg_left hs hD.le,
          mul_nonneg hF.le (sub_nonneg.mpr ht.le)]
      have hij' : i < j := hij.lt_of_ne (by rintro rfl; exact hs.not_ge hsmall)
      let V := (Ico i j).filter fun a => b ≤ y (a+1)-y a
      have hn : V.Nonempty := ⟨i,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,hij'⟩,hi⟩⟩
      let a := V.max' hn
      obtain ⟨ha,ha'⟩ := mem_filter.mp (max'_mem V hn)
      obtain ⟨hia,haj⟩ := mem_Ico.mp ha
      have htiny (u : ℕ) (hau : a < u) (huj : u < j) : y (u+1)-y u < b := by
        by_contra! hu
        exact hau.not_ge (le_max' V u (mem_filter.mpr
          ⟨mem_Ico.mpr ⟨hia.trans hau.le,huj⟩,hu⟩))
      have hr : y (j+1)-y j ≤ y (a+1)-y a + F := by
        by_contra! hr
        exact h ⟨a,j,hia,haj,hjk,ha',htiny,by linarith only [hr,ha',hb],
          by linarith only [hr,hF]⟩
      have ht := hy.mono.monotoneOn (show a+1 ≤ m by omega) (show j ≤ m by omega) haj
      linarith only [ih a haj hia (haj.le.trans hjk),mul_le_mul_of_nonneg_left hr hD.le,
        mul_le_mul_of_nonneg_left hs.le hF.le,mul_le_mul_of_nonneg_left ht hF.le]
  linarith only [bound k hik.le le_rfl,hz,mul_lt_mul_of_pos_left hw hD]

end OracleCount.GridCone
