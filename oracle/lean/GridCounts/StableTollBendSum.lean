module
public import GridCounts.StableTollBend
import Mathlib.Tactic

/-! # From a sum of second differences to every winning endpoint

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The future slope bound persists for a fixed number of knots,
including the terminal repeats of a short route.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {G : ℕ → ℝ} {j K i a b d m n : ℕ} {C : ℝ}
variable {S : Set ℝ} {l r v H D e : ℝ} {x : ℕ → ℝ} {W : ℝ → ℝ}
variable {p s : ℕ} {y : ℕ → ℝ}
variable {F : ℝ → ℝ → ℝ} {k : ℕ}
variable {ρ M : ℝ}
variable {t A ε : ℝ} {N : ℕ}

/-- A large second difference at a winning endpoint persists to its
right. Repeat the terminal value when the endpoint is near the end. -/
theorem tollPeak.bend (h : tollPeak (tollGain S 0 x (fee W id v)) j (C/8) i b)
    (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite) (hC : 0 < C)
    (hab : b ≤ a) :
    tollBend S W x v b ≤ tollBend S W x v (min a j) + C/4*↑(a-b) := by
  have hb := le_min hab h.2.1
  have hm := (h.2.2 (min a j) (h.1.trans hb) (min_le_right ..)).1
  have hg := hx.toll_gain_mono hs hb (min_le_right ..) (fee W id (2*v))
  have ht := mul_le_mul_of_nonneg_left
    (Nat.cast_le (α:=ℝ) |>.mpr (min_le_left a j)) hC.le
  unfold tollBend
  rw [Nat.cast_sub hab]
  linarith only [hm,hg,ht]

theorem tollPeak.bend_sum (h : tollPeak (tollGain S 0 x (fee W id v)) j (C/8) i b)
    (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite) (ox : BestPath S (fee W id 0) x j)
    (hC : 0 < C) (hK : (K:ℝ)*C ≤ 2*H) (hN : j+K ≤ N)
    (hg : ∑ a ∈ range (N+1), tollBend S W x v (min a j) ≤ (K:ℝ)*H/2) (hk : 0 < K) :
    tollBend S W x v b ≤ H := by
  let I := Finset.Ico b (b+K)
  have hb := h.2.1
  have hi : I ⊆ range (N+1) := by
    intro a ha
    have ha' := (mem_Ico.mp ha).2
    exact mem_range.mpr (by omega)
  have hstep (a : ℕ) (ha : a ∈ I) :
      tollBend S W x v b - H/2 ≤ tollBend S W x v (min a j) := by
    obtain ⟨hl,hr⟩ := mem_Ico.mp ha
    have ht := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α:=ℝ) |>.mpr (show a-b ≤ K by omega)) hC.le
    linarith only [h.bend hx hs hC hl,ht,hK]
  have hsum := (sum_le_sum hstep).trans ((sum_le_sum_of_subset_of_nonneg hi
    (fun a _ _ => hx.toll_bend_nonneg hs ox (min_le_right a j) v)).trans hg)
  rw [sum_const,nsmul_eq_mul,show I.card = K by simp [I]] at hsum
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr hk)
  linarith only [hsum]

theorem Route.toll_bend_sum (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (ox : BestPath S (fee W id 0) x j) (v : ℝ) (N : ℕ) :
    0 ≤ ∑ a ∈ range (N+1), tollBend S W x v (min a j) :=
  sum_nonneg fun _ _ => hx.toll_bend_nonneg hs ox (min_le_right ..) v

end OracleCount.GridCone
