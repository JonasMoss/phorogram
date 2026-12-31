module
public import GridCounts.StableTollRun
import Mathlib.Tactic

/-! # Every overlapping edge exchange on a long initial stretch is expensive

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The length of the stretch is a fixed fraction of the distance to the
selected endpoint plus the prescribed minimum scale.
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

theorem tollRun.low (h : tollRun S W x j K i b v C D ρ) (hC : 0 < C) (hρ : 0 < ρ)
    (hia : i ≤ a) (ha : a ≤ b) (hspan : (↑(a-i):ℝ) ≤ ρ*(↑(b-i)+K)) :
    C/32*(↑(b-i)+K) + (tollGain S 0 x (fee W id v) a - tollGain S 0 x (fee W id v) i) <
      pinToll S 0 (x i) (x b) (fee W id v) := by
  have hstep := (h.slope a hia ha).trans (mul_le_mul_of_nonneg_left hspan (by positivity))
  rw [show C/(32*ρ)*(ρ*(↑(b-i)+K)) = C/32*(↑(b-i)+K) by field_simp] at hstep
  linarith only [hstep,h.cost,show 0 ≤ C*K by positivity]

theorem tollRun.span (h : tollRun S W x j K i b v C D ρ) (hx : Route S 0 r x j)
    (hs : (S ∩ Icc 0 r).Finite) (hC : 0 < C) (hρ : 0 < ρ) :
    ρ*(↑(b-i)+K) < (↑(b-i):ℝ) := by
  by_contra! hn
  have h₁ := h.low hC hρ h.next.le le_rfl hn
  have h₂ := hx.slide_segment_part hs h.next.le h.peak.2.1
    (fun n _ hn => hx.mem _ (hn.trans h.peak.2.1)) (fee W id v)
  have h₃ := pathCost_add (fee W id v) x (Nat.zero_le i) h.next.le
  unfold pinToll tollGain at h₁
  linarith only [h₁,h₂,h₃,show 0 ≤ C/32*(↑(b-i)+K) by positivity]

theorem tollRun.pin (h : tollRun S W x j K i b v C D ρ) (hx : Route S 0 r x j)
    (hs : (S ∩ Icc 0 r).Finite) (hC : 0 < C) (hρ : 0 < ρ)
    (hia : i ≤ a) (hspan : (↑(a-i):ℝ) ≤ ρ*(↑(b-i)+K)) :
    C/32*(↑(b-i)+K) < pinToll S 0 (x a) (x b) (fee W id v) := by
  have hlt : a-i < b-i := Nat.cast_lt.mp (hspan.trans_lt (h.span hx hs hC hρ))
  have hab : a ≤ b := by omega
  exact lt_of_add_lt_add_right ((h.low hC hρ hia hab hspan).trans_le
    (hx.pinToll_later hs hia hab h.peak.2.1 W v))

theorem tollRun.cross (h : tollRun S W x j K i b v C D ρ) (hx : Route S 0 r x j)
    (hs : (S ∩ Icc 0 r).Finite) (hC : 0 < C) (hρ : 0 < ρ)
    (hia : i ≤ a) (hspan : (↑(a+1-i):ℝ) ≤ ρ*(↑(b-i)+K))
    (hy : Route S 0 (x b) y m) (oy : BestPath S (fee W id v) y m)
    (hk : k < m) (h₁ : x a < y (k+1)) (h₂ : y k < x (a+1)) :
    C/32*(↑(b-i)+K) < visitCrossFee (fee W id v) (x a) (x (a+1)) (y k) (y (k+1)) := by
  have hlt : a+1-i < b-i := Nat.cast_lt.mp (hspan.trans_lt (h.span hx hs hC hρ))
  have hab : a < b := by omega
  have h₃ := h.low hC hρ (Nat.le_succ_of_le hia) hab hspan
  rw [add_comm] at h₃
  exact lt_of_add_lt_add_left (h₃.trans_le (hx.toll_cross hs hia hab h.peak.2.1 hy oy hk h₁ h₂))

end OracleCount.GridCone
