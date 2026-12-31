module
public import GridCounts.StableTollInteriorRate
import Mathlib.Tactic

/-! # Continuing a signed optimum along reference knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
In a contributing third block, try N disjoint continuations of
length K / N. If all fail at an eighth of the barrier, the gain
on the third block pays for N copies of that barrier up to a factor eight.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y z : ℕ → ℝ} {j m n a b c d : ℕ} {N : Finset ℝ}
variable {u h ε q L t : ℝ} {k K : ℕ} {p : Path × Path}

def tollFollow (G : ℕ → ℝ) (K N i : ℕ) (B : ℝ) : Prop :=
  ∃ d, (i+2)*K ≤ d ∧ d + K/N ≤ (i+3)*K ∧ G (d + K/N) - G d ≤ B/8

theorem toll_follow_loss {G : ℕ → ℝ} {i N : ℕ} {B H : ℝ}
    (hm : ∀ a b, a ≤ b → b ≤ j → G a ≤ G b)
    (hj : (i+3)*K ≤ j) (hH : 0 ≤ H) (hn : ¬ tollFollow G K N i B) :
    (N:ℝ)*max 0 (B-H) ≤ 8*(G ((i+3)*K) - G ((i+2)*K)) := by
  let d (a : ℕ) := (i+2)*K + a*(K/N)
  have hle : d N ≤ (i+3)*K := by
    unfold d
    rw [show i+3 = i+2+1 by omega,Nat.succ_mul (i+2)]
    exact Nat.add_le_add_left (Nat.mul_div_le K N) _
  have h₀ : d 0 = (i+2)*K := by simp [d]
  have h (a : ℕ) (ha : a ∈ range N) : max 0 (B-H) ≤ 8*(G (d (a+1)) - G (d a)) := by
    have h₁ : d (a+1) ≤ (i+3)*K := le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (mem_range.mp ha)) _) hle
    have h₂ : d (a+1) = d a + K/N := by simp only [d,Nat.succ_mul,Nat.add_assoc]
    have h₃ : B/8 < G (d (a+1)) - G (d a) :=
      lt_of_not_ge fun h => hn ⟨d a,Nat.le_add_right _ _,h₂ ▸ h₁,by rwa [← h₂]⟩
    have h₄ := hm (d a) (d (a+1)) (by rw [h₂]; exact Nat.le_add_right ..) (h₁.trans hj)
    exact max_le (by linarith only [h₄]) (by linarith only [h₃,hH])
  have ht := sum_le_sum h
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_range_sub (fun a => G (d a)),h₀] at ht
  linarith only [ht,hm _ _ hle hj]

def tollFollowTail (S : Set ℝ) (l : ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j K P N : ℕ) (v H : ℝ) :=
  let G := tollGain S l x (fee W id v)
  let T := fun i => tollBarrier S l W x j K i v
  ∑ i ∈ range (j/K) with (P ≤ i ∧ (i+3+P)*K < j) ∧ tollFollow G K N i (T i),
    max 0 (T i - H)

theorem Route.toll_follow_tail {P N : ℕ} {H : ℝ} (hx : Route S l r x j)
    (hs : (S ∩ Icc l r).Finite) (hH : 0 ≤ H) (W : ℝ → ℝ) (v : ℝ) :
    (N:ℝ)*(tollInterior S l W x j K P v H - tollFollowTail S l W x j K P N v H) ≤
      8*tollGain S l x (fee W id v) j := by
  let G := tollGain S l x (fee W id v)
  let D (i : ℕ) := G (tollBlock j K (i+1))
  have hm (a b : ℕ) (ha : a ≤ b) (hb : b ≤ j) : G a ≤ G b := hx.toll_gain_mono hs ha hb _
  have h₀ : 0 ≤ D 0 := by
    have hh := (hx.tollPrefix_min hs (P:=∅) (by simp [viaSites])
      (show tollBlock j K (0+1) ≤ j from min_le_right ..) (fee W id v)).2
    rw [tollPrefix_empty] at hh
    exact sub_nonneg.mpr hh
  have hr : 8*(D (j/K)-D 0) ≤ 8*G j :=
    mul_le_mul_of_nonneg_left ((sub_le_self _ h₀).trans (hm _ _ (min_le_right ..) le_rfl)) (by norm_num)
  refine le_trans ?_ hr
  unfold tollFollowTail tollInterior
  dsimp only
  rw [sum_filter,sum_filter,← sum_sub_distrib,mul_sum,← sum_range_sub D,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hh : 0 ≤ 8*(D (i+1)-D i) := mul_nonneg (by norm_num) (sub_nonneg.mpr
    (hm _ _ (by unfold tollBlock; gcongr; omega) (min_le_right ..)))
  by_cases hi : P ≤ i ∧ (i+3+P)*K < j
  · rw [ite_eq_left hi]
    split
    · simpa only [sub_self,mul_zero] using hh
    rename_i hn
    have hj : (i+3)*K ≤ j := (Nat.mul_le_mul_right _ (Nat.le_add_right _ P)).trans hi.2.le
    have hi' : (i+2)*K ≤ j := (Nat.mul_le_mul_right K (by omega : i+2 ≤ i+3)).trans hj
    rw [sub_zero]
    change _ ≤ 8*(G (min ((i+3)*K) j) - G (min ((i+2)*K) j))
    rw [min_eq_left hj,min_eq_left hi']
    exact toll_follow_loss hm hj hH (fun h => hn ⟨hi,h⟩)
  simp only [hi,false_and,ite_false,sub_zero,mul_zero]
  exact hh

end OracleCount.GridCone
