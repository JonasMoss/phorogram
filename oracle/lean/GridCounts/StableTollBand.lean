module
public import GridCounts.StableTollPad
import Mathlib.Tactic

/-! # The exact price loss between two knot scales

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The averaged window gain has a nonnegative increment at each length. It is
the sum over all starts and cuts times an explicit inverse cubic weight.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {r v P d e D M B : ℝ} {W : ℝ → ℝ}
    {x : ℕ → ℝ} {j m a b i k K N : ℕ} {I J : Finset ℕ}
variable {F : ℕ → ℕ → ℝ} {U : ℕ → ℝ} {L n : ℕ}

def tollAverage (j N : ℕ) (F : ℕ → ℕ → ℝ) (K : ℕ) :=
  2*(∑ i ∈ range (K+1), tollWindows j N F i)/((K:ℝ)*(K+1))

/-- Total weighted split cost at lengths k+1 through n inclusive. -/
def tollBand (j N : ℕ) (F : ℕ → ℕ → ℝ) (k n : ℕ) :=
  ∑ i ∈ Finset.Ico k n, 2*tollSplits j N F (i+1)/((i:ℝ)*(i+1)*(i+2))

theorem tollAverage.step (hf : ∀ i ≤ j, F i i = 0) (hi : 0 < i) (hN : i+1 ≤ N) :
    tollAverage j N F (i+1) - tollAverage j N F i =
      2*tollSplits j N F (i+1)/((i:ℝ)*(i+1)*(i+2)) := by
  rw [tollSplits.eq hf hN]
  unfold tollAverage
  rw [sum_range_succ _ (i+1),Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
    show (i:ℝ)+1+1 = i+2 by ring]
  field_simp
  ring

theorem tollBand.eq (hf : ∀ i ≤ j, F i i = 0) (hk : 0 < k) (hkn : k ≤ n) (hn : n ≤ N) :
    tollBand j N F k n = tollAverage j N F n - tollAverage j N F k := by
  rw [← sum_Ico_sub (tollAverage j N F) hkn]
  exact sum_congr rfl fun i hi => (tollAverage.step hf
    (hk.trans_le (mem_Ico.mp hi).1) ((mem_Ico.mp hi).2.trans_le hn)).symm

theorem tollWindows.linear (U : ℕ → ℝ) (hK : K ≤ N) :
    tollWindows j N (fun a b => U b - U a) K = K*(U j-U 0) := by
  let V i := U (tollPad j N i)
  have he := sum_range_add V K (N+j)
  rw [Nat.add_comm K (N+j),sum_range_add V (N+j) K] at he
  have h₁ : ∑ i ∈ range K, V i = K*U 0 := by
    rw [← nsmul_eq_mul,← card_range K,← sum_const]
    simp only [card_range]
    exact sum_congr rfl fun i hi => by
      simp [V,tollPad,Nat.sub_eq_zero_of_le ((mem_range.mp hi).le.trans hK)]
  have h₂ : ∑ i ∈ range K, V (N+j+i) = K*U j := by
    rw [← nsmul_eq_mul,← card_range K,← sum_const]
    simp only [card_range]
    exact sum_congr rfl fun i _ => by
      simp [V,tollPad,min_eq_right (by omega : j ≤ N+j+i-N)]
  have h₃ : ∑ i ∈ range (N+j), V (K+i) = ∑ i ∈ range (N+j), V (i+K) := by
    exact sum_congr rfl fun i _ => by rw [Nat.add_comm]
  change ∑ i ∈ range (N+j), (V (i+K)-V i) = _
  rw [sum_sub_distrib]
  linarith only [he,h₁,h₂,h₃]

theorem tollAverage.linear (U : ℕ → ℝ) (hK : 0 < K) (hn : K ≤ N) :
    tollAverage j N (fun a b => U b - U a) K = U j-U 0 := by
  have he : 2*(∑ i ∈ range (K+1), tollWindows j N (fun a b => U b - U a) i) =
      K*(K+1:ℝ)*(U j-U 0) := by
    clear hK
    induction K with
    | zero => simp [tollWindows]
    | succ k ih =>
      rw [sum_range_succ _ (k+1),mul_add,ih (Nat.le_of_succ_le hn),tollWindows.linear U hn]
      push_cast
      ring
  rw [tollAverage,he]
  field_simp

end OracleCount.GridCone
