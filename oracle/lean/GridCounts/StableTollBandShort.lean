module
public import GridCounts.StableTollTrim
import Mathlib.Tactic

/-! # The short end of the weighted cut sum

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Group the positive-length windows by their starting residue. Even after
clamping, the closed intervals in a single class are disjoint.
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

theorem tollShort.windows (h : tollShort S W x j K v e) (hx : Route S 0 r x j)
    (he : 0 ≤ e) (hi : i ≤ K) (N : ℕ) :
    tollWindows j N (tollData S W x v) i ≤ (K+1:ℝ)*(e*|v|) := by
  let p := tollPad j N
  let I := (range (N+j)).filter fun a => p a < p (a+i)
  have h₁ : tollWindows j N (tollData S W x v) i =
      ∑ a ∈ I, tollLocal S W x (p a) (p (a+i)) v := by
    refine (sum_subset (filter_subset ..) ?_).symm
    intro a ha hn
    have hle : p a ≤ p (a+i) := tollPad.mono j N (Nat.le_add_right ..)
    have heq := hle.eq_or_lt.resolve_right fun ht => hn (mem_filter.mpr ⟨ha,ht⟩)
    unfold p at heq
    rw [heq]
    exact hx.toll_diag W v _ (min_le_right ..)
  rw [h₁]
  rcases Nat.eq_zero_or_pos i with rfl|hip
  · simp [I]
    positivity
  have hf (a : ℕ) (_ : a ∈ I) : a%(i+1) ∈ range (i+1) := mem_range.mpr
    (Nat.mod_lt _ (Nat.succ_pos _))
  rw [← sum_fiberwise_of_maps_to hf]
  have h₂ : ((i+1:ℕ):ℝ)*(e*|v|) ≤ (K+1:ℝ)*(e*|v|) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hi) (by positivity)
  refine le_trans ?_ h₂
  rw [← nsmul_eq_mul,← card_range (i+1),← sum_const,card_range]
  refine sum_le_sum fun k _ => ?_
  let T := I.filter fun a => a%(i+1) = k
  have hdis : tollFamily T id (fun a => a+i) (N+j+i) := tollFamily.phase hip
    (fun a ha => Nat.add_le_add_right (mem_range.mp (mem_filter.mp ha).1).le _) k
  have ht (a) (ha : a ∈ T) : p a < p (a+i) := (mem_filter.mp (mem_filter.mp ha).1).2
  apply h T p (fun a => p (a+i))
  · refine ⟨fun a ha => ⟨ht a ha,min_le_right ..⟩,?_⟩
    intro a ha b hb hn
    have h₃ := ht a ha
    have h₄ := ht b hb
    have h₅ := hdis.2 _ ha _ hb hn
    simp only [id,p,tollPad] at h₃ h₄ h₅ ⊢
    omega
  intro a _
  unfold p tollPad
  omega

theorem tollShort.average (h : tollShort S W x j K v e) (hx : Route S 0 r x j)
    (he : 0 ≤ e) (hK : 0 < K) (N : ℕ) :
    tollAverage j N (tollData S W x v) K ≤ 4*(e*|v|) := by
  have hs := sum_le_sum fun i (hi : i ∈ range (K+1)) =>
    h.windows hx he (Nat.le_of_lt_succ (mem_range.mp hi)) N
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hs
  unfold tollAverage
  refine (div_le_iff₀ (by positivity)).mpr ?_
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  linarith only [hs,mul_le_mul_of_nonneg_right hk (show 0 ≤ (K+1:ℝ)*(e*|v|) by positivity)]

end OracleCount.GridCone
