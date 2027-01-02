module
public import GridCounts.StableTollBand
import Mathlib.Tactic

/-! # Recovering full savings from trimmed local intervals

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Shifting both ends inwards loses at most twice the trimming length
times full savings after summing over the starts.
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

/-- The two ends are allowed an error of m knots each. -/
def tollTrim (j N m : ℕ) (F : ℕ → ℕ → ℝ) (U : ℕ → ℝ) (P : ℝ) :=
  ∀ a K, K ≤ N →
    U (tollPad j N (a+(K-m))) - U (tollPad j N (a+m)) ≤
      F (tollPad j N a) (tollPad j N (a+K)) + P

theorem tollTrim.windows (ht : tollTrim j N m F U P) (hm : m ≤ N) (hK : K ≤ N)
    (hu : 0 ≤ U j-U 0) :
    K*(U j-U 0) ≤ tollWindows j N F K + ((N+j:ℝ)*P+2*m*(U j-U 0)) := by
  let V a b := U b - U a
  have he : tollWindows j N V (K-m) - tollWindows j N V m ≤
      tollWindows j N F K + ((N+j:ℝ)*P) := by
    have hsum : (N+j:ℝ)*P = ∑ _i ∈ range (N+j), P := by simp
    rw [hsum,tollWindows,tollWindows,tollWindows,← sum_sub_distrib,← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    unfold V
    linarith only [ht a K hK]
  unfold V at he
  rw [tollWindows.linear U ((Nat.sub_le K m).trans hK),tollWindows.linear U hm] at he
  have hk : (K:ℝ) ≤ ↑(K-m)+m := by exact_mod_cast (show K ≤ K-m+m by omega)
  linarith only [he,mul_le_mul_of_nonneg_right hk hu]

theorem tollTrim.average (ht : tollTrim j N m F U P) (hm : m ≤ N) (hN : 0 < N)
    (hu : 0 ≤ U j-U 0) :
    U j-U 0 ≤ tollAverage j N F N + 2*((N+j:ℝ)*P+2*m*(U j-U 0))/N := by
  let V a b := U b - U a
  let C := (N+j:ℝ)*P+2*m*(U j-U 0)
  have he : ∑ i ∈ range (N+1), tollWindows j N V i ≤
      (∑ i ∈ range (N+1), tollWindows j N F i) + (N+1:ℝ)*C := by
    rw [show (N+1:ℝ)*C = ∑ _i ∈ range (N+1), C by simp,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hle := Nat.le_of_lt_succ (mem_range.mp hi)
    exact (tollWindows.linear U hle).le.trans (ht.windows hm hle hu)
  calc
    _ = tollAverage j N V N := (tollAverage.linear U hN le_rfl).symm
    _ ≤ 2*((∑ i ∈ range (N+1), tollWindows j N F i) + (N+1:ℝ)*C)/((N:ℝ)*(N+1)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he zero_le_two) (by positivity)
    _ = _ := by
      change _ = tollAverage j N F N + 2*C/N
      rw [tollAverage]
      field_simp

theorem Route.toll_average_le (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (hK : 0 < K) (hn : K ≤ N) (W : ℝ → ℝ) (v : ℝ) :
    tollAverage j N (tollData S W x v) K ≤ tollGain S 0 x (fee W id v) j := by
  let U := tollGain S 0 x (fee W id v)
  have h₀ : 0 ≤ U 0 := hx.toll_gain_nonneg hs (Nat.zero_le _) _
  refine le_trans ?_ ((tollAverage.linear U (j:=j) hK hn).le.trans (sub_le_self _ h₀))
  unfold tollAverage
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => sum_le_sum fun a _ => ?_) zero_le_two) (by positivity)
  exact hx.toll_local_le hs (tollPad.mono j N (Nat.le_add_right a i)) (min_le_right ..) W v

theorem Route.toll_average_nonneg (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (K N : ℕ) (W : ℝ → ℝ) (v : ℝ) :
    0 ≤ tollAverage j N (tollData S W x v) K :=
  div_nonneg (mul_nonneg zero_le_two (sum_nonneg fun i _ => sum_nonneg fun a _ =>
    hx.toll_data_nonneg hs (tollPad.mono j N (Nat.le_add_right a i))
      (min_le_right ..) W v)) (by positivity)

end OracleCount.GridCone
