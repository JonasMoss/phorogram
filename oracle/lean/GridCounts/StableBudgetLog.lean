module
public import GridCounts.StableMarkMass
public import GridCounts.VisitRate
import Mathlib.Tactic

/-! # A dyadic bound on the logarithms of rescaled widths

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. Charge one unit per edge and one per dyadic threshold
strictly below its width. At any given scale only the count of
long edges enters.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Real Finset

variable {S : Set ℝ} {x : ℕ → ℝ} {j K : ℕ} {L R t z : ℝ}

private theorem budget_log (ht : 0 < t) (hz : 0 < z) (hK : z ≤ 2^K/t^2) :
    log (1+z*t^2) ≤ 1 + ∑ r ∈ range K, if (2:ℝ)^r/t^2 < z then (1:ℝ) else 0 := by
  obtain ⟨m,h₁,h₂⟩ := visit_last_scale (show 0 < 1/t^2 by positivity) z
  simp only [mul_one_div] at h₁ h₂
  have hm : m ≤ K := le_of_not_gt fun h => (h₂ K h).not_ge hK
  have hpow : 1 + z*t^2 ≤ (2:ℝ)^(m+1) := by
    rw [pow_succ (2:ℝ) m]
    linarith only [(le_div_iff₀ (by positivity)).mp h₁,one_le_pow₀ (n := m)
      (by norm_num : (1:ℝ) ≤ 2)]
  have hl := log_le_log (by positivity) hpow
  rw [log_pow] at hl
  have hu : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl' := hl.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  rw [mul_one,Nat.cast_add,Nat.cast_one,add_comm (m:ℝ)] at hl'
  refine hl'.trans (add_le_add le_rfl ?_)
  calc
    _ = ∑ _i ∈ range m, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ range m, if (2:ℝ)^i/t^2 < z then (1:ℝ) else 0 := by
      exact sum_le_sum fun i hi => by rw [ite_eq_left (h₂ i (Finset.mem_range.mp hi))]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hm) fun _ _ _ => by split <;> norm_num

theorem markBudget_dyadic (hx : Route S 0 L x j) (ht : 0 < t) (hL : L ≤ R)
    (hK : R ≤ (2:ℝ)^K/t^2) :
    markBudget t x j ≤ 2*j + ∑ r ∈ range K, ((longBins x j ((2:ℝ)^r/t^2)).card:ℝ) := by
  let B (r i : ℕ) := if (2:ℝ)^r/t^2 < x (i+1)-x i then (1:ℝ) else 0
  have he (r : ℕ) : (∑ i ∈ range j, B r i) = ((longBins x j ((2:ℝ)^r/t^2)).card:ℝ) := by
    unfold B longBins
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h (i : ℕ) (hi : i ∈ range j) : log (1+markWidth t x i) ≤ 1+∑ r ∈ range K, B r i := by
    have hij := Finset.mem_range.mp hi
    have hl := (hx.site hij.le).2.1
    have hr := (hx.site hij).2.2
    exact budget_log ht (sub_pos.mpr (hx.inc i hij)) (K := K) (by linarith only [hl,hr,hL,hK])
  have hb := sum_le_sum h
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,sum_comm] at hb
  simp_rw [he] at hb
  unfold markBudget
  linarith only [hb]

end OracleCount.GridCone
