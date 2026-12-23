import LinearTime.Scan
import LinearTime.DP
import LinearTime.Tables

/-! Table work in the unit-cost arithmetic model. Each entry is tabulated
once, so looking up a prefix, coefficient, parent, or inverse entry costs
one indexed read. These counts describe the schedule, not evaluation by
the Lean kernel. -/
open OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk
noncomputable section
namespace LinearTime

/-- Visit all candidates even when the first score already wins. -/
def pilotWork (n : ℕ) (W : Summary) :=
  (∑ j ∈ Finset.range (top n+1), (level n (finest n) (2^j) W).2) +
  ∑ i ∈ Finset.range (finest n+1), (coef n W i).2

/-- Setup, scatter, table work, nodal evaluations and three running prefixes.
A single prefix update advances all three sums. -/
def setup (n : ℕ) (W : Summary) :=
  let M := finest n
  let G := cells n
  (top n+1) + (M+G+1) + n + pilotWork n W + (G+1)*(M+1) + G

def run (n : ℕ) (X : Fin n → ℝ) : Bins × ℕ :=
  let G := cells n
  let data := scatter (finest n) G n X
  let q := tablePilot n data.1
  let P := fun j => ∑ k ∈ Finset.range j, data.2 k / n
  let dp := optimize G (lookup G P (accumulate area G q) (accumulate energy G q))
  (dp.1,setup n data.1 + dp.2)

theorem run_eq (n : ℕ) (X : Fin n → ℝ) : (run n X).1 = estimate n X := by
  simp only [run,scatter_eq]
  simp only [tablePilot_eq, (optimize_ok _ _).1]
  rfl

theorem run_work (n : ℕ) (X : Fin n → ℝ) :
    (run n X).2 ≤ setup n (sums (finest n) X) + (scanned (cells n) + cells n) := by
  simp only [run,scatter_eq]
  exact Nat.add_le_add_left (optimize_ok _ _).2 _

theorem level_le {M J : ℕ} (hm : 0 < M) (hj : J ≤ M) :
    levelWork M J ≤ 20*M^2 := by
  have h₁ : J+1 ≤ 2*M := by omega
  have h₂ : J+(J+1) ≤ 3*M := by omega
  unfold levelWork sweeps
  nlinarith [Nat.mul_le_mul h₁ h₂]

theorem pilotWork_le (n : ℕ) (W : Summary) :
    pilotWork n W ≤ 26*(cells n)^2 := by
  let M := finest n
  let L := top n+1
  have hm : 0 < M := finest_pos _
  have hl : 1 ≤ L := Nat.succ_pos _
  have h₁ : (∑ j ∈ Finset.range L, (level n M (2^j) W).2) ≤ L*(20*M^2) := by
    have h (j : ℕ) (hj : j ∈ Finset.range L) : (level n M (2^j) W).2 ≤ 20*M^2 := by
      rw [level_eq n M (by positivity)]
      exact level_le hm (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    simpa only [Finset.sum_const,Finset.card_range,smul_eq_mul] using Finset.sum_le_sum h
  have h₂ : (∑ i ∈ Finset.range (M+1), (coef n W i).2) = (M+1)*(3*M) := by
    have h (i : ℕ) (hi : i ∈ Finset.range (M+1)) : (coef n W i).2 = 3*M := by
      rw [coef_eq n W (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    rw [Finset.sum_congr rfl h,Finset.sum_const,Finset.card_range,smul_eq_mul]
  unfold pilotWork
  refine (Nat.add_le_add h₁ h₂.le).trans ?_
  change _ ≤ 26*(L*M)^2
  have h₃ : M ≤ L*M := Nat.le_mul_of_pos_left _ hl
  have h₄ : L ≤ L^2 := by nlinarith
  nlinarith only [Nat.mul_le_mul_right (M^2) h₄,Nat.pow_le_pow_left h₃ 2,
    show M ≤ M^2 by nlinarith]

theorem log_bound (k : ℕ) : (k+1)^2 ≤ 4*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases hk : k ≤ 1
    · interval_cases k <;> decide
    rw [pow_succ 2]
    nlinarith

theorem finest_cube {n : ℕ} (hn : 1 ≤ n) : (finest n)^3 ≤ n := by
  have h := pow_le_pow_left₀ (by positivity) (top_le hn) 3
  rw [← Real.rpow_mul_natCast (by positivity)] at h
  norm_num at h
  unfold finest
  exact_mod_cast h

theorem square_bound {n : ℕ} (hn : 1 ≤ n) : (cells n)^2 ≤ 4*n := by
  rw [cells,mul_pow]
  calc
    _ ≤ 4*finest n * (finest n)^2 :=
      Nat.mul_le_mul_right _ (log_bound (top n))
    _ = 4*(finest n)^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (finest_cube hn)

theorem scanned_le (G : ℕ) : scanned G ≤ G^2 := by
  have h (j : ℕ) (hj : j ∈ Finset.range G) : j+1 ≤ G := Finset.mem_range.mp hj
  simpa only [scanned,Finset.sum_const,Finset.card_range,smul_eq_mul,sq] using
    Finset.sum_le_sum h

/-- A deterministic bound, including sample processing and backtracking. -/
theorem linear {n : ℕ} (hn : 1 ≤ n) (X : Fin n → ℝ) :
    (run n X).2 ≤ 161*n := by
  refine (run_work n X).trans ?_
  have hm : finest n ≤ cells n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hl : top n+1 ≤ cells n := Nat.le_mul_of_pos_right _ (finest_pos n)
  have hg := cells_pos n
  have hprod := Nat.mul_le_mul_left (cells n+1) (Nat.succ_le_succ hm)
  unfold setup
  dsimp only
  nlinarith [pilotWork_le n (sums (finest n) X),square_bound hn,scanned_le (cells n)]

end LinearTime
