module

public import Intrinsic.Selected

open Filter Finset
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic.Dyadic

def level (n : ℕ) := max 1 (Nat.clog 8 n)
def K (n : ℕ) : ℝ := 2 ^ level n
def extra (n : ℕ) := level n / 4 + 1
def cells (n : ℕ) : ℕ := 2 ^ (level n + extra n)
abbrev Scale (n : ℕ) := Fin (level n)

variable {n : ℕ}
theorem level_pos (n : ℕ) : 0 < level n := by unfold level; omega
theorem Kpos (n : ℕ) : 0 < K n := by unfold K; positivity
theorem cells_pos (n : ℕ) : 0 < cells n := by unfold cells; positivity

theorem cube (n : ℕ) : (n:ℝ) ≤ K n ^ 3 := by
  unfold K
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num
  exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 8) n).trans
    (Nat.pow_le_pow_right (by decide : 0 < 8) (le_max_right 1 _))

theorem cube_upper (hn : 2 ≤ n) : K n ^ 3 ≤ 8 * n := by
  have h : level n = (Nat.clog 8 n).pred + 1 := by unfold level; rw [Nat.pred_eq_sub_one]; omega
  unfold K
  rw [← pow_mul, Nat.mul_comm, pow_mul,h,pow_succ,mul_comm]
  norm_num
  norm_cast
  simpa only [Nat.pred_eq_sub_one] using (Nat.pow_pred_clog_lt_self 8 hn).le

theorem level_top : Tendsto level atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_gt_atTop (8^b : ℕ)] with n hn
  by_contra! h
  have hc : Nat.clog 8 n ≤ b := (le_max_right 1 _).trans h.le
  exact hn.not_ge ((Nat.le_pow_clog (by decide : 1 < 8) n).trans
    (Nat.pow_le_pow_right (by decide) hc))

theorem K_top : Tendsto K atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp level_top

theorem small_card : Tendsto (fun n => (level n:ℝ) / K n) atTop (𝓝 0) := by
  simpa only [pow_one,Function.comp_def,K] using
    (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)).comp level_top

theorem small_mesh : Tendsto (fun n => K n / cells n) atTop (𝓝 0) := by
  have h : Tendsto extra atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [level_top.eventually (eventually_ge_atTop (4*b))] with n hn
    unfold extra; omega
  have T := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp h).inv_tendsto_atTop
  refine T.congr fun n => ?_
  simp [K,cells,pow_add]
  field_simp

def layout (i : Scale n) : Layout (Fin (cells n)) (1/cells n) :=
  Layout.regular (cells_pos n) (k := 2^i.val) (q := 2^(level n + extra n - i.val))
    (by rw [← pow_add,Nat.add_sub_of_le (by have := i.isLt; omega)]; rfl)
    (by exact Nat.le_self_pow (by have := i.isLt; omega) 2)

theorem count (i : Scale n) : ((layout i).k:ℝ) = 2^i.val := by
  change ((2^i.val:ℕ):ℝ) = _
  norm_cast

theorem total (n : ℕ) : (∑ i : Scale n, ((layout i).k:ℝ)) ≤ K n := by
  simp_rw [count]
  rw [Fin.sum_univ_eq_sum_range (fun i => (2:ℝ)^i)]
  unfold K
  linarith [geom_sum_mul (2:ℝ) (level n)]

def split (i : Scale n) := max 1 ((level n - i.val)/2)
def depth (i : Scale n) := i.val + split i

theorem depth_le (i : Scale n) : depth i ≤ level n := by
  unfold depth split; have := i.isLt; omega

theorem mandatory (i : Scale n) :
    2 ≤ (2:ℕ)^split i ∧ (2:ℕ)^depth i ∣ 2^level n ∧
    ((2:ℝ)^depth i)^2 ≤ 4*K n*(layout i).k ∧
    (1/(2:ℝ)^split i)^2 ≤ 4*(layout i).k/K n := by
  have := i.isLt
  refine ⟨Nat.le_self_pow (by unfold split; omega) 2, Nat.pow_dvd_pow _ (depth_le i), ?_, ?_⟩
  · rw [count, K, ← pow_mul, show (4:ℝ) = 2^2 by norm_num, ← pow_add, ← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    unfold depth split; omega
  · rw [count,K,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    unfold split; omega

end OracleCount.Intrinsic.Dyadic
