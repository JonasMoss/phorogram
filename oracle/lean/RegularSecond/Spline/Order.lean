module

public import RegularSecond.Select.Menu
public import RegularSecond.Select.Localize

/-! # Arithmetic of orders of magnitude

`Ord N x K a` says $0\le x\le KN^a$. -/

open Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Spline

variable {N x y K L a b c : ℝ} {m : ℕ}

/-- $0\le x\le KN^a$ -/
def Ord (N x K a : ℝ) : Prop := 0 ≤ x ∧ x ≤ K * N ^ a

namespace Ord

theorem coef (hN : 0 < N) (h : Ord N x K a) : 0 ≤ K :=
  nonneg_of_mul_nonneg_left (h.1.trans h.2) (by positivity)

theorem const (hK : 0 ≤ K) : Ord N K K 0 := ⟨hK, by simp⟩

theorem self (hN : 0 < N) (a : ℝ) : Ord N (N ^ a) 1 a := ⟨by positivity, by simp⟩

theorem base (hN : 0 < N) : Ord N N 1 1 := ⟨hN.le, by simp⟩

theorem mul (hN : 0 < N) (h : Ord N x K a) (h' : Ord N y L b) : Ord N (x * y) (K * L) (a + b) := by
  refine ⟨mul_nonneg h.1 h'.1, (mul_le_mul h.2 h'.2 h'.1 (h.1.trans h.2)).trans_eq ?_⟩
  rw [rpow_add hN]; ring

theorem pow (hN : 0 < N) (h : Ord N x K a) (k : ℕ) : Ord N (x ^ k) (K ^ k) (a * k) := by
  refine ⟨pow_nonneg h.1 k, (pow_le_pow_left₀ h.1 h.2 k).trans_eq ?_⟩
  rw [mul_pow, rpow_mul hN.le, rpow_natCast]

theorem sqrt (hN : 0 < N) (h : Ord N x K a) : Ord N (√x) (√K) (a / 2) := by
  refine ⟨sqrt_nonneg _, (sqrt_le_sqrt h.2).trans_eq ?_⟩
  rw [sqrt_mul (h.coef hN), sqrt_eq_rpow (N ^ a), ← rpow_mul hN.le]; congr 2; ring

theorem mono (hN : 1 ≤ N) (h : Ord N x K a) (hab : a ≤ b) : Ord N x K b :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hN hab)
    (h.coef (by linarith)))⟩

theorem add (hN : 1 ≤ N) (h : Ord N x K a) (h' : Ord N y L b) (hc : a ≤ c) (hc' : b ≤ c) :
    Ord N (x + y) (K + L) c := by
  have h1 := h.mono hN hc
  have h2 := h'.mono hN hc'
  exact ⟨add_nonneg h1.1 h2.1, by linarith [h1.2, h2.2, add_mul K L (N ^ c)]⟩

/-- The inverse of a number with a lower bound. -/
theorem inv (hN : 0 < N) (hK : 0 < K) (h : K * N ^ a ≤ x) : Ord N x⁻¹ K⁻¹ (-a) := by
  have : 0 < K * N ^ a := by positivity
  refine ⟨by have := this.trans_le h; positivity, (inv_anti₀ this h).trans_eq ?_⟩
  rw [mul_inv, rpow_neg hN.le]

end Ord

/-- Any power is beaten by a larger one. -/
theorem ord_small (K : ℝ) {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x, Ord n x K a → x ≤ ε * (n:ℝ) ^ b := by
  filter_upwards [(tendsto_natCast_rpow (sub_pos.mpr hab)).eventually_ge_atTop (K / ε),
    eventually_ge_atTop 1] with n h1 h2 x hx
  have hn : (0:ℝ) < n := by exact_mod_cast h2
  rw [div_le_iff₀ hε] at h1
  refine hx.2.trans ?_
  calc _ ≤ (n:ℝ) ^ (b - a) * ε * (n:ℝ) ^ a := by gcongr
    _ = ε * ((n:ℝ) ^ (b - a) * (n:ℝ) ^ a) := by ring
    _ = _ := by rw [← rpow_add hn]; congr 2; ring

/-- The number of cells is of order $n^{1/4}$. -/
theorem cells_ord {c : ℝ} (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, 0 < ⌈c * (n:ℝ) ^ (1/4 : ℝ)⌉₊ ∧
    Ord n (⌈c * (n:ℝ) ^ (1/4 : ℝ)⌉₊ : ℝ) (c + 1) (1 / 4) ∧
    Ord n (⌈c * (n:ℝ) ^ (1/4 : ℝ)⌉₊ : ℝ)⁻¹ c⁻¹ (-(1 / 4)) := by
  filter_upwards [eventually_ge_atTop 1] with n h
  have hn : (0:ℝ) < n := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ (n:ℝ) ^ (1/4 : ℝ) := one_le_rpow (by exact_mod_cast h) (by norm_num)
  refine ⟨Nat.ceil_pos.mpr (by positivity), ⟨by positivity, ?_⟩, Ord.inv hn hc (Nat.le_ceil _)⟩
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  linarith

/-- The menu is of order $n^{1/3}$ up to $n^{1/100}$. -/
theorem menu_ord : ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, 0 < m ∧
    Ord n (m : ℝ) 1 (1 / 3 + 1 / 100) ∧ Ord n (m : ℝ)⁻¹ 1 (-(1 / 3 - 1 / 100)) := by
  filter_upwards [eventually_ge_atTop 1, menu_ge (by norm_num : (1 / 3 - 1 / 100 : ℝ) < 1 / 3) 1,
    menu_pos, eventually_log_le 1 (by norm_num : (0:ℝ) < 1 / 100) one_pos] with n h h1 h2 h3 m hm
  have hn : (0:ℝ) < n := by exact_mod_cast h
  refine ⟨h2 m hm, ⟨by positivity, ?_⟩, by simpa using Ord.inv hn one_pos (h1 m hm)⟩
  rw [rpow_one] at h3
  refine hm.2.trans ?_
  calc _ ≤ (n:ℝ) ^ (1 / 3 : ℝ) * (1 * (n:ℝ) ^ (1 / 100 : ℝ)) := by gcongr
    _ = _ := by rw [rpow_add hn]; ring

end OracleCount.RegularSecond.Spline
