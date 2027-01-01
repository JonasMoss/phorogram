module

public import RegularSecond.Share.PlugIn

/-! # A geometric list of numbers of bins is coarse

The list $\lceil(1+n^{-1/12})^j\rceil$, $j<n$. -/

open Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- $\lceil(1+n^{-1/12})^j\rceil$ for j < n. -/
def geometricList (n : ℕ) : Finset ℕ :=
  (Finset.range n).image fun j => ⌈(1 + (n:ℝ) ^ (-(1 / 12) : ℝ)) ^ j⌉₊

/-- Powers of 1+q in an interval with ratio 1+u have exponents in an interval of length u/q. -/
theorem power_count {q u a : ℝ} (hq : 0 < q) (hu : 0 ≤ u) (ha : 0 < a) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, a ≤ (1 + q) ^ j ∧ (1 + q) ^ j ≤ a * (1 + u)) : (J.card : ℝ) ≤ u / q + 1 := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.card_empty, Nat.cast_zero]; positivity
  set i := J.min' hne
  have hi := (hJ i (J.min'_mem hne)).1
  have hsub : J ⊆ Finset.Icc i (i + ⌊u / q⌋₊) := by
    intro j hj
    have h1 : i ≤ j := J.min'_le j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
    refine Finset.mem_Icc.mpr ⟨h1, Nat.add_le_add_left (Nat.le_floor ?_) i⟩
    have h2 := (hJ _ hj).2
    have h3 : a * (1 + q) ^ d ≤ a * (1 + u) := by
      rw [pow_add] at h2
      exact (mul_le_mul_of_nonneg_right hi (by positivity)).trans h2
    have h4 := le_of_mul_le_mul_left h3 ha
    have h5 := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ q) d
    rw [le_div_iff₀ hq]; linarith
  have h := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h
  have h' : (J.card : ℝ) ≤ ⌊u / q⌋₊ + 1 := by exact_mod_cast (by omega : J.card ≤ ⌊u / q⌋₊ + 1)
  linarith [Nat.floor_le (show 0 ≤ u / q by positivity)]

/-- In the range of the menu x is large. -/
theorem range_large : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, (n:ℝ) ^ (1 / 3 : ℝ) / log n ≤ x →
    1 ≤ x ∧ 1 ≤ (n:ℝ) ^ (-(1 / 12) : ℝ) * x := by
  filter_upwards [Share.log_small one_pos (by norm_num : (0:ℝ) < 1 / 4), eventually_log_ge 1,
    eventually_ge_atTop 1] with n h1 h2 h3 x hx
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h3
  have hn : (0:ℝ) < n := by linarith
  rw [one_mul] at h1
  have k1 : (n:ℝ) ^ (1 / 12 : ℝ) ≤ x := by
    refine le_trans ?_ hx
    rw [le_div_iff₀ (by linarith)]
    calc _ ≤ (n:ℝ) ^ (1 / 12 : ℝ) * (n:ℝ) ^ (1 / 4 : ℝ) := by gcongr
      _ = _ := by rw [← rpow_add hn]; norm_num
  refine ⟨(one_le_rpow hn1 (by norm_num)).trans k1, ?_⟩
  calc (1:ℝ) = (n:ℝ) ^ (-(1 / 12) : ℝ) * (n:ℝ) ^ (1 / 12 : ℝ) := by rw [← rpow_add hn]; norm_num
    _ ≤ _ := by gcongr

/-- **The geometric list is coarse.** -/
theorem geometric_coarse : CoarseList geometricList := by
  constructor
  · refine ⟨2, two_pos, ?_⟩
    filter_upwards [range_large, Share.log_small one_pos (by norm_num : (0:ℝ) < 1 / 3),
      eventually_ge_atTop 1] with n h1 h2 h3 x hx hx'
    obtain ⟨x1, x2⟩ := h1 x hx
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h3
    have hn : (0:ℝ) < n := by linarith
    set q := (n:ℝ) ^ (-(1 / 12) : ℝ) with hq'
    have hq : 0 < q := by positivity
    obtain ⟨j, j1, j2⟩ := exists_nat_pow_near x1 (by linarith : 1 < 1 + q)
    have hj : j < n := by
      have a1 : x ≤ (n:ℝ) ^ (2 / 3 : ℝ) := by
        refine hx'.trans ?_
        calc _ ≤ (n:ℝ) ^ (1 / 3 : ℝ) * (1 * (n:ℝ) ^ (1 / 3 : ℝ)) := by gcongr
          _ = _ := by rw [one_mul, ← rpow_add hn]; norm_num
      have a2 := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ q) j
      have a3 : q * (n:ℝ) ^ (3 / 4 : ℝ) = (n:ℝ) ^ (2 / 3 : ℝ) := by
        rw [hq', ← rpow_add hn]; norm_num
      have a4 : (j:ℝ) * q < (n:ℝ) ^ (3 / 4 : ℝ) * q := by
        rw [mul_comm ((n:ℝ) ^ (3 / 4 : ℝ)) q, a3]; linarith
      have a5 := lt_of_mul_lt_mul_right a4 hq.le
      have a6 : (n:ℝ) ^ (3 / 4 : ℝ) ≤ n := by
        calc _ ≤ (n:ℝ) ^ (1:ℝ) := rpow_le_rpow_of_exponent_le hn1 (by norm_num)
          _ = _ := rpow_one _
      exact_mod_cast a5.trans_le a6
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj), ?_⟩
    have b1 := Nat.le_ceil ((1 + q) ^ j)
    have b2 := (Nat.ceil_lt_add_one (show 0 ≤ (1 + q) ^ j by positivity)).le
    rw [pow_succ] at j2
    have b3 : (1 + q) ^ j * q ≤ x * q := by gcongr
    rw [abs_le]
    constructor <;> nlinarith
  · intro κ hκ
    filter_upwards [range_large, Share.plugError_small (by norm_num : (0:ℝ) < 1 / 8),
      Share.log_small one_pos hκ, eventually_log_ge 1, eventually_ge_atTop 1,
      (tendsto_natCast_rpow (show 0 < κ / 2 by positivity)).eventually_ge_atTop 17,
      Share.log_small one_pos (show 0 < κ / 2 by positivity)] with n h1 h2 _ h4 h5 h6 h7 x hx _
    obtain ⟨x1, x2⟩ := h1 x hx
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h5
    have hn : (0:ℝ) < n := by linarith
    have hr : plugError n = (n:ℝ) ^ (-(1 / 12) : ℝ) * (log n) ^ (1 / 4 : ℝ) := rfl
    set q := (n:ℝ) ^ (-(1 / 12) : ℝ)
    have hq : 0 < q := by positivity
    have hL : 1 ≤ (log n) ^ (1 / 4 : ℝ) := one_le_rpow h4 (by norm_num)
    have hL' : (log n) ^ (1 / 4 : ℝ) ≤ log n := by
      calc _ ≤ (log n) ^ (1:ℝ) := rpow_le_rpow_of_exponent_le h4 (by norm_num)
        _ = _ := rpow_one _
    set r := plugError n
    have hqr : q ≤ r := by rw [hr]; exact le_mul_of_one_le_right hq.le hL
    have hr0 : 0 < r := hq.trans_le hqr
    set J := (Finset.range n).filter fun j : ℕ => |((⌈(1 + q) ^ j⌉₊ : ℕ) : ℝ) - x| ≤ r * x
    have hcard : ((geometricList n).filter fun s : ℕ => |(s:ℝ) - x| ≤ r * x).card ≤ J.card := by
      rw [geometricList, Finset.filter_image]
      exact Finset.card_image_le
    have hJ := power_count hq (by positivity : 0 ≤ 16 * r)
      (show 0 < x * (1 - 2 * r) from mul_pos (by linarith) (by linarith)) J fun j hj => by
        have a1 := abs_le.mp (Finset.mem_filter.mp hj).2
        have b1 := Nat.le_ceil ((1 + q) ^ j)
        have b2 := (Nat.ceil_lt_add_one (show 0 ≤ (1 + q) ^ j by positivity)).le
        have b3 : q * x ≤ r * x := by gcongr
        have b4 : 0 ≤ r * x := by positivity
        have b5 : r * (r * x) ≤ 1 / 8 * (r * x) := by gcongr
        constructor
        · linarith
        · nlinarith
    have e : 16 * r / q = 16 * (log n) ^ (1 / 4 : ℝ) := by rw [hr]; field_simp
    rw [e] at hJ
    rw [one_mul] at h7
    calc _ ≤ (J.card : ℝ) := by exact_mod_cast hcard
      _ ≤ 17 * log n := by linarith
      _ ≤ (n:ℝ) ^ (κ / 2) * (n:ℝ) ^ (κ / 2) := by gcongr
      _ = _ := by rw [← rpow_add hn]; congr 1; ring

end OracleCount.RegularSecond
