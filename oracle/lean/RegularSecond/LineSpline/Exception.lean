module

public import RegularSecond.LineSpline.ErrorBound
public import RegularSecond.LineSpline.Few

/-! # The few grids where `wave` is not small

There are at most $m_0^{13/20}$ of them near m₀. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.RegularSecond.Spline (Ord ord_small ords)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U : Set ℝ} {f v : ℝ → ℝ} {C c : ℝ} {m n : ℕ}

/-- The threshold for `wave` is `thr C c` times $n^{-1/6-1/100}$. -/
def thr (C c : ℝ) : ℝ := √(2 * C) * √(2 * C * c) + 1

open Classical in
/-- The exceptional grids. -/
def bad (v : ℝ → ℝ) (C c : ℝ) (n : ℕ) : Finset ℕ :=
  (window (pr v) (1 / 20) n).filter fun m =>
    thr C c * (n:ℝ) ^ (-(1 / 6 + 1 / 100) : ℝ) < |wave v (gap4 c n) m|

theorem mem_bad : m ∈ bad v C c n ↔ m ∈ window (pr v) (1 / 20) n ∧
    thr C c * (n:ℝ) ^ (-(1 / 6 + 1 / 100) : ℝ) < |wave v (gap4 c n) m| := by
  classical
  simp [bad]

theorem bad_card (D : Dens U f v C) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ((bad v C c n).card : ℝ) ≤ bestCount (pr v) n ^ (13 / 20 : ℝ) := by
  have hA := D.energy_pos
  have hC := D.mod.pos
  set A := ∫ x, v x ^ 2 with hAd
  have hA0 : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  set a := (slopeEnergy (pr v) / 6) ^ (1/3 : ℝ) with had
  have ha : 0 < a := by positivity
  filter_upwards [nums D hc, window_near hA (by norm_num : (1 / 20 : ℝ) < 1 / 4),
    ord_small (2 * A * (2 * C * c)) (a := 31 / 300 - 1 / 4 + 2 * (1 / 6 + 1 / 100))
      (b := 13 / 60) (ε := a ^ (13 / 20 : ℝ)) (by norm_num) (by positivity)] with n O h1 h2
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  set δ := gap4 c n
  have hδ : 0 < δ := O.pos
  set K := ⌈(n:ℝ) ^ (31 / 300 : ℝ)⌉₊
  have hp1 : 1 ≤ (n:ℝ) ^ (31 / 300 : ℝ) := one_le_rpow hn1 (by norm_num)
  have hK0 : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hK1 : (n:ℝ) ^ (31 / 300 : ℝ) ≤ K := Nat.le_ceil _
  have hK2 : (K:ℝ) ≤ 2 * (n:ℝ) ^ (31 / 300 : ℝ) := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ) ^ (31 / 300 : ℝ))).le
    linarith
  set t := (n:ℝ) ^ (-(1 / 6 + 1 / 100) : ℝ) with ht
  have ht0 : 0 < t := by positivity
  have hthr : √(2 * C * (1 / K)) * √(2 * C * δ) + t ≤ thr C c * t := by
    have o1 : Ord n ((K:ℝ)⁻¹) 1 (-(31 / 300)) := by
      simpa using Ord.inv hn one_pos (by rw [one_mul]; exact hK1)
    have k := Ord.const (N := (n:ℝ)) (show 0 ≤ 2 * C by positivity)
    have b3 := (((k.mul hn o1).sqrt hn).mul hn ((k.mul hn O.d).sqrt hn)).2
    rw [show (0 + -(31 / 300)) / 2 + (0 + -(1 / 4)) / 2 = (-(1 / 6 + 1 / 100) : ℝ) by norm_num,
      mul_one] at b3
    rw [thr, one_div]
    change √(2 * C * (K:ℝ)⁻¹) * √(2 * C * δ) ≤ _ * t at b3
    linarith
  have h3 := wave_few D.mod D.dom hδ O.le hK0 ht0 (bad v C c n) fun m hm => by
    obtain ⟨m1, m2⟩ := mem_bad.mp hm
    exact ⟨(O.menu m (O.close m (h1 m m1)).1).1, hthr.trans_lt m2⟩
  refine h3.trans ?_
  have o : Ord n (K * A * (2 * C * δ) / t ^ 2) (2 * A * (2 * C * c))
      (31 / 300 - 1 / 4 + 2 * (1 / 6 + 1 / 100)) := by
    refine ⟨by positivity, ?_⟩
    have b1 : 2 * C * δ ≤ 2 * C * c * (n:ℝ) ^ (-(1/4) : ℝ) := by
      rw [mul_assoc (2 * C)]; exact mul_le_mul_of_nonneg_left O.d.2 (by positivity)
    have e : (t ^ 2)⁻¹ = (n:ℝ) ^ (2 * (1 / 6 + 1 / 100) : ℝ) := by
      rw [ht, ← rpow_natCast, ← rpow_mul hn.le, ← rpow_neg hn.le]; congr 1; push_cast; ring
    rw [div_eq_mul_inv _ (t ^ 2), e, rpow_add hn, sub_eq_add_neg, rpow_add hn]
    calc _ ≤ (2 * (n:ℝ) ^ (31 / 300 : ℝ)) * A * (2 * C * c * (n:ℝ) ^ (-(1/4) : ℝ)) *
          (n:ℝ) ^ (2 * (1 / 6 + 1 / 100) : ℝ) := by gcongr
      _ = _ := by ring
  refine (h2 _ o).trans_eq ?_
  rw [bestCount_eq hA, mul_rpow ha.le (by positivity), ← rpow_mul hn.le]; norm_num

end OracleCount.RegularSecond.LineSpline
