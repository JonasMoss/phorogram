module

public import PseudoRegular.PhaseSupport
import Mathlib.Tactic

noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open Finset
variable {m j : ℕ}

private def before (i k : ℕ) : ℝ := if k < i then 1 else 0

private theorem sum_before {i : ℕ} (hi : i ≤ m) :
    (∑ k ∈ range m, before i k) = i := by
  unfold before
  rw [← sum_filter,show (range m).filter (fun k => k < i) = range i by
    ext k; simp; omega]
  simp

private theorem abs_before {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    (∑ k ∈ range m, |before a k - before b k|) = |(a:ℝ)-b| := by
  wlog h : b ≤ a generalizing a b
  · simp_rw [abs_sub_comm (before a _),abs_sub_comm (a:ℝ)]
    exact this hb ha (le_of_not_ge h)
  have hp (k : ℕ) : 0 ≤ before a k - before b k := by
    unfold before
    split_ifs <;> norm_num1
    omega
  simp_rw [abs_of_nonneg (hp _)]
  rw [sum_sub_distrib,sum_before ha,sum_before hb,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

private theorem onRow_before (r : ScanRun m j) (k : ℕ) :
    r.onRow k = before (r.i+r.q*r.w) k - before r.i k := by
  unfold ScanRun.onRow before
  split_ifs <;> norm_num1 <;> omega

/-- The total mass of a symmetric difference is controlled by the movement
of the two endpoints. -/
theorem ScanRun.ends (r s : ScanRun m j) {δ : ℝ} (hd : 0 < δ) :
    (∑ k ∈ range m, |r.onRow k - s.onRow k|) * δ ≤
      2*|r.leftLen δ - s.leftLen δ| + |r.len δ-s.len δ| := by
  have hr := r.fit
  have hs := s.fit
  have h1 : |(↑(r.i+r.q*r.w):ℝ)-↑(s.i+s.q*s.w)| ≤
      |(r.i:ℝ)-s.i| + |(↑(r.q*r.w):ℝ)-↑(s.q*s.w)| := by
    rw [Nat.cast_add,Nat.cast_add,add_sub_add_comm]
    exact abs_add_le _ _
  have he : |r.leftLen δ - s.leftLen δ| = |(r.i:ℝ)-s.i| * δ := by
    unfold leftLen
    rw [← sub_mul,abs_mul,abs_of_pos hd,Nat.cast_sub r.left,Nat.cast_sub s.left,
      sub_sub_sub_cancel_left,abs_sub_comm]
  have h2 (k : ℕ) : |r.onRow k - s.onRow k| ≤
      |before (r.i+r.q*r.w) k - before (s.i+s.q*s.w) k| +
        |before r.i k - before s.i k| := by
    rw [onRow_before,onRow_before,sub_sub_sub_comm]
    exact abs_sub _ _
  rw [he,show |r.len δ - s.len δ| = |(↑(r.q*r.w):ℝ)-↑(s.q*s.w)| * δ by
    unfold len; rw [← sub_mul,abs_mul,abs_of_pos hd]]
  have h3 := sum_le_sum (s := range m) (fun k _ => h2 k)
  rw [sum_add_distrib,abs_before hr hs,
    abs_before (show r.i ≤ m by omega) (show s.i ≤ m by omega)] at h3
  linarith [mul_le_mul_of_nonneg_right h1 hd.le,mul_le_mul_of_nonneg_right h3 hd.le]

theorem ScanRun.inside (r : ScanRun m j) {δ : ℝ} (hd : 0 < δ) {k : ℕ}
    (hk : r.i ≤ k ∧ k < r.i+r.q*r.w) : |(k:ℝ)-j| * δ ≤ r.len δ := by
  apply mul_le_mul_of_nonneg_right _ hd.le
  have := r.left
  have := r.right
  rw [abs_sub_le_iff,sub_le_iff_le_add,sub_le_iff_le_add]
  constructor <;> exact_mod_cast (by omega)

end OracleCount.PseudoRegular
