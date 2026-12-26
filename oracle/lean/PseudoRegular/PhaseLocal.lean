module

public import PseudoRegular.PhaseSupport
public import PseudoRegular.PhaseAlign
public import PseudoRegular.PhaseRow
import Mathlib.Tactic

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {m j : ℕ}

def ScanRun.badRow (r : ScanRun m j) (h : ℝ) (k : ℕ) : ℝ :=
  if r.i ≤ k ∧ k < r.i+r.q*r.w ∧ 1-3*h ≤ r.cycle k then 1 else 0

private theorem lag_diff_sq (f g : ℕ → ℝ) (k : ℕ) :
    lagEnergy k (fun d => f d - g d) ≤ 2*lagEnergy k f + 2*lagEnergy k g := by
  have hh (d : ℕ) : (f d - g d)^2 ≤ 2*f d^2 + 2*g d^2 := by
    nlinarith [sq_nonneg (f d+g d)]
  have hs := sum_le_sum (s := range k) fun d _ => hh (d+1)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hs
  unfold lagEnergy
  linarith [hh 0]

private theorem one_row (r : ScanRun m j) {δ D : ℝ} (hd : 0 < δ) (hx : scanWidth δ ≤ D)
    (hr : (r.w:ℝ)⁻¹ ≤ D) (k : ℕ) :
    lagEnergy k (fun d => tent (scanWidth δ) d - lagBin r.w ((k-r.i)%r.w) d) ≤ 10*D := by
  have hv := binRate_pos
  have ht : 0 < scanWidth δ := by unfold scanWidth; positivity
  have hu : scanWidth δ ≤ 2 := min_le_right _ _
  have he : lagEnergy k (tent (scanWidth δ)) ≤ 3*D := by
    unfold lagEnergy
    rw [show tent (scanWidth δ) 0 = scanWidth δ by simp [tent]]
    refine (tent_sq_row ht hu k).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right (show (scanWidth δ)^2 ≤ 4 by nlinarith) ht.le]
  have h1 := lag_bin_energy ((Nat.mod_le (k-r.i) r.w).trans (Nat.sub_le k r.i))
    (Nat.mod_lt (k-r.i) r.hw)
  rw [div_eq_mul_inv] at h1
  refine (lag_diff_sq _ _ _).trans ?_
  linarith

theorem phase_local (r s : ScanRun m j) {δ D h : ℝ} (hd : 0 < δ) (hD : 0 < D)
    (hh : 0 < h) (hx : scanWidth δ ≤ D)
    (hr : (r.w:ℝ)⁻¹ ≤ D) (hs : (s.w:ℝ)⁻¹ ≤ D)
    (hf : |(r.w:ℝ)⁻¹ - (s.w:ℝ)⁻¹| ≤ h*D) (k : ℕ)
    (hp : (r.i ≤ k ∧ k < r.i+r.q*r.w) → (s.i ≤ k ∧ k < s.i+s.q*s.w) →
      |r.cycle k-s.cycle k| ≤ 3*h ∨ 1-3*h ≤ |r.cycle k-s.cycle k|) :
    lagEnergy k (fun d => r.rows δ k d - s.rows δ k d) ≤
      16*h*D*r.onRow k + 4*D*(r.badRow h k + s.badRow h k) + 10*D*|r.onRow k-s.onRow k| := by
  have hn (t : ScanRun m j) : 0 ≤ t.badRow h k := by unfold ScanRun.badRow; split <;> simp
  have hz : 0 ≤ 4*D*(r.badRow h k + s.badRow h k) :=
    mul_nonneg (by positivity) (add_nonneg (hn r) (hn s))
  by_cases er : r.i ≤ k ∧ k < r.i+r.q*r.w
  · by_cases es : s.i ≤ k ∧ k < s.i+s.q*s.w
    · have h1 := lag_bin_diff ((Nat.mod_le (k-r.i) r.w).trans (Nat.sub_le k r.i))
        ((Nat.mod_le (k-s.i) s.w).trans (Nat.sub_le k s.i)) (Nat.mod_lt (k-r.i) r.hw)
        (Nat.mod_lt (k-s.i) s.hw)
      simp only [ScanRun.rows,ScanRun.onRow,er,es,and_self,ite_true,sub_sub_sub_cancel_left,
        sub_self,abs_zero,mul_zero,add_zero,mul_one]
      have hswap (d : ℕ) : lagBin s.w ((k-s.i)%s.w) d - lagBin r.w ((k-r.i)%r.w) d =
          -(lagBin r.w ((k-r.i)%r.w) d - lagBin s.w ((k-s.i)%s.w) d) := by ring
      simp only [hswap,lagEnergy,neg_sq]
      refine h1.trans ?_
      change 4*|(r.w:ℝ)⁻¹ - (s.w:ℝ)⁻¹| + 2*|r.cycle k-s.cycle k| *
        ((r.w:ℝ)⁻¹ + (s.w:ℝ)⁻¹) ≤ _
      have h2 : (r.w:ℝ)⁻¹ + (s.w:ℝ)⁻¹ ≤ 2*D := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*|r.cycle k-s.cycle k| by positivity)
      rcases hp er es with h|hwrap
      · linarith [mul_le_mul_of_nonneg_right h hD.le]
      have h4 : |r.cycle k-s.cycle k| ≤ 1 := by
        obtain ⟨a,b⟩ := r.cycle_bounds k
        obtain ⟨c,d⟩ := s.cycle_bounds k
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      have h5 : 1 ≤ r.badRow h k + s.badRow h k := by
        rcases le_total (s.cycle k) (r.cycle k) with h6|h6
        · rw [abs_of_nonneg (sub_nonneg.mpr h6)] at hwrap
          have h7 : r.badRow h k = 1 := by
            unfold ScanRun.badRow
            simp [er.1,er.2,show 1-3*h ≤ r.cycle k by linarith [(s.cycle_bounds k).1]]
          linarith [hn s]
        · rw [abs_of_nonpos (sub_nonpos.mpr h6)] at hwrap
          have h7 : s.badRow h k = 1 := by
            unfold ScanRun.badRow
            simp [es.1,es.2,show 1-3*h ≤ s.cycle k by linarith [(r.cycle_bounds k).1]]
          linarith [hn r]
      linarith [mul_le_mul_of_nonneg_left h5 hD.le,mul_le_mul_of_nonneg_right h4 hD.le,
        mul_pos hh hD]
    · simp only [ScanRun.rows,ScanRun.onRow,er,es,and_self,ite_true,ite_false,sub_zero,abs_one,mul_one]
      linarith [one_row r hd hx hr k,mul_pos hh hD]
  · by_cases es : s.i ≤ k ∧ k < s.i+s.q*s.w
    · simp only [ScanRun.rows,ScanRun.onRow,er,es,and_self,ite_true,ite_false,zero_sub,abs_neg,abs_one,
        mul_one,mul_zero,zero_add,lagEnergy,neg_sq]
      refine (one_row s hd hx hs k).trans ?_
      linarith
    · simp [ScanRun.rows,ScanRun.onRow,er,es,lagEnergy]
      exact hz

end OracleCount.PseudoRegular
