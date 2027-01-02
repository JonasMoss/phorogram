module

public import PseudoRegular.QuadGrid
import Mathlib.Tactic

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

private theorem lag_row_majorant {m : ℕ} (i : Fin m) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    (∑ k : Fin m, f (max i.val k.val - min i.val k.val)) ≤
      f 0 + 2 * ∑ d ∈ range m, f (d+1) := by
  let g := fun k => f (max i.val k - min i.val k)
  let n := m-i.val-1
  have hm : m = i.val+(n+1) := by unfold n; omega
  have h (k : ℕ) (hk : k ≤ m) :
      (∑ d ∈ range k, f (d+1)) ≤ ∑ d ∈ range m, f (d+1) :=
    sum_le_sum_of_subset_of_nonneg (range_mono hk) fun _ _ _ => hf _
  have he : (∑ k ∈ range i.val, g k) = ∑ d ∈ range i.val, f (d+1) := by
    rw [← sum_range_reflect (fun d => f (d+1)) i.val]
    exact sum_congr rfl fun k hk => congrArg f (by have := mem_range.mp hk; omega)
  rw [Fin.sum_univ_eq_sum_range g]
  conv_lhs => rw [hm,sum_range_add,he,sum_range_succ']
  simp only [g,max_eq_right (Nat.le_add_right _ _),min_eq_left (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,Nat.add_zero,max_self,min_self,Nat.sub_self]
  linarith [h i.val i.isLt.le,h n (by omega)]

private theorem lag_cap {w : ℕ} (hw : 0 < w) (m : ℕ) :
    (w:ℝ)⁻¹ + 2*(∑ d ∈ range m, if d+1 < w then (w:ℝ)⁻¹ else 0) ≤ 2 := by
  let f := fun d : ℕ => if d < w then (w:ℝ)⁻¹ else 0
  have h : (∑ d ∈ range (m+1), f d) ≤ 1 := by
    unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    have hs : (range (m+1)).filter (fun d => d < w) ⊆ range w :=
      fun k hk => mem_range.mpr (mem_filter.mp hk).2
    exact_mod_cast (card_le_card hs).trans_eq (card_range w)
  rw [sum_range_succ' f] at h
  simp only [f,hw,ite_true] at h
  linarith [show 0 ≤ (w:ℝ)⁻¹ by positivity]

theorem ScanRun.row_bound {m j : ℕ} (r : ScanRun m j) {δ : ℝ} (hd : 0 < δ) (i : Fin m) :
    (∑ k, |r.mat δ i k|) ≤ 5 := by
  let x := scanWidth δ
  have hx : 0 < x := by have := binRate_pos; unfold x scanWidth; positivity
  let f := fun d => tent x d + if d < r.w then (r.w:ℝ)⁻¹ else 0
  have hf (d) : 0 ≤ f d := by unfold f tent; split <;> positivity
  have hr (k d : ℕ) : |r.rows δ k d| ≤ f d := by
    unfold rows
    split
    · have hm := Nat.mod_lt (k-r.i) r.hw
      have ht : 0 ≤ tent x d := by unfold tent; positivity
      change |tent x d - lagBin r.w ((k-r.i)%r.w) d| ≤ f d
      unfold lagBin f
      rw [abs_le]
      split_ifs <;> first | omega | constructor <;> linarith [show 0 ≤ (r.w:ℝ)⁻¹ by positivity]
    · simpa using hf d
  refine le_trans (sum_le_sum (fun k _ => hr (max i.val k.val) (max i.val k.val-min i.val k.val)))
    ((lag_row_majorant i f hf).trans ?_)
  simp only [f,sum_add_distrib,show tent x 0 = x by simp [tent],r.hw,ite_true]
  linarith [tent_row hx (min_le_right _ _) m,lag_cap r.hw m]

end OracleCount.PseudoRegular
