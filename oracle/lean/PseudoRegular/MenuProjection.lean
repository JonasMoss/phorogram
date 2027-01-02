module

public import PseudoRegular.MenuMatrix
import Mathlib.Tactic

noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open Finset

variable {m w q : ℕ}

theorem gridMat_symm (a b : Fin m) : gridMat m w q a b = gridMat m w q b a := by
  unfold gridMat
  simp only [and_comm]

private theorem block_sum (hm : q*w=m) {i : ℕ} (hi : i ∈ range q) (g : ℕ → ℝ) :
    (∑ a : Fin m, if a.val ∈ Ico (i*w) ((i+1)*w) then g a else 0) =
    ∑ k ∈ Ico (i*w) ((i+1)*w), g k := by
  rw [Fin.sum_univ_eq_sum_range (fun a => if a ∈ Ico (i*w) ((i+1)*w) then g a else 0),
    ← sum_filter]
  congr 1
  ext k
  rw [mem_filter,mem_range,and_iff_right_iff_imp]
  intro hk
  exact (mem_Ico.mp hk).2.trans_le ((Nat.mul_le_mul_right w (mem_range.mp hi)).trans_eq hm)

private theorem block_mem (hw : 0 < w) (k i : ℕ) :
    k ∈ Ico (i*w) ((i+1)*w) ↔ k / w = i := by
  rw [mem_Ico]
  refine ⟨fun h => Nat.div_eq_of_lt_le h.1 h.2,fun h => ?_⟩
  subst i
  exact ⟨Nat.div_mul_le_self _ _,by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ k hw⟩

private theorem block_row (hw : 0 < w) (hm : q*w=m) (a b : Fin m) :
    gridMat m w q a b = if b.val / w = a.val / w then (w:ℝ)⁻¹ else 0 := by
  unfold gridMat
  simp_rw [block_mem hw]
  rw [sum_eq_single_of_mem (a.val / w)
    (mem_range.mpr ((Nat.div_lt_iff_lt_mul hw).mpr (hm.symm ▸ a.isLt)))]
  · simp
  intro j _ hj
  simp [Ne.symm hj]

theorem gridMat_idem (hw : 0 < w) (hm : q*w=m) (a b : Fin m) :
    ∑ k : Fin m, gridMat m w q a k * gridMat m w q k b = gridMat m w q a b := by
  let i := a.val / w
  have hi : i ∈ range q := mem_range.mpr ((Nat.div_lt_iff_lt_mul hw).mpr (a.isLt.trans_eq hm.symm))
  calc
    _ = ∑ k : Fin m, if k.val ∈ Ico (i*w) ((i+1)*w)
          then (w:ℝ)⁻¹ * gridMat m w q a b else 0 := by
        refine sum_congr rfl fun k _ => ?_
        simp only [block_row hw hm,block_mem hw,i]
        by_cases h : k.val / w = a.val / w <;> simp [h]
    _ = _ := by
      rw [block_sum hm hi (fun _ => (w:ℝ)⁻¹ * gridMat m w q a b),
        sum_const,Nat.card_Ico,Nat.succ_mul,Nat.add_sub_cancel_left,nsmul_eq_mul]
      field_simp

theorem gridMat_diag (hw : 0 < w) (hm : q*w=m) :
    ∑ a : Fin m, gridMat m w q a a = q := by
  simp only [block_row hw hm,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← hm,Nat.cast_mul]
  field_simp

private theorem block_action (hw : 0 < w) (hm : q*w=m) {i : ℕ} (hi : i ∈ range q)
    (a : Fin m) (ha : a.val ∈ Ico (i*w) ((i+1)*w)) (g : ℕ → ℝ) :
    ∑ b : Fin m, gridMat m w q a b * g b =
    (w:ℝ)⁻¹ * ∑ k ∈ Ico (i*w) ((i+1)*w), g k := by
  rw [← block_sum hm hi g,mul_sum]
  simp only [block_row hw hm,(block_mem hw _ _).mp ha,block_mem hw,ite_mul,mul_ite,
    zero_mul,mul_zero]

theorem gridMat_gain (hw : 0 < w) (hm : q*w=m) (g : ℕ → ℝ) :
    countGain g w q = q - ∑ a : Fin m, g a * ∑ b : Fin m, gridMat m w q a b * g b := by
  unfold countGain
  congr 1
  symm
  let y := fun a : Fin m => g a * ∑ b : Fin m, gridMat m w q a b * g b
  have he (a : Fin m) : y a = ∑ i ∈ range q, if a.val ∈ Ico (i*w) ((i+1)*w) then y a else 0 := by
    simp_rw [block_mem hw]
    have ha : a.val / w < q := (Nat.div_lt_iff_lt_mul hw).mpr (a.isLt.trans_eq hm.symm)
    simp [ha]
  change ∑ a, y a = _
  conv_lhs => arg 2; ext a; rw [he a]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  let z := ∑ k ∈ Ico (i*w) ((i+1)*w), g k
  calc
    _ = ∑ a : Fin m, (if a.val ∈ Ico (i*w) ((i+1)*w) then g a else 0) * ((w:ℝ)⁻¹*z) := by
        refine sum_congr rfl fun a _ => ?_
        split <;> rename_i h
        · exact congrArg (g a * ·) (block_action hw hm hi a h g)
        · rw [zero_mul]
    _ = _ := by rw [← sum_mul,block_sum hm hi g]; unfold z; ring

end OracleCount.PseudoRegular
