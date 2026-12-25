module

public import RegularSecond.Basic

/-! # Random signs

The mean absolute value of a signed sum is at least $\|v\|_2/\sqrt3$, by the fourth moment. -/

open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- The sign that belongs to a bit. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

theorem abs_ge_quartic {u l : ℝ} (hl : 0 < l) :
    (3 * u ^ 2 * l ^ 2 - u ^ 4) / (2 * l ^ 3) ≤ |u| := by
  rw [div_le_iff₀ (by positivity)]
  have h : 0 ≤ |u| * ((|u| - l) ^ 2 * (|u| + 2 * l)) := by positivity
  have h2 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
  have h4 : u ^ 4 = |u| ^ 4 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, h2]; ring
  rw [h2, h4]
  nlinarith

theorem sum_signs_succ {n : ℕ} (F : ℝ → ℝ) (v : Fin (n + 1) → ℝ) :
    ∑ e : Fin (n + 1) → Bool, F (∑ i, sg (e i) * v i) =
      ∑ e : Fin n → Bool, (F ((∑ i, sg (e i) * v i.succ) + v 0) +
        F ((∑ i, sg (e i) * v i.succ) - v 0)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [Fin.sum_univ_succ, Fin.consEquiv, sg]
  congr 1 <;> congr 1 <;> ring

theorem signs_sq {n : ℕ} (v : Fin n → ℝ) :
    ∑ e : Fin n → Bool, (∑ i, sg (e i) * v i) ^ 2 = 2 ^ n * ∑ i, v i ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_signs_succ (fun x => x ^ 2)]
    have h (e : Fin n → Bool) : ((∑ i, sg (e i) * v i.succ) + v 0) ^ 2 +
        ((∑ i, sg (e i) * v i.succ) - v 0) ^ 2 =
        2 * (∑ i, sg (e i) * v i.succ) ^ 2 + 2 * v 0 ^ 2 := by ring
    simp only [h]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih fun i => v i.succ, Fin.sum_univ_succ]
    simp
    ring

theorem signs_four {n : ℕ} (v : Fin n → ℝ) :
    ∑ e : Fin n → Bool, (∑ i, sg (e i) * v i) ^ 4 ≤ 2 ^ n * (3 * (∑ i, v i ^ 2) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_signs_succ (fun x => x ^ 4)]
    have h (e : Fin n → Bool) : ((∑ i, sg (e i) * v i.succ) + v 0) ^ 4 +
        ((∑ i, sg (e i) * v i.succ) - v 0) ^ 4 =
        2 * (∑ i, sg (e i) * v i.succ) ^ 4 +
          12 * v 0 ^ 2 * (∑ i, sg (e i) * v i.succ) ^ 2 + 2 * v 0 ^ 4 := by ring
    simp only [h]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      signs_sq fun i => v i.succ, Fin.sum_univ_succ]
    have := ih fun i => v i.succ
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have h2 : (0:ℝ) < 2 ^ n := by positivity
    have h3 : (0:ℝ) ≤ 2 ^ n * v 0 ^ 4 := by positivity
    rw [pow_succ (2:ℝ) n]
    nlinarith

theorem khintchine_fin {n : ℕ} (v : Fin n → ℝ) :
    2 ^ n * √(∑ i, v i ^ 2) ≤ 2 * ∑ e : Fin n → Bool, |∑ i, sg (e i) * v i| := by
  set V := ∑ i, v i ^ 2 with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hV0.eq_or_lt with h0 | h0
  · rw [← h0]; simp; positivity
  have hr : 0 < √V := sqrt_pos.mpr h0
  have hr2 : √V ^ 2 = V := sq_sqrt hV0
  have h := Finset.sum_le_sum fun (e : Fin n → Bool) (_ : e ∈ Finset.univ) =>
    abs_ge_quartic (u := ∑ i, sg (e i) * v i) (l := 3/2 * √V) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  rw [signs_sq, ← hV, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have h4 := signs_four v
  rw [← hV] at h4
  have e1 : (2:ℝ) ^ n * √V * (2 * (3 / 2 * √V) ^ 3) = 27/4 * (2 ^ n * V ^ 2) := by
    rw [show V ^ 2 = √V ^ 2 * √V ^ 2 by rw [hr2]; ring]; ring
  have e2 : (3:ℝ) * (2 ^ n * V) * (3 / 2 * √V) ^ 2 = 27/4 * (2 ^ n * V ^ 2) := by
    rw [mul_pow, hr2]; ring
  rw [e1, e2]
  nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n) (sq_nonneg V)]

/-- **Khintchine's inequality** for the first moment. -/
theorem khintchine {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    2 ^ Fintype.card ι * √(∑ i, v i ^ 2) ≤ 2 * ∑ e : ι → Bool, |∑ i, sg (e i) * v i| := by
  have h := khintchine_fin fun i => v ((Fintype.equivFin ι).symm i)
  rw [(Fintype.equivFin ι).symm.sum_comp fun i => v i ^ 2] at h
  refine h.trans_eq (congrArg _ ?_)
  refine Fintype.sum_equiv ((Fintype.equivFin ι).symm.arrowCongr (Equiv.refl _)) _ _ fun e => ?_
  congr 1
  refine Fintype.sum_equiv (Fintype.equivFin ι).symm _ _ fun i => ?_
  simp [Equiv.arrowCongr]

end OracleCount.RegularSecond
