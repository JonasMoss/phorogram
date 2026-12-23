module

public import Count.Histogram

/-! Exact sampling on a finite fine grid, allowing cells of zero probability. -/
open Finset Function
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic

structure CellLaw (α : Type*) [Fintype α] where
  p : α → ℝ
  pos : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1

namespace CellLaw
variable {α : Type*} [Fintype α] (P : CellLaw α) {n : ℕ}

def avg (F : α → ℝ) := ∑ t, P.p t * F t

def weight (x : Fin n → α) := ∏ i, P.p (x i)

def expect (F : (Fin n → α) → ℝ) := ∑ x, P.weight x * F x

theorem expect_const (c : ℝ) : P.expect (n := n) (fun _ => c) = c := by
  unfold expect weight
  rw [← sum_mul, ← Fintype.prod_sum (κ := fun _ : Fin n => α) (fun _ => P.p)]
  simp [P.total]

theorem expect_mono {F G : (Fin n → α) → ℝ} (h : ∀ x, F x ≤ G x) :
    P.expect F ≤ P.expect G :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (prod_nonneg fun _ _ => P.pos _)

theorem expect_sum {ι : Type*} [Fintype ι] (F : ι → (Fin n → α) → ℝ) :
    P.expect (fun x => ∑ i, F i x) = ∑ i, P.expect (F i) := by
  simp only [expect, mul_sum]
  rw [sum_comm]

/-- Resampling one observation leaves the product distribution unchanged. -/
theorem refresh (i : Fin n) (F : (Fin n → α) → ℝ) :
    P.expect F = P.expect (fun x => P.avg fun t => F (update x i t)) := by
  let e : ((Fin n → α) × α) ≃ ((Fin n → α) × α) :=
    Involutive.toPerm (fun z => (update z.1 i z.2, z.1 i)) (by intro z; simp)
  have hw (x : Fin n → α) (t : α) :
      P.weight (update x i t) * P.p (x i) = P.weight x * P.p t := by
    unfold weight
    rw [← mul_prod_erase _ (fun j => P.p (update x i t j)) (mem_univ i),
        ← mul_prod_erase _ (fun j => P.p (x j)) (mem_univ i), update_self]
    have H : (∏ j ∈ univ.erase i, P.p (update x i t j)) =
        ∏ j ∈ univ.erase i, P.p (x j) :=
      prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
    rw [H]; ring
  have H := Equiv.sum_comp e (fun z => P.weight z.1 * P.p z.2 * F z.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at H
  change (∑ x, ∑ t, P.weight (update x i t) * P.p (x i) * F (update x i t)) = _ at H
  simp only [hw, ← sum_mul, ← mul_sum, P.total, mul_one] at H
  unfold expect avg
  simpa only [mul_sum, mul_assoc] using H.symm

theorem one (i : Fin n) (f : α → ℝ) :
    P.expect (fun x => f (x i)) = P.avg f := by
  rw [P.refresh i]
  simp [expect_const]

theorem two {i j : Fin n} (h : i ≠ j) (f : α → α → ℝ) :
    P.expect (fun x => f (x i) (x j)) = P.avg (fun t => P.avg (f t)) := by
  rw [P.refresh j]
  simp only [update_self, update_of_ne h]
  exact P.one i (fun t => P.avg (f t))

theorem cancel (i : Fin n) (F : (Fin n → α) → ℝ)
    (h : ∀ x, P.avg (fun t => F (update x i t)) = 0) : P.expect F = 0 := by
  rw [P.refresh i]
  simp only [h, expect_const]

theorem avg_mul (f : α → ℝ) (c : ℝ) :
    P.avg (fun t => f t * c) = P.avg f * c := by
  simp only [avg, sum_mul, mul_assoc]

theorem empirical_sq (n : ℕ) (f : α → ℝ) (hf : P.avg f = 0) :
    P.expect (n := n) (fun x => (∑ i, f (x i))^2) =
      n * P.avg (fun t => f t ^ 2) := by
  have h (i j : Fin n) : P.expect (fun x => f (x i) * f (x j)) =
      if i = j then P.avg (fun t => f t ^ 2) else 0 := by
    split
    · subst j
      simp only [← sq]; exact P.one i (fun t => f t ^ 2)
    · rename_i hij
      apply P.cancel i
      intro x
      simp only [update_self, update_of_ne (Ne.symm hij), P.avg_mul f, hf, zero_mul]
  simp only [sq (∑ _, _), sum_mul_sum, P.expect_sum, h]
  simp

def pair (H : α → α → ℝ) (i j : Fin n) (x : Fin n → α) :=
  if i = j then 0 else H (x i) (x j)

theorem unmatched (H : α → α → ℝ) (hs : ∀ a b, H a b = H b a)
    (hc : ∀ a, P.avg (H a) = 0) (i j k l : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) :
    P.expect (fun x => pair H i j x * pair H k l x) = 0 := by
  apply P.cancel i
  intro x
  simp only [pair, ite_eq_right hij, update_self, update_of_ne (Ne.symm hij), update_of_ne hik.symm,
    update_of_ne hil.symm]
  simp_rw [hs _ (x j)]
  rw [P.avg_mul (H (x j)), hc, zero_mul]

theorem pair_product (H : α → α → ℝ) (hs : ∀ a b, H a b = H b a)
    (hc : ∀ a, P.avg (H a) = 0) {M : ℝ} (hM : 0 ≤ M)
    (hv : P.avg (fun a => P.avg (fun b => H a b ^ 2)) ≤ M) (i j k l : Fin n) :
    P.expect (fun x => pair H i j x * pair H k l x) ≤
      (if i = k then if j = l then M else 0 else 0) +
      (if j = k then if i = l then M else 0 else 0) := by
  have sym (a b : Fin n) (x : Fin n → α) : pair H a b x = pair H b a x := by
    unfold pair
    by_cases hab : a = b
    · subst b; rfl
    simp [hab, Ne.symm hab, hs (x a) (x b)]
  by_cases hij : i = j
  · simp only [pair, ite_eq_left hij, zero_mul, expect_const]
    split_ifs <;> positivity
  have diag : P.expect (fun x => pair H i j x * pair H i j x) ≤ M := by
    simp only [pair, ite_eq_right hij, ← sq]
    rw [P.two hij (fun a b => H a b ^ 2)]
    exact hv
  by_cases h : i = k ∧ j = l
  · obtain ⟨rfl,rfl⟩ := h
    simpa [hij, Ne.symm hij] using diag.trans
      (show M ≤ (if i = i then if j = j then M else 0 else 0) +
        (if j = i then if i = j then M else 0 else 0) by simp [hij])
  by_cases h' : j = k ∧ i = l
  · obtain ⟨rfl,rfl⟩ := h'
    simp only [ite_eq_right hij, ite_true, zero_add, sym j i]
    exact diag
  have hz : P.expect (fun x => pair H i j x * pair H k l x) = 0 := by
    by_cases h₀ : i ≠ k ∧ i ≠ l
    · exact P.unmatched H hs hc i j k l hij h₀.1 h₀.2
    simp_rw [sym i j]
    exact P.unmatched H hs hc j i k l (Ne.symm hij) (by grind) (by grind)
  rw [hz]
  split_ifs <;> positivity

/-- Ordered distinct pairs, before division by n(n-1). -/
theorem pair_sq (n : ℕ) (H : α → α → ℝ) (hs : ∀ a b, H a b = H b a)
    (hc : ∀ a, P.avg (H a) = 0) {M : ℝ} (hM : 0 ≤ M)
    (hv : P.avg (fun a => P.avg (fun b => H a b ^ 2)) ≤ M) :
    P.expect (n := n) (fun x => (∑ i, ∑ j, pair H i j x)^2) ≤ 2 * n^2 * M := by
  simp only [sq (∑ _, _), sum_mul_sum, P.expect_sum]
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun k _ =>
    sum_le_sum fun j _ => sum_le_sum fun l _ => P.pair_product H hs hc hM hv i j k l) ?_
  simp [sum_add_distrib, sum_ite_eq]
  ring_nf
  exact le_rfl

theorem avg_const (c : ℝ) : P.avg (fun _ => c) = c := by
  simp [avg, ← sum_mul, P.total]

theorem avg_mono {f g : α → ℝ} (h : ∀ t, f t ≤ g t) : P.avg f ≤ P.avg g :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (P.pos _)

theorem expect_add (F G : (Fin n → α) → ℝ) :
    P.expect (fun x => F x + G x) = P.expect F + P.expect G := by
  simp [expect, mul_add, sum_add_distrib]

theorem expect_mul (c : ℝ) (F : (Fin n → α) → ℝ) :
    P.expect (fun x => c * F x) = c * P.expect F := by
  simp only [expect, mul_sum, mul_left_comm]

variable {β : Type*} [Fintype β]

/-- Fourth moment of the norm of a sum of independent centered vectors
with squared norm bounded by four. Dimension does not enter the bound. -/
theorem vector_fourth (n : ℕ) (v : α → β → ℝ)
    (hc : ∀ b, P.avg (fun t => v t b) = 0) (hv : ∀ a, ∑ b, v a b ^ 2 ≤ 4) :
    P.expect (n := n) (fun x => (∑ b, (∑ i, v (x i) b)^2)^2) ≤ 96 * n^2 := by
  let H := fun a t => ∑ b, v a b * v t b
  have hs (a t) : H a t = H t a := by simp [H, mul_comm]
  have hz (a) : P.avg (H a) = 0 := by
    unfold H avg
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun b _ => ?_
    simp_rw [mul_left_comm (P.p _) (v a b), ← mul_sum]
    rw [show ∑ x, P.p x * v x b = 0 from hc b, mul_zero]
  have hB (a t) : |H a t| ≤ 4 := by
    have h₁ := sum_le_sum (s := univ) (fun b _ =>
      show 2*(v a b * v t b) ≤ v a b ^ 2 + v t b ^ 2 by nlinarith [sq_nonneg (v a b-v t b)])
    have h₂ := sum_le_sum (s := univ) (fun b _ =>
      show -2*(v a b * v t b) ≤ v a b ^ 2 + v t b ^ 2 by nlinarith [sq_nonneg (v a b+v t b)])
    rw [← mul_sum, sum_add_distrib] at h₁ h₂
    unfold H
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hv a,hv t]
  have hM : P.avg (fun a => P.avg (fun b => H a b ^ 2)) ≤ 16 := by
    apply le_trans _ (P.avg_const 16).le
    apply P.avg_mono
    intro a
    apply le_trans _ (P.avg_const 16).le
    apply P.avg_mono
    intro t
    nlinarith [(abs_le.mp (hB a t)).1, (abs_le.mp (hB a t)).2]
  have hh := P.pair_sq n H hs hz (by norm_num) hM
  let U := fun x : Fin n → α => ∑ i, ∑ j, pair H i j x
  have h (x : Fin n → α) :
      (∑ b, (∑ i, v (x i) b)^2)^2 ≤ 2 * U x ^ 2 + 32 * (n:ℝ)^2 := by
    let D := ∑ i, H (x i) (x i)
    have hd : |D| ≤ 4 * n := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => hB (x i) (x i))
    have eq : (∑ b, (∑ i, v (x i) b)^2) = U x + D := by
      simp only [sq, sum_mul_sum]
      rw [sum_comm]
      unfold U D
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      have he (j) : H (x i) (x j) = pair H i j x + if i = j then H (x i) (x i) else 0 := by
        by_cases he : i = j <;> simp [pair, he]
      change (∑ j, H (x i) (x j)) = _
      rw [sum_congr rfl (fun j _ => he j)]
      simp [sum_add_distrib]
    rw [eq]
    nlinarith [sq_nonneg (U x-D), sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2]
  refine (P.expect_mono h).trans ?_
  rw [expect_add, expect_mul, expect_const]
  unfold U
  linarith

variable [DecidableEq β]

def cell (B : α → β) (a : α) (b : β) : ℝ := if B a = b then 1 else 0

def residual (B : α → β) (a : α) (b : β) :=
  cell B a b - P.avg (fun t => cell B t b)

/-- Squared L² error of a frequency histogram of cell width 1/d. -/
def noise (B : α → β) (d : ℝ) (x : Fin n → α) :=
  d / (n:ℝ)^2 * ∑ b, (∑ i, P.residual B (x i) b)^2

theorem noise_fourth (n : ℕ) (B : α → β) (d : ℝ) :
    P.expect (n := n) (fun x => (P.noise B d x)^2) ≤ 96 * (d / n)^2 := by
  let p := fun b => P.avg (fun t => cell B t b)
  have hp (b) : 0 ≤ p b := sum_nonneg fun t _ =>
    mul_nonneg (P.pos t) (by simp only [cell]; split <;> norm_num)
  have ht : ∑ b, p b = 1 := by
    unfold p avg
    rw [sum_comm]
    simpa [cell] using P.total
  have hc (b) : P.avg (fun a => P.residual B a b) = 0 := by
    simp [residual, avg, mul_sub, sum_sub_distrib, ← sum_mul, P.total]
  have hv (a) : ∑ b, P.residual B a b ^ 2 ≤ 4 := by
    have H (b) : P.residual B a b ^ 2 ≤ cell B a b + p b := by
      have hle := (single_le_sum (f := p) (fun t _ => hp t) (mem_univ b)).trans_eq ht
      change (cell B a b - p b)^2 ≤ _
      unfold cell
      split <;> nlinarith [hp b]
    refine (sum_le_sum fun b _ => H b).trans ?_
    rw [sum_add_distrib, ht]
    norm_num [cell]
  have h := P.vector_fourth n (P.residual B) hc hv
  by_cases hn : n = 0
  · subst n; simp [noise, expect_const]
  unfold noise
  simp only [mul_pow]
  rw [expect_mul]
  apply le_trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  apply le_of_eq
  field_simp

end CellLaw
end OracleCount.Intrinsic
