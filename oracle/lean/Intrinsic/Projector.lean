module

public import Intrinsic.Grid

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic

/-- The same alphabet can be regrouped at many resolutions. w is the
fine-cell width. The coordinates below are measured in fine-cell units. -/
structure Layout (α : Type*) (w : ℝ) where
  k : ℕ
  q : ℕ
  two : 2 ≤ q
  size : w * k * q = 1
  index : α ≃ Fin k × Fin q

namespace Layout
variable {α : Type*} {w : ℝ} (G : Layout α w)

def z (q j : ℕ) : ℝ := j + 1/2 - (q:ℝ)/2
def variance (q : ℕ) : ℝ := ((q:ℝ)^2-1)/12

theorem moments (q : ℕ) :
    (∑ j : Fin q, z q j) = 0 ∧ (∑ j : Fin q, z q j ^ 2) = q * variance q := by
  let x := fun i : ℕ => (i:ℝ) - q/2
  have h (j : ℕ) : z q j = x (j+1)^2/2 - x j^2/2 := by
    unfold z x; push_cast; ring
  have h' (j : ℕ) : z q j ^ 2 =
      (x (j+1)^3/3 - x (j+1)/12) - (x j^3/3 - x j/12) := by
    unfold z x; push_cast; ring
  rw [Fin.sum_univ_eq_sum_range (z q), Fin.sum_univ_eq_sum_range (fun j => z q j ^ 2)]
  constructor
  · simp_rw [h]
    rw [sum_range_sub (fun j => x j^2/2)]
    unfold x; push_cast; ring
  · simp_rw [h']
    rw [sum_range_sub (fun j => x j^3/3 - x j/12)]
    unfold variance x; push_cast; ring

theorem var_pos : 0 < variance G.q := by
  have h : (2:ℝ) ≤ G.q := by exact_mod_cast G.two
  unfold variance; nlinarith

theorem leverage (j : Fin G.q) : z G.q j ^ 2 ≤ 3 * variance G.q := by
  have hj : (j.val:ℝ)+1 ≤ G.q := by exact_mod_cast j.isLt
  have hq : (2:ℝ) ≤ G.q := by exact_mod_cast G.two
  unfold z variance
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j.val) (sub_nonneg.mpr hj)]

def coord (a : α) := z G.q (G.index a).2

def kernel (a b : α) : ℝ :=
  if (G.index a).1 = (G.index b).1 then
    G.k * (1 + G.coord a * G.coord b / variance G.q) else 0

theorem symm (a b : α) : G.kernel a b = G.kernel b a := by
  unfold kernel
  by_cases h : (G.index a).1 = (G.index b).1
  · rw [ite_eq_left h, ite_eq_left h.symm, mul_comm (G.coord a)]
  rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

def Affine (f : α → ℝ) : Prop :=
  ∀ i : Fin G.k, ∃ a b : ℝ, ∀ j : Fin G.q,
    f (G.index.symm (i,j)) = a + b * z G.q j

theorem kernel_affine (a : α) : G.Affine (G.kernel a) := by
  intro i
  by_cases h : (G.index a).1 = i
  · refine ⟨G.k, G.k * G.coord a / variance G.q, fun j => ?_⟩
    simp [kernel, coord, h]; ring
  · exact ⟨0,0,fun j => by simp [kernel,h]⟩

variable [Fintype α]

theorem reproduce {f : α → ℝ} (hf : G.Affine f) (a : α) :
    w * ∑ b, G.kernel a b * f b = f a := by
  rw [← G.index.symm.sum_comp (fun b => G.kernel a b * f b), Fintype.sum_prod_type]
  simp only [kernel, G.index.apply_symm_apply, ite_mul, zero_mul, ← ite_sum_zero,
    sum_ite_eq, mem_univ, ite_true]
  obtain ⟨c,d,h⟩ := hf (G.index a).1
  have ha := h (G.index a).2
  rw [Prod.mk.eta, G.index.symm_apply_apply] at ha
  rw [ha]
  let t := G.coord a / variance G.q
  have he (j : Fin G.q) :
      G.k * (1 + G.coord a * G.coord (G.index.symm ((G.index a).1,j)) / variance G.q) *
        f (G.index.symm ((G.index a).1,j)) =
      G.k * (c + (d+t*c)*z G.q j + t*d*z G.q j^2) := by
    rw [h]; simp [coord,t]; ring
  simp_rw [he]
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    (moments G.q).1, (moments G.q).2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  change _ = c + d * G.coord a
  calc
    _ = w * G.k * G.q * (c + d * G.coord a) := by
      unfold t
      have := G.var_pos
      field_simp
      ring
    _ = _ := by rw [G.size, one_mul]

theorem row_bound (a : α) : w * ∑ b, G.kernel a b ^ 2 ≤ 4 * G.k := by
  simp only [sq]
  rw [G.reproduce (G.kernel_affine a)]
  unfold kernel
  rw [ite_eq_left rfl, mul_comm (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h : G.coord a * G.coord a / variance G.q ≤ 3 :=
    (div_le_iff₀ G.var_pos).mpr (by rw [← sq]; exact G.leverage _)
  linarith

variable (P : CellLaw α)

theorem fit_affine : G.Affine (P.row G.kernel) := by
  intro i
  choose c d h using fun a => G.kernel_affine a i
  refine ⟨∑ a, P.p a * c a, ∑ a, P.p a * d a, fun j => ?_⟩
  unfold CellLaw.row CellLaw.avg
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [G.symm _ a, h]
  ring

theorem normal {f : α → ℝ} (hf : G.Affine f) :
    w * ∑ a, P.row G.kernel a * f a = P.avg f := by
  unfold CellLaw.row CellLaw.avg
  simp only [sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  conv_rhs => rw [← G.reproduce hf b]
  rw [mul_left_comm, Finset.mul_sum (a := P.p b)]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [G.symm a b, mul_assoc]

theorem energy : w * ∑ a, P.row G.kernel a ^ 2 = P.avg (P.row G.kernel) := by
  simp only [sq]
  exact G.normal P (G.fit_affine P)

theorem residual {F : α → ℝ} (hF : ∀ a, w * F a = P.p a) :
    w * ∑ a, (F a - P.row G.kernel a)^2 =
      w * ∑ a, F a ^ 2 - P.avg (P.row G.kernel) := by
  have h : w * ∑ a, F a * P.row G.kernel a = P.avg (P.row G.kernel) := by
    simp only [mul_sum, ← mul_assoc, hF, CellLaw.avg]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_add, mul_sub]
  simp_rw [mul_assoc (2:ℝ), ← mul_sum]
  linarith only [h, G.energy P]

/-- Pythagoras against every competing vector of affine cell means. -/
theorem pythagoras {F L : α → ℝ} (hF : ∀ a, w * F a = P.p a) (hL : G.Affine L) :
    w * ∑ a, (F a - L a)^2 = w * ∑ a, (F a - P.row G.kernel a)^2 +
      w * ∑ a, (P.row G.kernel a - L a)^2 := by
  have h : w * ∑ a, F a * L a = P.avg L := by
    simp only [mul_sum, ← mul_assoc, hF, CellLaw.avg]
  rw [G.residual P hF]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_add, mul_sub]
  simp_rw [mul_assoc (2:ℝ), ← mul_sum]
  linarith only [h, G.energy P, G.normal P hL]

end Layout
end OracleCount.Intrinsic
