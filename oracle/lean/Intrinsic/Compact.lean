module

public import Intrinsic.Transfer
public import Intrinsic.Fine

open MeasureTheory Set Finset
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic.Layout

variable {α : Type*} {w : ℝ} (G : Layout α w)

def edge (i : ℕ) : ℝ := i * (G.q * w)
def subedge (i j : ℕ) : ℝ :=
  G.edge i + j * ((G.edge (i+1)-G.edge i)/G.q)
def left (a : α) := G.subedge (G.index a).1 (G.index a).2
def right (a : α) := G.subedge (G.index a).1 ((G.index a).2.val+1)

include G in
theorem width_pos : 0 < w := by
  by_contra! h
  have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h
    (Nat.cast_nonneg (α := ℝ) G.k)) (Nat.cast_nonneg (α := ℝ) G.q)
  linarith [G.size]

theorem coarse (i : ℕ) : G.edge (i+1) - G.edge i = G.q * w := by
  unfold edge; push_cast; ring

theorem width (i : ℕ) : (G.edge (i+1)-G.edge i)/G.q = w := by
  have h : (0:ℝ) < G.q := by exact_mod_cast (show 0 < G.q by have := G.two; omega)
  rw [G.coarse]; field_simp

theorem step (i j : ℕ) : G.subedge i (j+1) - G.subedge i j = w := by
  unfold subedge; rw [G.width]; push_cast; ring

theorem increasing : StrictMono G.edge := by
  apply strictMono_nat_of_lt_succ
  intro i
  apply sub_pos.mp
  rw [G.coarse]
  have := G.width_pos
  have : 0 < G.q := by have := G.two; omega
  positivity

theorem last : G.edge G.k = 1 := by
  unfold edge
  linarith only [G.size]

theorem first : G.edge 0 = 0 := by simp [edge]

theorem sum_blocks {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    (∑ i : Fin G.k, ∫ x in G.edge i..G.edge (i.val+1), f x) =
      ∫ x in (0:ℝ)..1, f x := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ∫ x in G.edge i..G.edge (i+1), f x)]
  have H := intervalIntegral.sum_integral_adjacent_intervals (a := G.edge) (n := G.k)
    (fun i hi => restrict_interval hf
      (G.first.symm.trans_le (G.increasing.monotone (Nat.zero_le i)))
      (G.increasing.monotone (Nat.le_succ i)) ((G.increasing.monotone hi).trans_eq G.last))
  rwa [G.first, G.last] at H

variable [Fintype α]

theorem sum_cells {f : ℝ → ℝ} (hf : Continuous f) :
    (∑ a, ∫ x in G.left a..G.right a, f x) = ∫ x in (0:ℝ)..1, f x := by
  rw [← G.index.symm.sum_comp (fun a => ∫ x in G.left a..G.right a, f x),
    Fintype.sum_prod_type, ← G.sum_blocks (hf.intervalIntegrable _ _)]
  refine sum_congr rfl fun i _ => ?_
  simp only [left,right, G.index.apply_symm_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∫ x in G.subedge i j..G.subedge i (j+1), f x)]
  have h := intervalIntegral.sum_integral_adjacent_intervals (a := G.subedge i)
    (n := G.q) (μ := volume) (fun _ _ => hf.intervalIntegrable _ _)
  have hq : G.subedge i G.q = G.edge (i.val+1) := by
    unfold subedge; rw [G.width]; linarith only [G.coarse i]
  rwa [hq, show G.subedge i 0 = G.edge i by simp [subedge]] at h

variable (P : CellLaw α) {f : ℝ → ℝ}

def Masses (f : ℝ → ℝ) : Prop :=
  ∀ a, (∫ x in G.left a..G.right a, f x) = P.p a

def loss (f : ℝ → ℝ) (L : α → ℝ) :=
  ∑ a, ∫ x in G.left a..G.right a, (f x-L a)^2

theorem loss_eq (hf : Continuous f) (hm : G.Masses P f) (L : α → ℝ) :
    G.loss f L = (∫ x in (0:ℝ)..1, f x^2) - 2 * P.avg L + w * ∑ a, L a^2 := by
  have h (a : α) : (∫ x in G.left a..G.right a, (f x-L a)^2) =
      (∫ x in G.left a..G.right a, f x^2) - 2*(P.p a * L a) + w * L a^2 := by
    simp_rw [sub_sq]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, hm,
      intervalIntegral.integral_const, smul_eq_mul, show G.right a - G.left a = w from G.step _ _]
    ring
  unfold loss
  simp_rw [h]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    G.sum_cells (f := fun x => f x^2) (by fun_prop)]
  rfl

theorem bias_identity (hf : Continuous f) (hm : G.Masses P f) :
    G.loss f (P.row G.kernel) = (∫ x in (0:ℝ)..1, f x^2) - P.avg (P.row G.kernel) := by
  rw [G.loss_eq P hf hm, G.energy]; ring

theorem best (hf : Continuous f) (hm : G.Masses P f) {L : α → ℝ} (hL : G.Affine L) :
    G.loss f (P.row G.kernel) ≤ G.loss f L := by
  have h := mul_nonneg G.width_pos.le (sum_nonneg (s := univ)
    (fun a _ => sq_nonneg (P.row G.kernel a - L a)))
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_add, mul_sub] at h
  simp_rw [mul_assoc (2:ℝ), ← mul_sum] at h
  rw [G.bias_identity P hf hm, G.loss_eq P hf hm]
  linarith only [h, G.energy P, G.normal P hL]

def mid (A B : ℕ → ℝ) (i j : ℕ) :=
  A i + B i * ((G.subedge i j + G.subedge i (j+1))/2)

def sampleLine (A B : ℕ → ℝ) (a : α) :=
  G.mid A B (G.index a).1 (G.index a).2

omit [Fintype α] in
theorem mid_eq (A B : ℕ → ℝ) (i j : ℕ) :
    G.mid A B i j = A i + B i * (G.edge i + w * G.q / 2) + B i*w*z G.q j := by
  unfold mid subedge z
  rw [G.width]; push_cast; ring

omit [Fintype α] in
theorem sample_affine (A B : ℕ → ℝ) : G.Affine (G.sampleLine A B) := by
  intro i
  refine ⟨A i + B i * (G.edge i + w * G.q / 2), B i*w, fun j => ?_⟩
  simp [sampleLine,mid_eq]

omit [Fintype α] in
theorem extend {L : α → ℝ} (hL : G.Affine L) :
    ∃ A B, G.sampleLine A B = L := by
  choose c d h using hL
  let D := fun i : ℕ => if hi : i < G.k then d ⟨i,hi⟩ / w else 0
  let C := fun i : ℕ => if hi : i < G.k then c ⟨i,hi⟩ - D i*(G.edge i+w*G.q/2) else 0
  refine ⟨C,D,?_⟩
  funext a
  obtain ⟨⟨i,j⟩,rfl⟩ := G.index.symm.surjective a
  simp only [sampleLine, G.index.apply_symm_apply, mid_eq, h, C, D, dite_eq_left i.isLt]
  have := G.width_pos
  field_simp
  ring

theorem sampled_loss (A B : ℕ → ℝ) :
    G.loss f (G.sampleLine A B) =
    ∑ i ∈ range G.k, ∑ j ∈ range G.q, ∫ x in G.subedge i j..G.subedge i (j+1),
      (f x-G.mid A B i j)^2 := by
  unfold loss
  rw [← G.index.symm.sum_comp, Fintype.sum_prod_type]
  simp only [left,right,sampleLine,G.index.apply_symm_apply]
  let T := fun i j : ℕ => ∫ x in G.subedge i j..G.subedge i (j+1), (f x-G.mid A B i j)^2
  change (∑ i : Fin G.k, ∑ j : Fin G.q, T i j) = ∑ i ∈ range G.k, ∑ j ∈ range G.q, T i j
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range G.q, T i j) G.k]
  exact sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (T i) G.q

def lineLoss (f : ℝ → ℝ) (A B : ℕ → ℝ) :=
  ∑ i ∈ range G.k, ∫ x in G.edge i..G.edge (i+1), (f x - (A i + B i*x))^2

/-- The discrete fit has a continuous affine extension with small integrated
squared error. This inequality is simultaneous over all admissible scales. -/
theorem continuous_bias {g : ℝ → ℝ} (hf : Continuous f) (hm : G.Masses P f)
    (hg : MemLp g 2 (volume.restrict (Ioc 0 1)))
    (ftc : ∀ l x, 0 ≤ l → l ≤ x → x ≤ 1 → f x - f l = ∫ t in l..x, g t) :
    ∃ A B, G.sampleLine A B = P.row G.kernel ∧
      G.lineLoss f A B ≤ 12 * ((∫ x in (0:ℝ)..1, f x^2) - P.avg (P.row G.kernel)) +
        12 * w^2 * ∫ x in (0:ℝ)..1, g x^2 := by
  obtain ⟨A,B,h⟩ := G.extend (G.fit_affine P)
  refine ⟨A,B,h,?_⟩
  have hi := G.sum_blocks ((intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by norm_num : (0:ℝ) ≤ 1)).mpr hg.integrable_sq)
  rw [Fin.sum_univ_eq_sum_range (fun i => ∫ x in G.edge i..G.edge (i+1), g x^2)] at hi
  rw [← G.bias_identity P hf hm, ← h, G.sampled_loss, ← hi,
    mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have H := affine_transfer hf hg ftc
    (G.first.symm.trans_le (G.increasing.monotone (Nat.zero_le i)))
    ((G.increasing.monotone (Finset.mem_range.mp hi)).trans_eq G.last)
    (G.increasing (Nat.lt_succ_self i)) G.two (A i) (B i)
  change _ ≤ 12 * (∑ j ∈ range G.q, ∫ x in G.subedge i j..G.subedge i (j+1),
    (f x - G.mid A B i j)^2) + 12 * ((G.edge (i+1)-G.edge i)/G.q)^2 *
      (∫ x in G.edge i..G.edge (i+1), g x^2) at H
  rwa [G.width] at H

end OracleCount.Intrinsic.Layout
