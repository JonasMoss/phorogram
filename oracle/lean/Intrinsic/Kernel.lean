module

public import Intrinsic.Adaptive

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic.CellLaw

variable {α : Type*} [Fintype α] (P : CellLaw α) {n : ℕ}

def row (A : α → α → ℝ) (a : α) := P.avg (A a)

/-- Negative sign because captured energy is subtracted from the score. -/
def canonical (A : α → α → ℝ) (a b : α) :=
  P.row A a + P.row A b - P.avg (P.row A) - A a b

def center (f : α → ℝ) (a : α) := f a - P.avg f

theorem avg_sub (f g : α → ℝ) : P.avg (fun a => f a - g a) = P.avg f - P.avg g := by
  simp [avg, mul_sub, sum_sub_distrib]

theorem avg_add (f g : α → ℝ) : P.avg (fun a => f a + g a) = P.avg f + P.avg g := by
  simp [avg, mul_add, sum_add_distrib]

theorem centered (f : α → ℝ) : P.avg (P.center f) = 0 := by
  unfold center
  rw [avg_sub, avg_const, sub_self]

theorem canonical_zero (A : α → α → ℝ) (a : α) : P.avg (P.canonical A a) = 0 := by
  unfold canonical
  rw [avg_sub, avg_sub, avg_add, avg_const, avg_const]
  unfold row
  ring

theorem variance (f : α → ℝ) :
    P.avg (fun a => P.center f a ^ 2) ≤ P.avg (fun a => f a ^ 2) := by
  have h (a) : P.center f a ^ 2 = f a ^ 2 - f a * (2*P.avg f) + (P.avg f)^2 := by
    unfold center; ring
  simp_rw [h]
  rw [avg_add, avg_sub, avg_const, avg_mul]
  nlinarith [sq_nonneg (P.avg f)]

theorem avg_swap (A : α → α → ℝ) :
    P.avg (fun a => P.avg (A a)) = P.avg (fun b => P.avg (fun a => A a b)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

/-- Double centering contracts the second moment under the sampling law. -/
theorem canonical_variance (A : α → α → ℝ) (hs : ∀ a b, A a b = A b a) :
    P.avg (fun a => P.avg (fun b => P.canonical A a b ^ 2)) ≤
      P.avg (fun a => P.avg (fun b => A a b ^ 2)) := by
  let R := fun a => P.center (A a)
  have h (a b) : P.canonical A a b ^ 2 = P.center (fun t => R t b) a ^ 2 := by
    change _ = (A a b - P.row A a - P.avg (fun t => A t b - P.row A t))^2
    rw [avg_sub]
    have h' : (fun t => A t b) = A b := funext fun t => hs t b
    rw [h']
    unfold canonical row
    ring
  simp_rw [h]
  rw [P.avg_swap (fun a b => P.center (fun t => R t b) a ^ 2)]
  refine (P.avg_mono (fun b => P.variance (fun t => R t b))).trans ?_
  rw [P.avg_swap (fun b a => R a b ^ 2)]
  exact P.avg_mono fun a => P.variance (A a)

theorem decompose (hn : 2 ≤ n) (A : α → α → ℝ) (x : Fin n → α) :
    ordered (P.canonical A) x =
      2 * empirical (P.row A) x - P.avg (P.row A) - ordered A x := by
  let r := fun i => P.row A (x i)
  let c := P.avg (P.row A)
  have h (i j : Fin n) : pair (P.canonical A) i j x =
      r i + r j - c - (if i = j then 2*r i - c else 0) - pair A i j x := by
    by_cases he : i = j
    · subst j; simp [pair]; ring
    simp [pair, he, canonical, r, c]
  unfold ordered empirical
  simp_rw [h]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_ite_eq, mem_univ, ite_true, ← mul_sum]
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have : 0 < (n:ℝ)-1 := by linarith
  have : 0 < (n:ℝ) := by linarith
  unfold r c
  field_simp
  ring

/-- A risk comparison for the raw pair score. F is any common reference
(e.g. fine-cell means). A common positive addition to energy permits
strictly positive bias even for exact projections. -/
theorem raw_selection {ι : Type*} [Fintype ι] (hn : 2 ≤ n)
    (A : ι → α → α → ℝ) (hs : ∀ i a b, A i a b = A i b a)
    (F : α → ℝ) (energy : ℝ) (bias pen : ι → ℝ)
    (hp : ∀ i, 0 ≤ pen i) (hb : ∀ i, 0 < bias i)
    (he : ∀ i, bias i ^ 2 = energy - P.avg (P.row (A i)))
    (s : (Fin n → α) → ι) (j : ι)
    (hmin : ∀ x, pen (s x) - ordered (A (s x)) x ≤ pen j - ordered (A j) x)
    {M : ℝ} (hv : ∀ i, P.avg (fun a => (F a - P.row (A i) a)^2) ≤ M * bias i ^ 2)
    (V : ι → ℝ) (hV : ∀ i, 0 ≤ V i)
    (hpair : ∀ i, P.avg (fun a => P.avg (fun b => A i a b ^ 2)) ≤ V i)
    {t : ℝ} (ht : 0 < t) :
    P.expect (fun x => bias (s x) ^ 2 + pen (s x)) ≤
      3 * (bias j ^ 2 + pen j) + 8 * (Fintype.card ι * (M/n)) +
        4 * (t + 1/t * ∑ i, 2 * V i / ((n:ℝ)-1)^2) := by
  let D := fun i a => F a - P.row (A i) a
  let L := fun i a => P.center (D i) a * (bias i)⁻¹
  refine P.selected_bias hn (fun x i => pen i - ordered (A i) x) s j bias pen
    (fun x => energy + 2 * (empirical F x - P.avg F)) L
    (fun i => P.canonical (A i)) hp (fun i => (hb i).le) hmin ?_ ?_ ?_ ?_
    (fun i => P.canonical_zero _) V hV
    (fun i => (P.canonical_variance _ (hs i)).trans (hpair i)) ht
  · intro x i
    rw [he, P.decompose hn]
    have hh : empirical (L i) x * bias i =
        empirical F x - empirical (P.row (A i)) x - (P.avg F - P.avg (P.row (A i))) := by
      unfold empirical L center D
      rw [avg_sub, ← sum_mul, sum_sub_distrib, sum_sub_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have := hb i
      have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
      have : 0 < (n:ℝ) := by linarith
      field_simp
    rw [mul_assoc 2 (empirical (L i) x), hh]
    ring
  · intro i
    unfold L
    rw [avg_mul, centered, zero_mul]
  · intro i
    unfold L
    simp only [mul_pow]
    rw [avg_mul]
    apply le_trans (mul_le_mul_of_nonneg_right
      ((P.variance (D i)).trans (hv i)) (sq_nonneg _))
    have := hb i
    apply le_of_eq
    field_simp
  · intro i a b
    unfold canonical
    rw [hs i a b, add_comm]

end OracleCount.Intrinsic.CellLaw
