module

public import Intrinsic.Kernel

/-! Cost of inserting deterministic boundaries into data-dependent bins.
Only the menu of possible fragments needs to be fixed before sampling. -/
open Finset
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic.CellLaw

/-- Integrated squared error on a bin, less the integral of f². Arguments
are length, true mass, and empirical mass. -/
def binTerm (w p z : ℝ) := (z-p)^2/w - p^2/w

theorem split_cost {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (p q a b : ℝ) :
    binTerm u p a + binTerm v q b - binTerm (u+v) (p+q) (a+b) ≤
      (a-p)^2/u + (b-q)^2/v := by
  have H : (p+q)^2/(u+v) ≤ p^2/u + q^2/v := by
    field_simp
    linarith only [sq_nonneg (p*v-q*u)]
  unfold binTerm
  linarith only [H, div_nonneg (sq_nonneg (a+b-(p+q))) (add_pos hu hv).le]

variable {α ι : Type*} [Fintype α] [Fintype ι] (P : CellLaw α) {n : ℕ}

/-- The noise cost of a fixed fragment, uniformly down to arbitrarily
small positive lengths. F is the indicator of membership in the fragment. -/
theorem fragment (hn : 0 < n) (F : α → ℝ) (hi : ∀ a, F a ^ 2 = F a)
    {w M : ℝ} (hw : 0 < w) (hp : P.avg F ≤ M*w) :
    P.expect (n := n) (fun x => (empirical F x - P.avg F)^2/w) ≤ M/n := by
  have he (x : Fin n → α) : empirical F x - P.avg F = empirical (P.center F) x := by
    unfold empirical center
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hb := P.variance F
  simp_rw [hi] at hb
  simp_rw [he, div_eq_inv_mul]
  rw [expect_mul]
  refine (mul_le_mul_of_nonneg_left
    (P.empirical_bound (P.center F) (P.centered F) (hb.trans hp)) (by positivity)).trans ?_
  apply le_of_eq
  field_simp

/-- A cut can select either endpoint using the full data. Each side is
charged once for each possible endpoint, regardless of dependence. -/
theorem fragment_menu (hn : 0 < n) (F : ι → α → ℝ) (hi : ∀ i a, F i a ^ 2 = F i a)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) {M : ℝ} (hp : ∀ i, P.avg (F i) ≤ M*w i)
    (s : (Fin n → α) → ι) :
    P.expect (fun x => (empirical (F (s x)) x - P.avg (F (s x)))^2 / w (s x)) ≤
      Fintype.card ι * (M/n) := by
  let L := fun i (x : Fin n → α) => (empirical (F i) x - P.avg (F i))^2 / w i
  have h (x : Fin n → α) : L (s x) x ≤ ∑ i, L i x :=
    single_le_sum (f := fun i => L i x)
      (fun i _ => div_nonneg (sq_nonneg _) (hw i).le) (mem_univ _)
  refine (P.expect_mono h).trans ?_
  rw [expect_sum]
  simpa [L] using sum_le_sum (s := univ) (fun i _ =>
    P.fragment hn (F i) (hi i) (hw i) (hp i))

theorem pin_bound (hn : 0 < n) (F G : ι → α → ℝ)
    (hi : ∀ i a, F i a ^ 2 = F i a) (hj : ∀ i a, G i a ^ 2 = G i a)
    (u v : ι → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    {M : ℝ} (hp : ∀ i, P.avg (F i) ≤ M*u i) (hq : ∀ i, P.avg (G i) ≤ M*v i)
    (s t : (Fin n → α) → ι) :
    P.expect (fun x =>
      binTerm (u (s x)) (P.avg (F (s x))) (empirical (F (s x)) x) +
      binTerm (v (t x)) (P.avg (G (t x))) (empirical (G (t x)) x) -
      binTerm (u (s x)+v (t x)) (P.avg (F (s x))+P.avg (G (t x)))
        (empirical (F (s x)) x + empirical (G (t x)) x)) ≤
      2 * Fintype.card ι * (M/n) := by
  refine (P.expect_mono (fun x => split_cost (hu (s x)) (hv (t x))
    (P.avg (F (s x))) (P.avg (G (t x))) (empirical (F (s x)) x)
    (empirical (G (t x)) x))).trans ?_
  rw [expect_add]
  linarith only [P.fragment_menu hn F hi u hu hp s, P.fragment_menu hn G hj v hv hq t]

end OracleCount.Intrinsic.CellLaw
