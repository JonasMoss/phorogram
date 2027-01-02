module

public import PseudoRegular.MenuError
import Mathlib.Tactic

open MeasureTheory Finset
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {n : ℕ} {D : ℝ}

/-- Averaging the separation bound over two independent draws from p
retains the probability of drawing distinct indices. -/
theorem menu_separation (p q : Fin n → ℝ) (T : Fin n → Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hsym : ∀ i j, T i j = T j i) (hdiag : ∀ i, T i i = q i)
    (hsep : ∀ i j, i < j → D ≤ q i + q j - 2*T i j) :
    D*(1 - ∑ i, p i^2) ≤ 2*((∑ i, p i*q i) - ∑ i, p i*∑ j, p j*T i j) := by
  have h (i j : Fin n) : D - (if j = i then D else 0) ≤ q i + q j - 2*T i j := by
    rcases lt_trichotomy i j with hij|hij|hij
    · simpa [hij.ne'] using hsep i j hij
    · subst j
      rw [hdiag, ite_eq_left rfl]
      linarith
    · rw [ite_eq_right hij.ne, sub_zero, hsym, add_comm (q i)]
      exact hsep j i hij
  have hi (i : Fin n) : D - p i*D ≤ q i + (∑ j, p j*q j) - 2*(∑ j, p j*T i j) := by
    have hi' := sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (h i j) (hp j))
    simpa only [mul_sub, mul_add, mul_ite, mul_zero, mul_left_comm (p _) 2,
      sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← sum_mul,
      ← mul_sum, hs, one_mul] using hi'
  have hh := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (hi i) (hp i))
  simp only [mul_sub, mul_add, mul_left_comm (p _) 2, ← mul_assoc (p _) (p _) D,
    ← sq, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, hs, one_mul] at hh
  linarith

/-- Expected separation for random weights, including weights depending
on the Gaussian sample. -/
theorem menu_separation_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (p : Ω → Fin n → ℝ)
    (q : Fin n → ℝ) (T : Fin n → Fin n → ℝ)
    (hm : ∀ i, Measurable fun ω => p ω i)
    (hp : ∀ ω i, 0 ≤ p ω i) (hs : ∀ ω, ∑ i, p ω i = 1)
    (hsym : ∀ i j, T i j = T j i) (hdiag : ∀ i, T i i = q i)
    (hsep : ∀ i j, i < j → D ≤ q i + q j - 2*T i j) :
    D*(∫ ω, 1 - ∑ i, p ω i^2 ∂μ) ≤
      2*((∫ ω, ∑ i, p ω i*q i ∂μ) - ∫ ω, ∑ i, p ω i*∑ j, p ω j*T i j ∂μ) := by
  have hb (i : Fin n) {f : Ω → ℝ} (hf : Integrable f μ) :
      Integrable (fun ω => p ω i*f ω) μ := by
    refine hf.bdd_mul (hm i).aestronglyMeasurable (c := 1) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hp ω i)]
    exact (single_le_sum (f := p ω) (fun j _ => hp ω j) (mem_univ i)).trans_eq (hs ω)
  have hq : Integrable (fun ω => ∑ i, p ω i*q i) μ :=
    integrable_finsetSum _ fun i _ => hb i (integrable_const _)
  have ht : Integrable (fun ω => ∑ i, p ω i*∑ j, p ω j*T i j) μ :=
    integrable_finsetSum _ fun i _ => hb i (integrable_finsetSum _ fun j _ =>
      hb j (integrable_const _))
  have hl : Integrable (fun ω => 1 - ∑ i, p ω i^2) μ := by
    refine (integrable_const _).sub (integrable_finsetSum _ fun i _ => ?_)
    simpa only [sq, mul_one] using hb i (hb i (integrable_const 1))
  rw [← integral_sub hq ht, ← integral_const_mul, ← integral_const_mul]
  exact integral_mono (hl.const_mul _) ((hq.sub ht).const_mul _) fun ω =>
    menu_separation (p ω) q T (hp ω) (hs ω) hsym hdiag hsep

end OracleCount.PseudoRegular
