module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

/-! # The inequality at one frequency

`cyclic_le` is Lemma 1 of the note. With a_i = e^{-x_i}, ā = e^{-x̄}, z_i = v_i - a_i v_{i+1} and
indices mod n, it says Re Σ (2 z_i w̄ - z_i v̄_i) ≤ n (1 - ā) |w|². -/

open Finset Complex
open scoped ComplexConjugate
noncomputable section
@[expose] public section
namespace OracleCount.EqualSpacing

/-- The function 1/(1+e^{-x}) is concave on [0,∞). -/
theorem concave_sigmoid : ConcaveOn ℝ (Set.Ici 0) Real.sigmoid := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) continuous_sigmoid.continuousOn
    differentiable_sigmoid.differentiableOn ?_
  rw [interior_Ici, Real.deriv_sigmoid]
  intro x hx y hy hxy
  have h1 := Real.sigmoid_monotone hxy
  have h2 : 2⁻¹ ≤ Real.sigmoid x := by
    rw [← Real.sigmoid_zero]; exact Real.sigmoid_monotone (le_of_lt hx)
  norm_num at h2
  dsimp only
  nlinarith

/-- One index: two completed squares, and a difference that telescopes. -/
theorem cyclic_term {a θ : ℝ} (h0 : 0 < a) (h1 : a ≤ 1) (p s w : ℂ) :
    2 * ((p - a * s) * conj w).re - ((p - a * s) * conj p).re ≤
      2 * normSq w * (θ ^ 2 + (1 - θ) ^ 2 * (2 * (1 + a)⁻¹ - 1)) +
        ((2 * (1 - θ) * (p * conj w).re - normSq p / 2) -
          (2 * (1 - θ) * (s * conj w).re - normSq s / 2)) := by
  have ha : (1 + a) ≠ 0 := by positivity
  rw [← sub_nonneg]
  have h2 : 0 ≤ normSq (p - a * s - (2 * θ : ℝ) * w) / 2 +
      (1 - a) * (1 + a) / 2 * normSq (s - (2 * (1 - θ) * (1 + a)⁻¹ : ℝ) * w) := by
    have := normSq_nonneg (p - a * s - (2 * θ : ℝ) * w)
    have := normSq_nonneg (s - (2 * (1 - θ) * (1 + a)⁻¹ : ℝ) * w)
    have : 0 ≤ (1 - a) := by linarith
    positivity
  refine h2.trans_eq ?_
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im]
  field_simp
  ring

/-- Lemma 1 of the note. -/
theorem cyclic_le {n : ℕ} (hn : 0 < n) {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) {v : ℕ → ℂ}
    (hv : v n = v 0) (w : ℂ) :
    ∑ i ∈ range n, (2 * ((v i - Real.exp (-x i) * v (i + 1)) * conj w).re -
        ((v i - Real.exp (-x i) * v (i + 1)) * conj (v i)).re) ≤
      n * ((1 - Real.exp (-((∑ i ∈ range n, x i) / n))) * normSq w) := by
  set b := Real.exp (-((∑ i ∈ range n, x i) / n)) with hb
  have hb0 : 0 < b := Real.exp_pos _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∑ i ∈ range n, (1 + Real.exp (-x i))⁻¹ ≤ n * (1 + b)⁻¹ := by
    have h := concave_sigmoid.le_map_sum (t := range n) (w := fun _ => (n : ℝ)⁻¹) (p := x)
      (fun _ _ => by positivity) (by simp [hn'.ne']) (fun i _ => hx i)
    simp only [smul_eq_mul, ← mul_sum, Real.sigmoid_def] at h
    rw [inv_mul_le_iff₀ hn'] at h
    rwa [hb, div_eq_inv_mul]
  set θ := (1 - b) / 2 with hθ
  refine (sum_le_sum fun i _ => cyclic_term (θ := θ) (Real.exp_pos (-x i))
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (hx i))) (v i) (v (i + 1)) w).trans ?_
  rw [sum_add_distrib, sum_range_sub', hv, sub_self, add_zero, ← mul_sum, sum_add_distrib,
    ← mul_sum, sum_sub_distrib, ← mul_sum]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  have hw := normSq_nonneg w
  have h3 : n * θ ^ 2 + (1 - θ) ^ 2 * (2 * (n * (1 + b)⁻¹) - n) = n * ((1 - b) / 2) := by
    rw [hθ]; field_simp; ring
  have h4 : n * θ ^ 2 + (1 - θ) ^ 2 * (2 * ∑ i ∈ range n, (1 + Real.exp (-x i))⁻¹ - n) ≤
      n * ((1 - b) / 2) := by
    rw [← h3]; gcongr
  calc _ ≤ 2 * normSq w * (n * ((1 - b) / 2)) := by gcongr
    _ = _ := by ring

end OracleCount.EqualSpacing
