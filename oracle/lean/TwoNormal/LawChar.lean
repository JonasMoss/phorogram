module

public import TwoNormal.LawSum
import Mathlib.Tactic

/-!
# The characteristic function of the sum, and the final estimate

Given the data outside of the flat intervals, the characteristic function of the sum is a product,
and each factor is close to that of a normal law (`Row.char_sum`). With the second moments this
gives `Row.stage`. The error consists of a part that tends to 0 with `e`, for a fixed number of
intervals, and a part that depends only on the greatest probability `ϖ` of an interval.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal.Law
open TameBins
open CantorBins.Stair (Stage norm_prod_sub_le)
open TameBins.FlatPiece (num smp Outside Restricts)
open OracleCount (iidLaw)

variable {n K : ℕ} {μ : Measure ℝ} {κ : Fin K → Measure ℝ} {a b p : Fin K → ℝ}
  {T : Fin K → ∀ m : ℕ, (Fin m → ℝ) → ℝ} {s B C A e t τ ϖ : ℝ}

/-- The part of the error that comes from the greatest probability of an interval. -/
def lump (s C τ ϖ : ℝ) : ℝ := 4 * τ ^ 3 * √ϖ * (s + C) + ϖ * s ^ 2 * τ ^ 4 / 8

/-- The part of the error for one interval that tends to 0. -/
def tiny (τ e : ℝ) : ℝ := e * (τ + τ ^ 2 / 2 + 4 * τ ^ 3)

/-- The factor of one interval in the characteristic function of the normal law. -/
def fac (s t p : ℝ) : ℂ := ((Real.exp (-(p * s * t ^ 2 / 2)) : ℝ) : ℂ)

theorem fac_norm (hs : 0 ≤ s) {p : ℝ} (hp : 0 ≤ p) : ‖fac s t p‖ ≤ 1 := by
  rw [fac, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

theorem Nearly.char' {κ : Measure ℝ} [IsProbabilityMeasure κ] {T : ∀ m : ℕ, (Fin m → ℝ) → ℝ}
    {p : ℝ} (h : Nearly n κ T p s B C A e) (hp : 0 < p) (hp1 : p ≤ 1) (hϖ : p ≤ ϖ)
    (hs : 0 ≤ s) (hC : 0 ≤ C) (he : 0 ≤ e) {m : ℕ} (hm : m ≤ n)
    (hA : |(m : ℝ) - n * p| ≤ A * √n) (ht : |t| ≤ τ) :
    ‖∫ y, Complex.exp ((t * T m y : ℝ) * Complex.I) ∂iidLaw κ m - fac s t p‖ ≤
      tiny τ e + p * lump s C τ ϖ := by
  refine (h.char hp hs hm hA t).trans ?_
  have hq : 0 < √p := Real.sqrt_pos.2 hp
  have hq2 : √p ^ 2 = p := Real.sq_sqrt hp.le
  have hq1 : √p ≤ 1 := Real.sqrt_le_one.2 hp1
  have hqϖ : √p ≤ √ϖ := Real.sqrt_le_sqrt hϖ
  have hτ : 0 ≤ τ := (abs_nonneg _).trans ht
  have hϖ0 : 0 ≤ ϖ := hp.le.trans hϖ
  have e1 : p ^ 2 / √p = p * √p := by
    rw [div_eq_iff hq.ne', mul_assoc, ← sq, hq2]; ring
  have t2 : t ^ 2 ≤ τ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have b1 : |t| * e ≤ τ * e := by gcongr
  have b2 : t ^ 2 / 2 * e ≤ τ ^ 2 / 2 * e := by gcongr
  have b3 : 4 * |t| ^ 3 * (√p * (p * s + e) + C * p ^ 2 / √p) ≤
      4 * τ ^ 3 * (e + p * √ϖ * (s + C)) := by
    have c1 : √p * (p * s + e) + C * p ^ 2 / √p = √p * e + p * √p * (s + C) := by
      rw [mul_div_assoc, e1]; ring
    rw [c1]
    have c2 : √p * e ≤ e := mul_le_of_le_one_left he hq1
    have c3 : p * √p * (s + C) ≤ p * √ϖ * (s + C) := by gcongr
    gcongr
  have b4 : (p * s * t ^ 2 / 2) ^ 2 / 2 ≤ p * (ϖ * s ^ 2 * τ ^ 4 / 8) := by
    calc _ = p * (p * s ^ 2 * (t ^ 2) ^ 2 / 8) := by ring
      _ ≤ p * (ϖ * s ^ 2 * (τ ^ 2) ^ 2 / 8) := by gcongr
      _ = _ := by ring
  rw [tiny, lump]
  linarith

namespace Row

/-- **The characteristic function of the sum.** -/
theorem char_sum (H : Row n μ κ a b p T s B C A e) {U : (Fin n → ℝ) → ℝ} (hU : Measurable U)
    (ho : ∀ k, Outside (Ico (a k) (b k)) fun X => (U X : ℂ)) (hϖ0 : 0 ≤ ϖ)
    (hϖ : ∀ k, p k ≤ ϖ) (h1 : ∑ k, p k ≤ 1) (ht : |t| ≤ τ) :
    ‖∫ X, Complex.exp ((t * (U X + ∑ k, st T a b k X) : ℝ) * Complex.I) ∂iidLaw μ n -
      (∫ X, Complex.exp ((t * U X : ℝ) * Complex.I) ∂iidLaw μ n) * ∏ k, fac s t (p k)‖ ≤
        K * (tiny τ e + 2 * e) + lump s C τ ϖ := by
  have := H.prob
  have := H.probs
  have hs := H.s_pos
  have hC := H.C_nonneg
  have he := H.e_pos
  have hτ : 0 ≤ τ := (abs_nonneg _).trans ht
  set P := iidLaw μ n
  let F (X : Fin n → ℝ) : ℂ := Complex.exp ((t * U X : ℝ) * Complex.I)
  let G (k : Fin K) (m : ℕ) (y : Fin m → ℝ) : ℂ := Complex.exp ((t * T k m y : ℝ) * Complex.I)
  let c (k : Fin K) (m : ℕ) : ℂ := ∫ y, G k m y ∂iidLaw (κ k) m
  have hF : Measurable F := by fun_prop
  have hF1 (X) : ‖F X‖ ≤ 1 := by simp only [F]; rw [Complex.norm_exp_ofReal_mul_I]
  have hG (k m) : Measurable (G k m) := by have := (H.near k).meas m; fun_prop
  have hG1 (k m y) : ‖G k m y‖ ≤ 1 := by simp only [G]; rw [Complex.norm_exp_ofReal_mul_I]
  have hc (k m) : ‖c k m‖ ≤ 1 := by
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ (hG1 k m))).trans ?_
    simp
  have e1 : ∫ X, Complex.exp ((t * (U X + ∑ k, st T a b k X) : ℝ) * Complex.I) ∂P =
      ∫ X, F X * ∏ k, c k (num (a k) (b k) X) ∂P := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun X => ?_)) (split_prod H.lt H.disj H.restr
      hF (fun k X Y h h' => ?_) hF1 hG hG1)
    · simp only [F, G, st]
      rw [← Complex.exp_sum, ← Complex.exp_add]
      congr 1
      push_cast
      rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    · have : U X = U Y := Complex.ofReal_injective (ho k X Y h h')
      simp only [F, this]
  have iF : Integrable F P := Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ hF1)
  have mc : Measurable fun X : Fin n → ℝ => ∏ k, c k (num (a k) (b k) X) :=
    Finset.measurable_prod _ fun k _ => meas_num (c k)
  have i2 : Integrable (fun X => F X * ∏ k, c k (num (a k) (b k) X)) P :=
    Integrable.of_bound (hF.mul mc).aestronglyMeasurable 1 (ae_of_all _ fun X => by
      rw [norm_mul, norm_prod]
      exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) (hF1 X)).trans
        (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => hc k _))
  rw [e1, ← integral_mul_const, ← integral_sub i2 (iF.mul_const _)]
  let bad (k : Fin K) : Set (Fin n → ℝ) := {X | ¬ |(num (a k) (b k) X : ℝ) - n * p k| ≤ A * √n}
  have i3 (k) : Integrable (fun X => tiny τ e + p k * lump s C τ ϖ +
      (bad k).indicator (fun _ => (2 : ℝ)) X) P :=
    (integrable_const _).add ((integrable_const _).indicator (bad_meas k))
  have hl : 0 ≤ lump s C τ ϖ := by unfold lump; positivity
  have ht0 : 0 ≤ tiny τ e := by unfold tiny; positivity
  refine (norm_integral_le_of_norm_le (integrable_finsetSum Finset.univ fun k _ => i3 k)
    (ae_of_all _ fun X => ?_)).trans ?_
  · change ‖F X * ∏ k, c k (num (a k) (b k) X) - F X * ∏ k, fac s t (p k)‖ ≤ _
    rw [← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hF1 X)).trans ((norm_prod_sub_le _ _ _
      (fun k => hc k _) fun k => fac_norm hs.le (H.p_pos k).le).trans
        (Finset.sum_le_sum fun k _ => ?_))
    by_cases hX : X ∈ bad k
    · rw [indicator_of_mem hX]
      have h2 := (norm_sub_le (c k (num (a k) (b k) X)) (fac s t (p k))).trans
        (add_le_add (hc k _) (fac_norm hs.le (H.p_pos k).le))
      have h3 := mul_nonneg (H.p_pos k).le hl
      linarith
    · rw [indicator_of_notMem hX, add_zero]
      exact (H.near k).char' (H.p_pos k) (H.p_le k) (hϖ k) hs.le hC he.le (FlatPiece.num_le _ _ X)
        (not_not.1 hX) ht
  · rw [integral_finsetSum _ fun k _ => i3 k]
    have h2 (k : Fin K) : ∫ X, (tiny τ e + p k * lump s C τ ϖ +
        (bad k).indicator (fun _ => (2 : ℝ)) X) ∂P ≤ tiny τ e + 2 * e + p k * lump s C τ ϖ := by
      rw [integral_add (integrable_const _) ((integrable_const _).indicator (bad_meas k)),
        integral_indicator_const _ (bad_meas k)]
      simp only [integral_const, probReal_univ, smul_eq_mul]
      have := H.far k
      linarith
    refine (Finset.sum_le_sum fun k _ => h2 k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right h1 hl
    linarith

end Row

end TwoNormal.Law
