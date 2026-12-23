module

public import PhiFinite.LawWindows
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # The mean over random windows as a function of θ

Section 9.1 of `oracle/notes/phi-law-finite.md`.

* `winMean_deriv`: the derivative in θ.
* `winMean_mem`: a quantity that does not depend on the window c is independent of c ∈ T.
* `winMean_mono`: monotonicity in F. -/

open Finset
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite

/-- The weights as products. -/
theorem winMean_prod (m : ℕ) (θ : ℝ) (F : Finset ℕ → ℝ) :
    winMean m θ F =
      ∑ T ∈ (range m).powerset, (∏ k ∈ range m, if k ∈ T then θ else 1 - θ) * F T := by
  refine sum_congr rfl fun T hT => ?_
  have hT := mem_powerset.1 hT
  rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, inter_eq_right.2 hT,
    show (range m).filter (fun k => k ∉ T) = range m \ T by ext k; simp,
    card_sdiff_of_subset hT, card_range]

/-- The windows other than c. -/
def restSum (m : ℕ) (θ : ℝ) (c : ℕ) (H : Finset ℕ → ℝ) : ℝ :=
  ∑ T ∈ ((range m).erase c).powerset, (∏ k ∈ (range m).erase c, if k ∈ T then θ else 1 - θ) * H T

/-- A sum over T, with and without c. -/
theorem winMean_split {m c : ℕ} (hc : c < m) (a b : ℝ) (θ : ℝ) (F : Finset ℕ → ℝ) :
    ∑ T ∈ (range m).powerset,
      (∏ k ∈ (range m).erase c, if k ∈ T then θ else 1 - θ) * (if c ∈ T then a else b) * F T =
      restSum m θ c fun T => b * F T + a * F (insert c T) := by
  have hc' := mem_range.2 hc
  conv_lhs => rw [← insert_erase hc', sum_powerset_insert (notMem_erase c _)]
  rw [erase_insert (notMem_erase c _), ← sum_add_distrib]
  refine sum_congr rfl fun T hT => ?_
  have h1 : c ∉ T := fun h => notMem_erase c _ (mem_powerset.1 hT h)
  have h2 : (∏ k ∈ (range m).erase c, if k ∈ insert c T then θ else 1 - θ) =
      ∏ k ∈ (range m).erase c, if k ∈ T then θ else 1 - θ :=
    prod_congr rfl fun k hk => by simp [(mem_erase.1 hk).1]
  rw [h2, ite_eq_right h1, ite_eq_left (mem_insert_self c T)]
  ring

theorem winMean_one {m c : ℕ} (hc : c < m) (θ : ℝ) (F : Finset ℕ → ℝ) :
    winMean m θ F = restSum m θ c fun T => (1 - θ) * F T + θ * F (insert c T) := by
  rw [winMean_prod, ← winMean_split hc]
  refine sum_congr rfl fun T _ => ?_
  rw [prod_erase_mul _ _ (mem_range.2 hc)]

/-- 9.1, the derivative. No probability space for the windows is needed. -/
theorem winMean_deriv (m : ℕ) (F : Finset ℕ → ℝ) (θ : ℝ) :
    HasDerivAt (fun x => winMean m x F)
      (∑ c ∈ range m, winMean m θ fun T => F (insert c T) - F (T.erase c)) θ := by
  have h1 (T : Finset ℕ) : HasDerivAt
      (fun x : ℝ => (∏ k ∈ range m, if k ∈ T then x else 1 - x) * F T)
      ((∑ c ∈ range m, (∏ k ∈ (range m).erase c, if k ∈ T then θ else 1 - θ) •
        (if c ∈ T then (1:ℝ) else -1)) * F T) θ := by
    refine (HasDerivAt.fun_finsetProd fun c _ => ?_).mul_const _
    split_ifs
    · exact hasDerivAt_id θ
    · exact (hasDerivAt_id θ).const_sub 1
  have h2 := HasDerivAt.fun_sum (u := (range m).powerset) fun T _ => h1 T
  simp only [← winMean_prod] at h2
  convert h2 using 1
  simp only [sum_mul, smul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun c hc => ?_
  rw [winMean_split (mem_range.1 hc), winMean_one (mem_range.1 hc)]
  refine sum_congr rfl fun T hT => ?_
  have h3 : c ∉ T := fun h => notMem_erase c _ (mem_powerset.1 hT h)
  simp only [insert_idem, erase_insert h3, erase_eq_of_notMem h3]
  ring

/-- If H does not depend on whether c is in T, then this event is independent of H. -/
theorem winMean_mem {m c : ℕ} (hc : c < m) {H : Finset ℕ → ℝ}
    (h : ∀ T, H (insert c T) = H (T.erase c)) (θ : ℝ) :
    winMean m θ (fun T => if c ∈ T then H T else 0) = θ * winMean m θ H ∧
      winMean m θ (fun T => if c ∈ T then 0 else H T) = (1 - θ) * winMean m θ H := by
  simp only [winMean_one hc, restSum, mul_sum]
  constructor <;> refine sum_congr rfl fun T hT => ?_ <;>
  · have h3 : c ∉ T := fun h => notMem_erase c _ (mem_powerset.1 hT h)
    have h4 := h T
    rw [erase_eq_of_notMem h3] at h4
    rw [ite_eq_right h3, ite_eq_left (mem_insert_self c T), h4]
    ring

theorem winMean_mono {m : ℕ} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {F H : Finset ℕ → ℝ}
    (h : ∀ T ⊆ range m, F T ≤ H T) : winMean m θ F ≤ winMean m θ H := by
  have h2 : 0 ≤ 1 - θ := by linarith
  exact sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (h T (mem_powerset.1 hT)) (by positivity)

end OracleCount.PhiFinite
