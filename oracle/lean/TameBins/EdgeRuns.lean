module

public import TameBins.EdgeInterface
public import CountClt.Field
import Mathlib.Tactic

/-!
# Runs of bad cells

`runBound`: a run of `u` cells contains about `√u` windows of about `√u` cells that do not meet. The
approximations of the events at the centres of these windows are independent, and the error of each is
exponentially small in `√u`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Edge
open OracleCount (Batch poissonSample)
open OracleCount.CLT

variable {y : ℕ → ℝ} {N : ℕ} {C κ p₀ : ℝ}

/-- `K` windows, each with `q` cells on both sides of its centre. -/
theorem run_windows (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) {S : ℕ → Set Batch}
    (hy : ∀ j < N, y j < y (j + 1))
    (hS : ∀ q j : ℕ, 1 ≤ q → q ≤ j → j + q < N → ∃ S' : Set Batch,
      MeasurableSet[countField (Icc (y (j - q)) (y (j + q + 1)))] S' ∧
      p₀ ≤ (poissonSample μ n).real S' ∧
      (poissonSample μ n).real (S' \ S j) ≤ C * Real.exp (-(κ * q)))
    {i j q K : ℕ} (hq : 1 ≤ q) (hK : i + K * (2 * q + 2) ≤ j) (hj : j ≤ N) :
    (poissonSample μ n).real {w | ∀ k ∈ Finset.Ico i j, w ∉ S k} ≤
      Real.exp (-(p₀ * K)) + K * (C * Real.exp (-(κ * q))) := by
  set P := poissonSample μ n
  let l (k : Fin K) : ℕ := i + k * (2 * q + 2)
  have hl (k : Fin K) : l k + (2 * q + 2) ≤ j := by
    have : ((k : ℕ) + 1) * (2 * q + 2) ≤ K * (2 * q + 2) := Nat.mul_le_mul_right _ k.2
    simp only [l]; linarith
  have h (k : Fin K) : ∃ S' : Set Batch,
      MeasurableSet[countField (Icc (y (l k)) (y (l k + q + q + 1)))] S' ∧ p₀ ≤ P.real S' ∧
      P.real (S' \ S (l k + q)) ≤ C * Real.exp (-(κ * q)) := by
    have := hS q (l k + q) hq (by omega) (by have := hl k; omega)
    rwa [Nat.add_sub_cancel] at this
  choose T hT h1 h2 using h
  let A (k : Fin K) : Set ℝ := Icc (y (l k)) (y (l k + q + q + 1))
  have lt {a b : ℕ} (hab : a < b) (hb : b ≤ N) : y a < y b := by
    induction b, hab using Nat.le_induction with
    | base => exact hy a hb
    | succ b _ ih => exact (ih (by omega)).trans (hy b hb)
  have key (a b : Fin K) (hab : a < b) : Disjoint (A a) (A b) := by
    refine disjoint_left.2 fun x ha hb => absurd (ha.2.trans_lt (lt ?_ ?_)) (not_lt.2 hb.1)
    · have : ((a : ℕ) + 1) * (2 * q + 2) ≤ b * (2 * q + 2) := Nat.mul_le_mul_right _ hab
      simp only [l]; linarith
    · have := hl b; omega
  have hd : Pairwise fun a b => Disjoint (A a) (A b) := fun a b hab => by
    rcases lt_or_gt_of_ne hab with h | h
    exacts [key a b h, (key b a h).symm]
  have hind := (field_iIndep μ n hd).meas_iInter (s := fun k => (T k)ᶜ) fun k => (hT k).compl
  have hsub : {w | ∀ k ∈ Finset.Ico i j, w ∉ S k} ⊆
      (⋂ k, (T k)ᶜ) ∪ ⋃ k, T k \ S (l k + q) := by
    intro w hw
    by_cases hT' : ∃ k, w ∈ T k
    · obtain ⟨k, hk⟩ := hT'
      refine .inr (mem_iUnion.2 ⟨k, hk, hw _ (Finset.mem_Ico.2 ⟨?_, ?_⟩)⟩)
      · simp only [l]; omega
      · have := hl k; omega
    · exact .inl (mem_iInter.2 fun k hk => hT' ⟨k, hk⟩)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · rw [measureReal_def, hind, ENNReal.toReal_prod]
    calc ∏ k, (P (T k)ᶜ).toReal ≤ ∏ _k : Fin K, Real.exp (-p₀) := by
          refine Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) fun k _ => ?_
          have h3 := probReal_compl_eq_one_sub (μ := P) (countField_le _ _ (hT k))
          rw [measureReal_def] at h3
          linarith [h1 k, Real.add_one_le_exp (-p₀)]
      _ = _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_natCast_mul]
          congr 1; ring
  · refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun k _ => h2 k).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Runs of bad cells.** -/
theorem runBound : RunBound := by
  intro C κ p₀ hC hκ hp
  refine ⟨Real.exp p₀ + C * (2 / κ), min (p₀ / 6) (κ / 2), by positivity, by positivity,
    fun μ _ n N y S hy _ hS i j hij hj => ?_⟩
  set P := poissonSample μ n
  set c := min (p₀ / 6) (κ / 2)
  set u := j - i with hu
  rcases Nat.eq_zero_or_pos u with h0 | h0
  · rw [h0]
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have : 0 < C * (2 / κ) := by positivity
    linarith [measureReal_le_one (μ := P) (s := {w | ∀ k ∈ Finset.Ico i j, w ∉ S k}),
      Real.one_le_exp hp.le]
  set r := √(u : ℝ) with hr
  have r1 : 1 ≤ r := Real.one_le_sqrt.2 (by exact_mod_cast h0)
  have r2 : r * r = u := Real.mul_self_sqrt (Nat.cast_nonneg u)
  set q := ⌈r⌉₊
  have q1 : r ≤ q := Nat.le_ceil r
  have q2 : (q : ℝ) < r + 1 := Nat.ceil_lt_add_one (by linarith)
  have q0 : 1 ≤ q := by exact_mod_cast r1.trans q1
  set K := u / (2 * q + 2)
  have hK : K * (2 * q + 2) ≤ u := Nat.div_mul_le_self _ _
  have hK' : (u : ℝ) < (K + 1) * (2 * q + 2) := by
    rw [mul_comm]; exact_mod_cast Nat.lt_mul_div_succ u (b := 2 * q + 2) (by omega)
  have k1 : r / 6 ≤ K + 1 := by
    have h3 : r * r < (K + 1) * (6 * r) := by
      rw [r2]; exact hK'.trans_le (by gcongr; linarith)
    nlinarith
  have k2 : (K : ℝ) ≤ r := by
    have h3 : (K : ℝ) * (2 * q + 2) ≤ r * r := by rw [r2]; exact_mod_cast hK
    have h4 : (K : ℝ) * r ≤ K * (2 * q + 2) := by gcongr; linarith
    exact le_of_mul_le_mul_right (h4.trans h3) (by linarith)
  refine (run_windows μ n hy hS q0 (K := K) (by omega) hj).trans ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : c * r ≤ p₀ / 6 * r := by gcongr; exact min_le_left _ _
    nlinarith
  · have h3 : κ / 2 * r ≤ Real.exp (κ / 2 * r) := by linarith [Real.add_one_le_exp (κ / 2 * r)]
    have h4 : r ≤ 2 / κ * Real.exp (κ / 2 * r) := by
      calc r = 2 / κ * (κ / 2 * r) := by field_simp
        _ ≤ _ := by gcongr
    calc K * (C * Real.exp (-(κ * q))) ≤ r * (C * Real.exp (-(κ * r))) := by gcongr
      _ ≤ 2 / κ * Real.exp (κ / 2 * r) * (C * Real.exp (-(κ * r))) := by gcongr
      _ = C * (2 / κ) * Real.exp (-(κ / 2 * r)) := by
        rw [show -(κ / 2 * r) = κ / 2 * r + -(κ * r) by ring, Real.exp_add]; ring
      _ ≤ _ := by gcongr; exact min_le_right _ _

end TameBins.Edge
