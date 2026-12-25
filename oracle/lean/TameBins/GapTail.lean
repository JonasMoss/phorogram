module

public import TameBins.NearBasic
public import TameBins.LinksExist
import Mathlib.Tactic

/-!
# Few observations in an interval

The probability that an interval has less than 4/5 of its expected number `ν` of observations is at
most `exp (-ν/200)` (`few_obs`).
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace TameBins.Gap
open FreeCuts (Knot below upto)

variable {f : ℝ → ℝ} {n : ℕ} {p q : ℝ}

/-- The observations in `[p,q]` have the numbers `below X p`, …, `upto X q - 1`. -/
theorem card_Icc (X : Fin n → ℝ) (h : p ≤ q) :
    (Finset.univ.filter fun i => X i ∈ Icc p q).card + below X p = upto X q := by
  classical
  unfold below upto
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_Icc]
    constructor
    · rintro (k | k) <;> linarith
    · intro k; rcases lt_or_ge (X i) p with k' | k'
      exacts [.inr k', .inl ⟨k', k⟩]
  · refine Finset.disjoint_left.2 fun i h1 h2 => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Icc] at h1 h2
    linarith

/-- **Few observations are unlikely.** -/
theorem few_obs (hf : Density f) (n : ℕ) (h : p ≤ q) : ∃ Bad : Set (Fin n → ℝ), MeasurableSet Bad ∧
    (samples f n).real Bad ≤ Real.exp (-(1 / 200 * (n * ∫ x in p..q, f x))) ∧
    ∀ X ∉ Bad, 4 / 5 * (n * ∫ x in p..q, f x) ≤ (upto X q : ℝ) - below X p := by
  classical
  have := hf.prob
  have := hf.prob_samples n
  set m := ∫ x in p..q, f x with hm
  have hm0 : 0 ≤ m := hf.mass_nonneg h
  have hm1 : m ≤ 1 := hf.mass_le_one h
  have hr : (law f).real (Icc p q) = m := by
    refine (hf.real_eq measurableSet_Icc).trans ?_
    rw [hm, intervalIntegral.integral_of_le h, integral_Icc_eq_integral_Ioc]
  set N : (Fin n → ℝ) → ℕ := fun X => (Finset.univ.filter fun i => X i ∈ Icc p q).card with hN
  let g : ℝ → ℝ := fun x => 1 - (1 / 5) * (Icc p q).indicator (fun _ => (1 : ℝ)) x
  have g1 {x} (hx : x ∈ Icc p q) : g x = 4 / 5 := by simp only [g, indicator_of_mem hx]; norm_num
  have g2 {x} (hx : x ∉ Icc p q) : g x = 1 := by simp only [g, indicator_of_notMem hx]; norm_num
  have gn (x) : 0 ≤ g x := by
    by_cases hx : x ∈ Icc p q
    · rw [g1 hx]; norm_num
    · rw [g2 hx]; norm_num
  have iI : Integrable ((Icc p q).indicator fun _ => (1 : ℝ)) (law f) :=
    (integrable_const 1).indicator measurableSet_Icc
  have gi : Integrable g (law f) := (integrable_const 1).sub (iI.const_mul _)
  have gm : ∫ x, g x ∂law f = 1 - 1 / 5 * m := by
    have e : ∫ x, g x ∂law f = ∫ _, (1 : ℝ) ∂law f -
        ∫ x, 1 / 5 * (Icc p q).indicator (fun _ => (1 : ℝ)) x ∂law f :=
      integral_sub (integrable_const 1) (iI.const_mul _)
    rw [e, integral_const_mul, integral_indicator measurableSet_Icc]
    simp [hr]
  have hprod (X : Fin n → ℝ) : ∏ i, g (X i) = (4 / 5) ^ N X := by
    rw [hN, ← Finset.prod_const, ← Finset.prod_filter_mul_prod_filter_not _ (fun i => X i ∈ Icc p q),
      Finset.prod_congr rfl fun i hi => g1 (Finset.mem_filter.1 hi).2,
      Finset.prod_congr (s₂ := Finset.univ.filter fun i => X i ∉ Icc p q) rfl fun i hi =>
        g2 (Finset.mem_filter.1 hi).2, Finset.prod_const_one, mul_one]
  have gmeas : Measurable g := measurable_const.sub
    ((measurable_const.indicator measurableSet_Icc).const_mul _)
  set ν := n * m
  have hν : 0 ≤ ν := by positivity
  set t := Real.exp (-(24 / 125 * ν))
  refine ⟨{X | t ≤ ∏ i, g (X i)}, measurableSet_le measurable_const
    (Finset.measurable_prod _ fun i _ => gmeas.comp (measurable_pi_apply i)), ?_, fun X hX => ?_⟩
  · have hint : Integrable (fun X : Fin n → ℝ => ∏ i, g (X i)) (samples f n) :=
      Integrable.fintype_prod fun _ => gi
    have k := mul_meas_ge_le_integral_of_nonneg (μ := samples f n)
      (ae_of_all _ fun X : Fin n → ℝ => Finset.prod_nonneg fun i _ => gn (X i)) hint t
    have k2 : ∫ X : Fin n → ℝ, ∏ i, g (X i) ∂samples f n = (1 - 1 / 5 * m) ^ n := by
      rw [samples, integral_fintype_prod_eq_pow g, gm, Fintype.card_fin]
    rw [k2] at k
    have k3 : (1 - 1 / 5 * m) ^ n ≤ Real.exp (-(1 / 5 * ν)) := by
      have := Real.add_one_le_exp (-(1 / 5 * m))
      have h0 : 0 ≤ 1 - 1 / 5 * m := by linarith
      have h1 : 1 - 1 / 5 * m ≤ Real.exp (-(1 / 5 * m)) := by linarith
      refine (pow_le_pow_left₀ h0 h1 n).trans_eq ?_
      rw [← Real.exp_natCast_mul]; congr 1; simp only [ν]; ring
    have k4 := k.trans k3
    rw [mul_comm, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub] at k4
    refine k4.trans (Real.exp_le_exp.2 ?_)
    linarith
  · by_contra! hc
    refine hX ?_
    have e : (N X : ℝ) = upto X q - below X p := by
      have := card_Icc X h
      have : ((N X : ℕ) : ℝ) + below X p = upto X q := by exact_mod_cast this
      linarith
    rw [← e] at hc
    simp only [mem_ofPred_eq, hprod]
    have h1 : Real.exp (-(24 / 100)) ≤ 4 / 5 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg (by norm_num))
      norm_num
    calc t ≤ Real.exp (N X * (-(24 / 100))) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (-(24 / 100)) ^ N X := Real.exp_natCast_mul _ _
      _ ≤ _ := by gcongr

end TameBins.Gap
