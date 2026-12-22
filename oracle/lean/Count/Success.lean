module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! A lower-tail estimate for the number of successes in independent events. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped Classical

noncomputable section
@[expose] public section
namespace OracleCount

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ι → Set Ω} {p : ℝ}

private lemma indicator_laplace {E : Set Ω} (hp : 0 < p)
    (hE : MeasurableSet E) (hprob : p ≤ P.real E) :
    (∫ w, exp (-(E.indicator (fun _ => (1:ℝ)) w)) ∂P) ≤ exp (-(p/2)) := by
  have hhalf : exp (-1) ≤ 1/2 := by
    rw [exp_neg, ← one_div, one_div_le_one_div (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (1:ℝ)]
  have hm : 1/2 * p ≤ (1 - exp (-1)) * P.real E :=
    mul_le_mul (by linarith) hprob hp.le (by linarith)
  have he : (fun w => exp (-(E.indicator (fun _ => (1:ℝ)) w))) =
      fun w => 1 - (1 - exp (-1)) * E.indicator (fun _ => (1:ℝ)) w := by
    funext w
    by_cases hw : w ∈ E <;> simp [hw]
  rw [he, integral_sub (integrable_const 1) (((integrable_const (1:ℝ)).indicator hE).const_mul _),
    integral_const_mul, integral_indicator_const _ hE, smul_eq_mul, mul_one, integral_const,
    probReal_univ, one_smul]
  linarith only [hm, add_one_le_exp (-(p/2))]

/-- With independent events of probability at least p, observing fewer than
a quarter of p times the number of trials has exponentially small probability. -/
theorem few_successes (hp : 0 < p) (hm : ∀ i, MeasurableSet (G i))
    (hprob : ∀ i, p ≤ P.real (G i)) (hi : iIndepSet G P) :
    P.real {w | (((Finset.univ.filter fun i => w ∈ G i).card) : ℝ) < p / 4 * Fintype.card ι} ≤
      exp (-(p/4) * Fintype.card ι) := by
  let X (i : ι) := (G i).indicator (fun _ => (1:ℝ))
  let F (w : Ω) := exp (-(∑ i, X i w))
  let t := -(p/4) * Fintype.card ι
  have hX (i : ι) : Measurable (X i) := measurable_const.indicator (hm i)
  have he (w : Ω) : (∑ i, X i w) = ((Finset.univ.filter fun i => w ∈ G i).card : ℝ) := by
    simp only [X, Set.indicator, Finset.sum_boole]
  have hiX : iIndepFun X P := hi.iIndepFun_indicator
  have hF : Integrable F P := by
    have hf : Measurable F :=
      (Finset.measurable_fun_sum Finset.univ (fun i _ => hX i)).neg.exp
    apply Integrable.of_bound hf.aestronglyMeasurable 1
    refine ae_of_all _ fun w => ?_
    rw [norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff, he]
    exact neg_nonpos.mpr (by positivity)
  apply le_of_mul_le_mul_left _ (exp_pos t)
  calc
    _ ≤ exp t * P.real {w | exp t ≤ F w} := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos t).le
      refine measureReal_mono ?_
      intro w hw
      change exp t ≤ exp (-(∑ i, X i w))
      rw [he, exp_le_exp, show t = -(p/4 * Fintype.card ι) from neg_mul _ _]
      exact neg_le_neg (le_of_lt hw)
    _ ≤ ∫ w, F w ∂P := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ (fun _ => (exp_pos _).le)) hF _
    _ = ∏ i, ∫ w, exp (-(X i w)) ∂P := by
      simp only [F, ← Finset.sum_neg_distrib, exp_sum]
      exact hiX.integral_fun_prod_comp (f := fun _ x => exp (-x))
        (fun i => (hX i).aemeasurable) (fun _ => measurable_id.neg.exp.aestronglyMeasurable)
    _ ≤ ∏ _ : ι, exp (-(p/2)) := Finset.prod_le_prod₀
      (fun _ _ => integral_nonneg fun _ => (exp_pos _).le)
      (fun i _ => indicator_laplace hp (hm i) (hprob i))
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, ← exp_natCast_mul, ← exp_add]
      unfold t
      congr 1
      ring

end OracleCount
