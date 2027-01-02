module
public import FactorFour.Defs
public import H1Counts.Public
import Mathlib.Tactic

/-! Finite formulas for the loss and the score of a histogram. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
open GeneralPilot
variable {k n : ℕ} {w : ℝ} {t : Fin (k+1) → ℝ} {f : ℝ → ℝ}

theorem Density.h1 (hf : Density f) : H1Density f := by
  obtain ⟨K,hK⟩ := hf.smooth.exists_lipschitzOnWith (by norm_num) (convex_Icc 0 1) isCompact_Icc
  have hi : (uIcc (0:ℝ) 1) = Icc 0 1 := uIcc_of_le zero_le_one
  have ha : AbsolutelyContinuousOnInterval f 0 1 :=
    LipschitzOnWith.absolutelyContinuousOnInterval (hi ▸ hK)
  refine ⟨ha,?_,fun x hx => (hf.pos x hx).le,hf.mass⟩
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := (K:ℝ)^2) (by simp)
    ((measurable_deriv f).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hx.1 hx.2) hK) 2

theorem mono (hw : 0 ≤ w) (ht : t ∈ Cuts k w) : Monotone t :=
  Fin.monotone_iff_le_succ.mpr fun i => by linarith [ht.2.2 i]

theorem mem01 (hw : 0 ≤ w) (ht : t ∈ Cuts k w) (j : Fin (k+1)) : t j ∈ Icc (0:ℝ) 1 :=
  ⟨ht.1.symm.trans_le (mono hw ht (Fin.zero_le j)),(mono hw ht (Fin.le_last j)).trans_eq ht.2.1⟩

theorem step_eq (hm : Monotone t) (c : Fin k → ℝ) {i : Fin k} {x : ℝ}
    (hx : x ∈ Ico (t i.castSucc) (t i.succ)) : step t c x = c i := by
  rw [step,Finset.sum_eq_single_of_mem i (Finset.mem_univ i),indicator_of_mem hx]
  intro j _ hj
  apply indicator_of_notMem
  rintro ⟨h1,h2⟩
  rcases lt_or_gt_of_ne hj with h | h
  · exact absurd (h2.trans_le (hm (show j.succ ≤ i.castSucc from h))) (not_lt.mpr hx.1)
  · exact absurd (hx.2.trans_le (hm (show i.succ ≤ j.castSucc from h))) (not_lt.mpr h1)

theorem step_mul (t : Fin (k+1) → ℝ) (c : Fin k → ℝ) (g : ℝ → ℝ) (x : ℝ) :
    step t c x * g x = ∑ i, (Ico (t i.castSucc) (t i.succ)).indicator (fun y => c i * g y) x := by
  rw [step,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : x ∈ Ico (t i.castSucc) (t i.succ) <;> simp [hx]

theorem integral_ind {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (g : ℝ → ℝ) :
    (∫ x in (0:ℝ)..1, (Ico a b).indicator g x) = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Ico,inter_eq_right.mpr
    (Ico_subset_Icc_self.trans (Icc_subset_Icc ha hb)),
    intervalIntegral.integral_of_le hab,integral_Ico_eq_integral_Ioc]

theorem integrable_ind {a b : ℝ} {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) :
    IntervalIntegrable ((Ico a b).indicator g) volume 0 1 := by
  rw [intervalIntegrable_iff] at *
  exact hg.indicator measurableSet_Ico

theorem integral_step_mul (hw : 0 ≤ w) (ht : t ∈ Cuts k w) (c : Fin k → ℝ) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) :
    (∫ x in (0:ℝ)..1, step t c x * g x) = ∑ i, c i * ∫ x in t i.castSucc..t i.succ, g x := by
  simp_rw [step_mul]
  rw [intervalIntegral.integral_finsetSum fun i _ => integrable_ind (hg.const_mul _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_ind (mem01 hw ht _).1 (mono hw ht (Fin.castSucc_le_succ i)) (mem01 hw ht _).2,
    intervalIntegral.integral_const_mul]

theorem int_sum {ι : Type*} {u : Finset ι} {g : ι → ℝ → ℝ}
    (h : ∀ i ∈ u, IntervalIntegrable (g i) volume 0 1) :
    IntervalIntegrable (fun x => ∑ i ∈ u, g i x) volume 0 1 := by
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum u h

theorem step_int (t : Fin (k+1) → ℝ) (c : Fin k → ℝ) :
    IntervalIntegrable (step t c) volume 0 1 := by
  have : step t c = fun x => ∑ i, (Ico (t i.castSucc) (t i.succ)).indicator (fun _ => c i) x := rfl
  rw [this]
  exact int_sum fun i _ => integrable_ind intervalIntegrable_const

theorem integral_step_sq (hw : 0 ≤ w) (ht : t ∈ Cuts k w) (c : Fin k → ℝ) :
    (∫ x in (0:ℝ)..1, step t c x^2) = ∑ i, c i^2 * width t i := by
  simp_rw [sq]
  rw [integral_step_mul hw ht c (step_int t c)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (∫ x in t i.castSucc..t i.succ, step t c x) = ∫ x in t i.castSucc..t i.succ, c i := by
    have hl := mono hw ht (Fin.castSucc_le_succ i)
    rw [intervalIntegral.integral_of_le hl,intervalIntegral.integral_of_le hl,
      ← integral_Ico_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ico fun x hx => step_eq (mono hw ht) c hx
  rw [h,intervalIntegral.integral_const,smul_eq_mul,width]
  ring

theorem sum_steps (g : Fin (k+1) → ℝ) :
    ∑ i : Fin k, (g i.succ - g i.castSucc) = g (Fin.last k) - g 0 := by
  rw [Finset.sum_sub_distrib]
  have h1 := Fin.sum_univ_succ g
  have h2 := Fin.sum_univ_castSucc g
  linarith

/-- The probability of bin i. -/
def mass (f : ℝ → ℝ) (t : Fin (k+1) → ℝ) (i : Fin k) := ∫ x in t i.castSucc..t i.succ, f x
/-- The fraction of the sample in bin i. -/
def freq (X : Fin n → ℝ) (t : Fin (k+1) → ℝ) (i : Fin k) := sampleMass X (t i.castSucc) (t i.succ)

theorem test_step (hw : 0 ≤ w) (ht : t ∈ Cuts k w) (hf : Density f) (c : Fin k → ℝ) :
    test f (step t c) = ∑ i, (c i^2 * width t i - 2 * (c i * mass f t i)) := by
  rw [test,integral_step_sq hw ht,integral_step_mul hw ht c hf.h1.ac.continuousOn.intervalIntegrable,
    Finset.sum_sub_distrib,Finset.mul_sum]
  rfl

theorem loss_step (hf : Density f) (t : Fin (k+1) → ℝ) (c : Fin k → ℝ) :
    loss f (step t c) = test f (step t c) + ∫ x in (0:ℝ)..1, f x^2 := by
  have hc := hf.h1.ac.continuousOn
  have h2 : IntervalIntegrable (fun x => step t c x^2) volume 0 1 := by
    simp_rw [sq,step_mul]
    refine int_sum fun i _ => integrable_ind ((step_int t c).const_mul _)
  have h3 : IntervalIntegrable (fun x => step t c x * f x) volume 0 1 := by
    simp_rw [step_mul]
    exact int_sum fun i _ => integrable_ind (hc.intervalIntegrable.const_mul _)
  have h4 : IntervalIntegrable (fun x => f x^2) volume 0 1 := (hc.pow 2).intervalIntegrable
  rw [loss,test,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub h2
    (h3.const_mul 2),← intervalIntegral.integral_add (h2.sub (h3.const_mul 2))
    h4]
  exact intervalIntegral.integral_congr fun x _ => by ring

/-- The sample mean of a step function. -/
theorem mean_step (t : Fin (k+1) → ℝ) (X : Fin n → ℝ) (c : Fin k → ℝ) :
    (∑ i, step t c (X i)) / (n:ℝ) = ∑ i, c i * freq X t i := by
  simp only [step,freq,sampleMass]
  rw [Finset.sum_comm,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_div_assoc,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : t i.castSucc ≤ X j ∧ X j < t i.succ
  · rw [indicator_of_mem (show X j ∈ Ico _ _ from h)]; simp [h]
  · rw [indicator_of_notMem (show X j ∉ Ico _ _ from h)]; simp [h]

theorem score_step (hw : 0 ≤ w) (ht : t ∈ Cuts k w) (X : Fin n → ℝ) (c : Fin k → ℝ) :
    score X (step t c) = ∑ i, (c i^2 * width t i - 2 * (c i * freq X t i)) := by
  rw [score,integral_step_sq hw ht,Finset.sum_sub_distrib,← Finset.mul_sum,mean_step]

theorem width_pos (hw : 0 < w) (ht : t ∈ Cuts k w) (i : Fin k) : 0 < width t i :=
  hw.trans_le (ht.2.2 i)

private theorem height_best {l p c : ℝ} (hl : 0 < l) :
    (p/l)^2*l - 2*(p/l*p) ≤ c^2*l - 2*(c*p) := by
  have h : c^2*l - 2*(c*p) - ((p/l)^2*l - 2*(p/l*p)) = l*(c-p/l)^2 := by field_simp; ring
  nlinarith [mul_nonneg hl.le (sq_nonneg (c-p/l))]

/-- Among all histograms with cuts t, the bin averages have the smallest loss. -/
theorem average_best (hw : 0 < w) (ht : t ∈ Cuts k w) (hf : Density f) (c : Fin k → ℝ) :
    loss f (average f t) ≤ loss f (step t c) := by
  rw [average,loss_step hf,loss_step hf,test_step hw.le ht hf,test_step hw.le ht hf]
  exact add_le_add_left (Finset.sum_le_sum fun i _ => height_best (width_pos hw ht i)) _

/-- Among all histograms with cuts t, the empirical heights have the best training score. -/
theorem fitted_best (hw : 0 < w) (ht : t ∈ Cuts k w) (X : Fin n → ℝ) (c : Fin k → ℝ) :
    score X (fitted X t) ≤ score X (step t c) := by
  rw [fitted,score_step hw.le ht,score_step hw.le ht]
  exact Finset.sum_le_sum fun i _ => height_best (width_pos hw ht i)

end OracleCount.FactorFour
