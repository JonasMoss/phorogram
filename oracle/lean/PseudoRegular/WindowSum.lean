module

public import PseudoRegular.Window
public import PseudoRegular.SquareSum
import Mathlib.Tactic

/-! Exponential control of the sum of squared maximal prefix errors.
This bound is simultaneous in all choices of positions within the windows. -/
open MeasureTheory ProbabilityTheory Real Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

theorem nonneg_sum_exp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ι → Ω → ℝ} {T B : ℝ} (ht : 0 < T) (hb : 0 < B)
    (hn : (Fintype.card ι:ℝ) ≤ B*T) (hm : ∀ i, Measurable (U i))
    (hu : ∀ i w, 0 ≤ U i w) (hi : iIndepFun U P)
    (hp : ∀ i x, 0 < x → x ≤ T → P.real {w | x ≤ U i w} ≤ 2 * exp (-x)) :
    P.real {w | (24*B+2)*T ≤ ∑ i, U i w} ≤ (1+4*B)*exp (-(T/2)) := by
  let Y (i : ι) (w : Ω) := exp (min (U i w) T / 2)
  have hy (i) : Measurable (Y i) := by unfold Y; fun_prop
  have hi' : iIndepFun Y P :=
    hi.comp (fun _ z => exp (min z T / 2)) (by intro; fun_prop)
  have hg : Integrable (fun w => ∏ i, Y i w) P := by
    apply Integrable.of_bound (by fun_prop) (∏ _i : ι, exp (T/2))
    filter_upwards with w
    rw [Real.norm_of_nonneg (Finset.prod_nonneg (fun i _ => (exp_pos _).le))]
    exact Finset.prod_le_prod₀ (fun i _ => (exp_pos _).le) fun i _ =>
      exp_monotone (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  let a := (24*B+2)*T/2
  let E := {w | exp a ≤ ∏ i, Y i w}
  let A (i : ι) := {w | T ≤ U i w}
  have hE : P.real E ≤ exp (-(T/2)) := by
    have h := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun w => Finset.prod_nonneg (fun i _ => (exp_pos _).le)) hg (exp a)
    rw [hi'.integral_fun_prod_eq_prod_integral (fun i => (hy i).aestronglyMeasurable)] at h
    apply le_of_mul_le_mul_left _ (exp_pos a)
    refine h.trans ((Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun w => (exp_pos _).le)
      (fun i _ => (clipped_exp (hm i) (hu i) ht.le (hp i)).2.trans
        (show (12:ℝ) ≤ exp 12 by linarith [add_one_le_exp 12]))).trans ?_)
    rw [← exp_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← exp_add,exp_le_exp]
    unfold a
    linarith
  rw [add_mul 1,one_mul]
  refine (measureReal_mono (s₂ := E ∪ ⋃ i ∈ Finset.univ, A i)
    ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans (add_le_add hE ?_))
  · intro w hw
    by_cases ha : ∃ i, T ≤ U i w
    · obtain ⟨i,hi''⟩ := ha
      exact Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hi''⟩)
    push Not at ha
    left
    simp only [E,mem_ofPred_eq,a,Y,min_eq_left (ha _).le,← exp_sum,← Finset.sum_div,exp_le_exp]
    exact div_le_div_of_nonneg_right hw (by norm_num)
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 * exp (-T)) (fun i _ => hp i T ht le_rfl)).trans ?_
    rw [nsmul_eq_mul,Finset.card_univ]
    calc
      _ ≤ B*T * (2 * exp (-T)) := by gcongr
      _ ≤ 4*B * (exp (T/2) * exp (-T)) := by
        have h : T ≤ 2 * exp (T/2) := by linarith [add_one_le_exp (T/2)]
        linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ B*exp (-T) by positivity)]
      _ = _ := by rw [← exp_add]; ring_nf


theorem window_sum_exp {ι : Type*} [Fintype ι] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} {T B v M : ℝ} {l r : ι → ℝ}
    (ht : 0 < T) (hb : 0 < B) (hv : T ≤ v) (hn : (Fintype.card ι:ℝ) ≤ B*T)
    (hl : ∀ i, l i ≤ r i)
    (hd : Pairwise (fun i j => Disjoint (Ico (l i) (r i)) (Ico (l j) (r j))))
    (hm : ∀ i a b, l i ≤ a → a ≤ b → b ≤ r i → μ.real (Ico a b) ≤ M*(b-a))
    (hμ : ∀ i, n * μ.real (Ico (l i) (r i)) ≤ v) :
    (poissonSample μ n).real {w | ∃ t : ι → ℝ, (∀ i, t i ∈ Icc (l i) (r i)) ∧
      16*v*((24*B+2)*T) ≤ ∑ i, residual μ n w (l i) (t i) ^ 2} ≤
      (1+4*B)*exp (-(T/2)) := by
  let U (i : ι) (w : Batch) := swing μ n (l i) (r i) w ^ 2 / (16*v)
  have hv' := ht.trans_le hv
  have hi : iIndepFun U (poissonSample μ n) :=
    (swing_indep (μ := μ) n hl hd).comp (fun _ z => z ^ 2 / (16*v)) (by intro; fun_prop)
  have hm' (i) : Measurable (U i) := ((swing_meas μ n (l i) (r i)).pow_const 2).div_const _
  refine (measureReal_mono ?_).trans (nonneg_sum_exp ht hb hn hm'
    (fun i w => by unfold U; positivity) hi (fun i x hx hx' =>
      swing_tail (hl i) (hm i) hx (hx'.trans hv) (hμ i)))
  rintro w ⟨t,ht',hs⟩
  simp only [mem_ofPred_eq,U,← Finset.sum_div]
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine hs.trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (residual_le_swing n w (hm i) (ht' i)) 2

end OracleCount.PseudoRegular
