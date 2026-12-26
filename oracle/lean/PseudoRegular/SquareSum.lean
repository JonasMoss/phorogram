module

public import PseudoRegular.ClipMoment
public import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-! Two-sided concentration at a linear threshold for independent squares. -/
open MeasureTheory ProbabilityTheory Real Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
  [IsProbabilityMeasure P] {U : ι → Ω → ℝ} {T t x : ℝ}

private theorem clip_sum_tail (h : ∀ i, LightSquare P (U i) T) (hi : iIndepFun U P)
    (ht : 0 ≤ T) (hs : |t| ≤ 1/4) (hl : 1 ≤ |t| * T) (x : ℝ) :
    P.real {w | x ≤ t * (∑ i, min (U i w) T - ∑ i, ∫ v, U i v ∂P)} ≤
      exp (Fintype.card ι * (385*t^2) - x) := by
  let Y (i : ι) (w : Ω) := exp (t * min (U i w) T)
  have hm (i) : Measurable (Y i) := by
    have := (h i).meas
    unfold Y
    fun_prop
  have hi' : iIndepFun Y P :=
    hi.comp (fun _ z => exp (t * min z T)) (by intro; fun_prop)
  have hg : Integrable (fun w => ∏ i, Y i w) P := by
    apply Integrable.of_bound (by fun_prop) (∏ _i : ι, exp (|t| * T))
    filter_upwards with w
    rw [Real.norm_of_nonneg (Finset.prod_nonneg (fun i _ => (exp_pos _).le))]
    refine Finset.prod_le_prod₀ (fun i _ => (exp_pos _).le) (fun i _ => exp_monotone ?_)
    exact mul_le_mul (le_abs_self _) (min_le_right _ _) (le_min ((h i).nn w) ht) (abs_nonneg _)
  let a := x + t * ∑ i, ∫ v, U i v ∂P
  have hb := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun w => Finset.prod_nonneg (fun i _ => (exp_pos _).le)) hg (exp a)
  rw [hi'.integral_fun_prod_eq_prod_integral (fun i => (hm i).aestronglyMeasurable)] at hb
  apply le_of_mul_le_mul_left _ (exp_pos a)
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (exp_pos a).le).trans
    (hb.trans ((Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun w => (exp_pos _).le)
      (fun i _ => (h i).mgf ht hs hl)).trans_eq ?_))
  · intro w hw
    change x ≤ _ at hw
    change exp a ≤ ∏ i, exp (t * min (U i w) T)
    rw [← exp_sum,← Finset.mul_sum,exp_le_exp]
    unfold a
    linarith
  · rw [← exp_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,← exp_add]
    unfold a
    ring_nf


theorem square_sum_tail (h : ∀ i, LightSquare P (U i) T) (hi : iIndepFun U P)
    (ht : 0 < T) (hs : 0 < t) (hs' : t ≤ 1/4) (hl : 1 ≤ t*T) (x : ℝ) :
    P.real {w | x ≤ |∑ i, U i w - ∑ i, ∫ v, U i v ∂P|} ≤
      2 * exp (Fintype.card ι * (385*t^2) - t*x) + Fintype.card ι * (2 * exp (-T)) := by
  let E (s : ℝ) := {w | t*x ≤ s * (∑ i, min (U i w) T - ∑ i, ∫ v, U i v ∂P)}
  let A (i : ι) := {w | T ≤ U i w}
  have hp := clip_sum_tail h hi ht.le (t := t) (by rwa [abs_of_pos hs])
    (by rwa [abs_of_pos hs]) (t*x)
  have hn := clip_sum_tail h hi ht.le (t := -t) (by rwa [abs_neg,abs_of_pos hs])
    (by rwa [abs_neg,abs_of_pos hs]) (t*x)
  rw [neg_sq] at hn
  rw [two_mul]
  refine (measureReal_mono (s₂ := (E t ∪ E (-t)) ∪ ⋃ i ∈ Finset.univ, A i)
    ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add hp hn)) ?_))
  · intro w hw
    by_cases ha : ∃ i, T ≤ U i w
    · obtain ⟨i,hi'⟩ := ha
      exact Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hi'⟩)
    push Not at ha
    left
    change x ≤ |∑ i, U i w - ∑ i, ∫ v, U i v ∂P| at hw
    simp only [E,mem_union,mem_ofPred_eq,min_eq_left (ha _).le]
    rcases le_abs.mp hw with hh | hh
    · exact Or.inl (mul_le_mul_of_nonneg_left hh hs.le)
    · right
      rw [neg_mul,← mul_neg]
      exact mul_le_mul_of_nonneg_left hh hs.le
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    simpa only [nsmul_eq_mul,Finset.card_univ] using
      Finset.sum_le_card_nsmul Finset.univ (fun i => P.real (A i)) (2 * exp (-T))
        (fun i _ => (h i).tail T ht le_rfl)

/-- The constants are uniform in the index type and the individual laws. -/
theorem square_sum_exp {B ε : ℝ} (hb : 0 < B) (he : 0 < ε) :
    ∃ c L : ℝ, 0 < c ∧ ∀ T : ℝ, L ≤ T →
      ∀ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] (U : ι → Ω → ℝ), (Fintype.card ι : ℝ) ≤ B*T →
      (∀ i, LightSquare P (U i) T) → iIndepFun U P →
      P.real {w | ε*T ≤ |∑ i, U i w - ∑ i, ∫ v, U i v ∂P|} ≤
        (2+4*B) * exp (-(c*T)) := by
  let s := min (1/4) (ε/(770*B))
  have hs : 0 < s := by unfold s; positivity
  let c := min (1/2) (s*ε/2)
  refine ⟨c,1/s,by unfold c; positivity,?_⟩
  intro T hT Ω ι _ _ P _ U hn h hi
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hl : 1 ≤ s*T := by rw [mul_comm]; exact (div_le_iff₀ hs).mp hT
  have hc : c ≤ s*ε/2 := min_le_right _ _
  have hd : c ≤ 1/2 := min_le_left _ _
  refine (square_sum_tail h hi ht hs (min_le_left _ _) hl (ε*T)).trans ?_
  rw [add_mul]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_monotone
    have hu := (le_div_iff₀ (by positivity : 0 < 770*B)).mp
      (show s ≤ ε/(770*B) from min_le_right _ _)
    linarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ 385*s^2 by positivity),
      mul_le_mul_of_nonneg_right hu (mul_pos hs ht).le,mul_le_mul_of_nonneg_right hc ht.le]
  · calc
      _ ≤ B*T * (2 * exp (-T)) := by gcongr
      _ ≤ 4*B * (exp (T/2) * exp (-T)) := by
        have hu : T ≤ 2 * exp (T/2) := by linarith [add_one_le_exp (T/2)]
        linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ B*exp (-T) by positivity)]
      _ ≤ _ := by
        rw [← exp_add]
        exact mul_le_mul_of_nonneg_left (exp_monotone (by
          linarith [mul_le_mul_of_nonneg_right hd ht.le])) (by positivity)

end OracleCount.PseudoRegular
