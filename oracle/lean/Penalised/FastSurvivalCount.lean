module
public import Penalised.FastSurvivalKernel
import Mathlib.Tactic

/-! Second moments of finite counts from a separation-dependent bound, allowing arbitrary dependence between events. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalCount
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local SurvivalPair SurvivalKernel
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def number (E : ℕ → Set Ω) (N : ℕ) (z : Ω) :=
  ∑ i ∈ Finset.range N, (E i).indicator (1 : Ω → ℝ) z

variable {E : ℕ → Set Ω} {N : ℕ}

omit [MeasurableSpace Ω] in
theorem nonneg (E : ℕ → Set Ω) (N : ℕ) (z : Ω) : 0 ≤ number E N z :=
  Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

omit [MeasurableSpace Ω] in
theorem le_count (E : ℕ → Set Ω) (N : ℕ) (z : Ω) : number E N z ≤ N := by
  have hb (i : ℕ) (_ : i ∈ Finset.range N) : (E i).indicator (1 : Ω → ℝ) z ≤ 1 := by
    by_cases hi : z ∈ E i <;> simp [hi]
  simpa [number] using Finset.sum_le_card_nsmul _ _ _ hb

theorem meas (hm : ∀ i, MeasurableSet (E i)) (N : ℕ) : Measurable (number E N) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_one.indicator (hm i)

theorem lp (hm : ∀ i, MeasurableSet (E i)) (N : ℕ) : MemLp (number E N) 2 μ := by
  refine MemLp.of_bound (meas hm N).aestronglyMeasurable (N:ℝ) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (nonneg ..)]
  exact le_count ..

def pairs (E : ℕ → Set Ω) (j : ℕ) := number (fun i => E i ∩ E j) (j+1)

omit [MeasurableSpace Ω] in
theorem triangle (E : ℕ → Set Ω) (N : ℕ) (z : Ω) :
    number E N z ^ 2 ≤ 2 * ∑ j ∈ Finset.range N, pairs E j z := by
  induction N with
  | zero => simp [number]
  | succ j ih =>
    rw [Finset.sum_range_succ,show number E (j+1) z = number E j z +
      (E j).indicator (1 : Ω → ℝ) z from Finset.sum_range_succ ..]
    by_cases hj : z ∈ E j
    · have he : pairs E j z = number E j z + 1 := by
        unfold pairs number
        rw [Finset.sum_range_succ]
        simp [Set.indicator,hj]
      rw [he,Set.indicator_of_mem hj,Pi.one_apply]
      linarith
    rw [Set.indicator_of_notMem hj,add_zero]
    linarith [show 0 ≤ pairs E j z from nonneg ..]

theorem row_mean (hm : ∀ i, MeasurableSet (E i)) (j : ℕ) :
    Integrable (pairs E j) μ ∧
    (∫ z, pairs E j z ∂μ) = ∑ i ∈ Finset.range (j+1), μ.real (E i ∩ E j) := by
  have hi (i : ℕ) (_ : i ∈ Finset.range (j+1)) :
      Integrable ((E i ∩ E j).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator ((hm i).inter (hm j))
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold pairs number
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i _ => integral_indicator_one ((hm i).inter (hm j))

theorem second (hm : ∀ i, MeasurableSet (E i)) {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ i j : ℕ, i ≤ j → j < N → μ.real (E i ∩ E j) ≤ w (j-i)) :
    (∫ z, number E N z ^ 2 ∂μ) ≤ 2*N*∑ d ∈ Finset.range N, w d := by
  have hi (j : ℕ) (_ : j ∈ Finset.range N) := (row_mean (μ := μ) hm j).1
  refine (integral_mono (lp hm N).integrable_sq
    ((integrable_finsetSum _ hi).const_mul 2) (triangle E N)).trans ?_
  rw [integral_const_mul,integral_finsetSum _ hi,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hr (j : ℕ) (hj : j ∈ Finset.range N) :
      (∫ z, pairs E j z ∂μ) ≤ ∑ d ∈ Finset.range N, w d := by
    have hj' := Finset.mem_range.mp hj
    rw [(row_mean hm j).2]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show j+1 ≤ N from hj')) (fun d _ _ => hw d))
    rw [← Finset.sum_range_reflect w (j+1)]
    exact Finset.sum_le_sum fun i hi => hd i j (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hj'
  simpa using Finset.sum_le_card_nsmul _ _ _ hr

end OracleCount.Penalised.Extreme.Fast.SurvivalCount
