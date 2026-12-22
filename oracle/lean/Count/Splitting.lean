module

public import Count.Mixture
public import Mathlib.MeasureTheory.Function.Floor

/-! Characteristic functional and splitting for Poisson samples. -/

open MeasureTheory ProbabilityTheory Set Complex
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount

open scoped Classical

def countIn (S : Set ℝ) (w : Batch) : ℕ :=
  ∑ i, if w.2 i ∈ S then 1 else 0

theorem measurable_countIn {S : Set ℝ} (hs : MeasurableSet S) : Measurable (countIn S) := by
  refine measurable_batch fun n => ?_
  change Measurable (fun x : Fin n → ℝ => ∑ i, if x i ∈ S then (1:ℕ) else 0)
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite ((measurable_pi_apply i) hs) measurable_const measurable_const

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {r : ℝ≥0}

def phase (f : ℝ → ℝ) (x : ℝ) := cexp (↑(f x) * I) - 1

theorem phase_integrable {f : ℝ → ℝ} (hf : Measurable f) : Integrable (phase f) μ := by
  unfold phase
  refine Integrable.sub (Integrable.of_bound (by fun_prop) 1 ?_) (integrable_const _)
  exact Filter.Eventually.of_forall fun _ => (norm_exp_ofReal_mul_I _).le

/-- Exponential formula for any real measurable test on the locations. -/
theorem poissonSample_char (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ w : Batch, cexp (↑(∑ i, f (w.2 i)) * I) ∂poissonSample μ r) =
      cexp (r * ∫ x, phase f x ∂μ) := by
  let g := fun x => cexp (↑(f x) * I)
  let F := fun w : Batch => cexp (↑(∑ i, f (w.2 i)) * I)
  have hg : Measurable g := by unfold g; fun_prop
  have hgi : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun _ => (norm_exp_ofReal_mul_I _).le)
  have hF : Measurable F := by
    apply measurable_batch
    intro n
    change Measurable (fun x : Fin n → ℝ => cexp (↑(∑ i, f (x i)) * I))
    fun_prop
  have hFi : Integrable F (poissonSample μ r) :=
    Integrable.of_bound hF.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ => (norm_exp_ofReal_mul_I _).le)
  have hprod (n : ℕ) : (∫ w, F w ∂(iidLaw μ n).map (draw n)) = (∫ x, g x ∂μ)^n := by
    rw [integral_map (measurable_draw n).aemeasurable hF.aestronglyMeasurable]
    change (∫ x : Fin n → ℝ, cexp (↑(∑ i, f (x i)) * I) ∂Measure.pi fun _ => μ) = _
    simp_rw [ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    simpa using integral_fintype_prod_eq_pow (ι := Fin n) (μ := μ) g
  have hp : (∫ x, phase f x ∂μ) = (∫ x, g x ∂μ) - 1 := by
    simpa [phase,g] using integral_sub hgi (integrable_const (1:ℂ))
  rw [hp]
  refine (integral_sum_measure hFi).trans ?_
  simp_rw [integral_smul_measure,hprod,← measureReal_def,poissonMeasure_real_singleton,
    Complex.real_smul]
  let z := ∫ x, g x ∂μ
  calc
    _ = ∑' n : ℕ, (Real.exp (-r):ℂ) * ((r * z)^n / n.factorial) := by
      apply tsum_congr
      intro n
      dsimp [z]
      push_cast
      rw [mul_pow]
      ring
    _ = _ := by
      rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq, ← exp_eq_exp_ℂ,
        ofReal_exp, ← Complex.exp_add, ofReal_neg]
      congr 1
      dsimp [z]
      ring

theorem sum_countIn (S : Set ℝ) (w : Batch) (t : ℝ) :
    (countIn S w:ℝ) * t = ∑ i, S.indicator (fun _ => t) (w.2 i) := by
  rw [countIn, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : w.2 i ∈ S <;> simp [h]

theorem countIn_char (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0)
    {S : Set ℝ} (hs : MeasurableSet S) (t : ℝ) :
    charFun ((poissonSample μ r).map (fun w => (countIn S w : ℝ))) t =
    cexp (r * ∫ x, phase (S.indicator fun _ => t) x ∂μ) := by
  have hm : Measurable (fun w => (countIn S w : ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_countIn hs)
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [Real.inner_apply, sum_countIn]
  exact poissonSample_char μ r (measurable_const.indicator hs)

theorem countIn_law (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0) {S : Set ℝ}
    (hs : MeasurableSet S) :
    (poissonSample μ r).map (countIn S) = poissonMeasure (r * (μ S).toNNReal) := by
  apply (MeasurableEmbedding.natCast (α := ℝ)).map_injective
  rw [Measure.map_map (by fun_prop) (measurable_countIn hs), Function.comp_def]
  apply Measure.ext_of_charFun
  funext t
  rw [countIn_char μ r hs, charFun_map_cast_poissonMeasure]
  have ht : phase (S.indicator (fun _ => t)) =
      S.indicator (fun _ => cexp (↑t * I) - 1) := by
    funext x
    by_cases h : x ∈ S <;> simp [phase,h]
  rw [ht,integral_indicator_const _ hs, Complex.real_smul, NNReal.coe_mul,
    ENNReal.coe_toNNReal_eq_toReal, ofReal_mul, mul_assoc]
  rfl

variable {ι : Type*} [Fintype ι] {S : ι → Set ℝ}

def countTest (S : ι → Set ℝ) (t : ι → ℝ) (x : ℝ) := ∑ i, (S i).indicator (fun _ => t i) x

theorem measurable_countTest (hs : ∀ i, MeasurableSet (S i)) (t : ι → ℝ) :
    Measurable (countTest S t) :=
  Finset.measurable_sum _ (fun i _ => measurable_const.indicator (hs i))

theorem countTest_sum (S : ι → Set ℝ) (t : ι → ℝ) (w : Batch) :
    (∑ i, (countIn (S i) w:ℝ) * t i) = ∑ k, countTest S t (w.2 k) := by
  simp_rw [sum_countIn]
  exact Finset.sum_comm

private theorem phase_countTest (hd : Pairwise (fun i j => Disjoint (S i) (S j)))
    (t : ι → ℝ) (x : ℝ) :
    phase (countTest S t) x = ∑ i, phase ((S i).indicator fun _ => t i) x := by
  by_cases hx : ∃ i, x ∈ S i
  · obtain ⟨i,hi⟩ := hx
    have hn (j : ι) (h : j ≠ i) : x ∉ S j := fun h' => Set.disjoint_left.mp (hd h) h' hi
    have he : countTest S t x = (S i).indicator (fun _ => t i) x := by
      exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
        (fun j _ hj => indicator_of_notMem (hn j hj) _)
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => by simp [phase,hn j hj])]
    simp only [phase,he]
  · push Not at hx
    simp [phase,countTest,hx]

/-- Arbitrary finite families of disjoint measurable cells split independently. -/
theorem countIn_independent (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0)
    {ι : Type*} [Fintype ι] {S : ι → Set ℝ}
    (hs : ∀ i, MeasurableSet (S i)) (hd : Pairwise (fun i j => Disjoint (S i) (S j))) :
    iIndepFun (fun i => countIn (S i)) (poissonSample μ r) := by
  let X := fun i w => (countIn (S i) w : ℝ)
  have hm (i : ι) : Measurable (X i) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_countIn (hs i))
  have hi : iIndepFun X (poissonSample μ r) := by
    apply (iIndepFun_iff_charFun_pi (E := fun _ => ℝ) (fun i => (hm i).aemeasurable)).mpr
    intro t
    have hv : Measurable (fun w => WithLp.toLp 2 (fun i => X i w)) := by fun_prop
    rw [charFun_apply, integral_map hv.aemeasurable (by fun_prop)]
    simp only [PiLp.inner_apply, Real.inner_apply, X, countTest_sum]
    rw [poissonSample_char μ r (measurable_countTest hs _)]
    simp_rw [fun i => countIn_char μ r (hs i), phase_countTest hd]
    rw [integral_finsetSum _ (fun i _ => phase_integrable (measurable_const.indicator (hs i))),
      Finset.mul_sum, Complex.exp_sum]
  simpa [Function.comp_def,X] using hi.comp (fun _ x => ⌊x⌋₊)
    (fun _ => Nat.measurable_floor (R := ℝ))

end OracleCount
