module
public import Penalised.SumIndep
public import Penalised.SumVariance
import Mathlib.Tactic

/-! Mean and variance of weighted independent block optima. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def sumCost {Ω : Type*} {k : ℕ} (F θ : Fin k → ℝ) (w p q : ℝ) (J : ℕ)
    (P : Fin k → Ω → Path) (ω : Ω) :=
  w * ∑ i, F i * value (θ i) p q J (P i ω)

def sumMean {k : ℕ} (F θ : Fin k → ℝ) (w p q : ℝ) (J : ℕ) :=
  w * ∑ i, F i * mean (θ i) p q J

theorem sum_moments {p q : ℝ} (hp : 0 ≤ p) (hq : |q| ≤ 1/2) (J : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {k : ℕ} {P : Fin k → Ω → Path},
      (∀ i, HasLaw (P i) wiener μ) →
      iIndepFun (fun i ω (t : Icc (0:ℝ) J) => P i ω t.val) μ →
      ∀ (F θ : Fin k → ℝ) (w : ℝ),
      MemLp (sumCost F θ w p q J P) 2 μ ∧
      (∫ ω, sumCost F θ w p q J P ω ∂μ) = sumMean F θ w p q J ∧
      Var[sumCost F θ w p q J P; μ] ≤ w^2*K*(∑ i, F i ^2 * (1+θ i ^2)) := by
  obtain ⟨K,hK,hv⟩ := value_variance hp hq J
  refine ⟨K,hK,?_⟩
  intro Ω m μ _ k P hl hi F θ w
  let X := fun i ω => value (θ i) p q J (P i ω)
  let Y := fun i ω => F i * X i ω
  have hid : HasLaw id wiener wiener := ⟨aemeasurable_id,Measure.map_id⟩
  have he (i) : IdentDistrib (X i) (value (θ i) p q J) μ wiener :=
    ((hl i).identDistrib hid).comp (value_measurable _ _ _ _)
  have hx (i) : MemLp (X i) 2 μ := (he i).memLp_iff.mpr (hv (θ i)).1
  have hy (i) : MemLp (Y i) 2 μ := (hx i).const_mul (F i)
  have hind : iIndepFun Y μ :=
    (value_independent hi θ p q).comp (fun i x => F i * x) (by intro i; fun_prop)
  refine ⟨(memLp_finsetSum Finset.univ (fun i _ => hy i)).const_mul w,?_,?_⟩
  · change (∫ ω, w * ∑ i, Y i ω ∂μ) = w * ∑ i, F i * mean (θ i) p q J
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hy i).integrable (by norm_num))]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change (∫ ω, F i * X i ω ∂μ) = _
    rw [integral_const_mul,(he i).integral_eq]
    rfl
  · have e : sumCost F θ w p q J P = fun ω => w * (∑ i, Y i) ω := by
      ext ω
      rw [Finset.sum_apply]
      rfl
    rw [e, variance_const_mul, IndepFun.variance_sum (fun i _ => hy i)
      (fun _ _ _ _ h => hind.indepFun h), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg w)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change Var[fun ω => F i * X i ω; μ] ≤ _
    rw [variance_const_mul, (he i).variance_eq, mul_left_comm K]
    exact mul_le_mul_of_nonneg_left (hv (θ i)).2 (sq_nonneg _)

end OracleCount.Penalised.Local
