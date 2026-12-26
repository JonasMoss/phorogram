module
public import Penalised.FastLikelihood
import Mathlib.Tactic

/-! Product likelihoods for disjoint candidate intervals. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {Q : Measure ℝ} [IsProbabilityMeasure Q] {I J : Set ℝ} {n : ℕ} {t u : ℝ}

theorem likelihood_cross (hi : MeasurableSet I) (hj : MeasurableSet J)
    (hd : Disjoint I J) (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (n : ℕ) :
    Integrable (fun X => likelihood Q I t X * likelihood Q J u X) (law Q n) ∧
    (∫ X, likelihood Q I t X * likelihood Q J u X ∂law Q n) ≤ 1 := by
  let a := 1 - t * Q.real I
  let b := 1 - u * Q.real J
  let f := fun x => a*b + I.indicator (fun _ => t*b) x + J.indicator (fun _ => u*a) x
  have he : (fun X : Fin n → ℝ => likelihood Q I t X * likelihood Q J u X) =
      fun X => ∏ i, f (X i) := by
    funext X
    unfold likelihood
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : X i ∈ I
    · have h' : X i ∉ J := fun h' => Set.disjoint_left.mp hd h h'
      simp [f,a,b,h,h']; ring
    by_cases h' : X i ∈ J <;> simp [f,a,b,h,h'] <;> ring
  have h1 : Integrable (I.indicator (fun _ => t*b)) Q := (integrable_const _).indicator hi
  have h2 : Integrable (J.indicator (fun _ => u*a)) Q := (integrable_const _).indicator hj
  have h12 : Integrable (fun x => a*b + I.indicator (fun _ => t*b) x) Q :=
    (integrable_const _).add h1
  have hf : Integrable f Q := h12.add h2
  rw [he]
  refine ⟨Integrable.fintype_prod (μ := fun _ : Fin n => Q)
    (f := fun _ => f) (fun _ => hf), ?_⟩
  rw [law,integral_fintype_prod_eq_pow f]
  have heq : (∫ x, f x ∂Q) = 1 - t*u*Q.real I*Q.real J := by
    unfold f
    rw [integral_add h12 h2,integral_add (integrable_const _) h1,
      integral_indicator_const _ hi,integral_indicator_const _ hj, integral_const,
      probReal_univ,one_smul,smul_eq_mul,smul_eq_mul]
    unfold a b
    ring
  rw [heq]
  have ht' := ht.1
  have hu' := hu.1
  have h : t*u*Q.real I*Q.real J ≤ 1 := by
    calc
      _ ≤ 1*1*(1:ℝ)*1 := by gcongr <;> first | exact ht.2 | exact hu.2 | simp
      _ = 1 := by norm_num
  exact pow_le_one₀ (sub_nonneg.mpr h) (sub_le_self _ (by positivity))

end OracleCount.Penalised.Extreme.Fast
