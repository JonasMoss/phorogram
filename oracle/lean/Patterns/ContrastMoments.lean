module
public import Patterns.Contrast
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic

/-! # Mean and variance of the contrast

See oracle/notes/split-patterns.md, §4.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Equal
open MeasureTheory ProbabilityTheory Filter Set Real HaarRisk
open scoped NNReal Topology

theorem pdf (x : ℝ) : gaussianPDFReal 0 1 x = (√(2*π))⁻¹ * exp (-(1/2) * x^2) := by
  simp [gaussianPDFReal]
  ring_nf
  simp

theorem square_mean : ∫ x, x^2 ∂N = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa using h

private theorem even_integral (m : ℕ) (hm : Even m) :
    (∫ x, x^m ∂N) = (√(2*π))⁻¹ * (2 * ((1/2:ℝ) ^ (-((m:ℝ)+1)/2) *
      (1/2) * Gamma (((m:ℝ)+1)/2))) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (q := (m:ℝ))
    (by norm_num : (0:ℝ)<2) (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by norm_num : (0:ℝ)<1/2)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,← h]
  simp only [smul_eq_mul,Real.rpow_two,rpow_natCast,pdf]
  rw [← integral_comp_abs (f := fun x => x^m * exp (-(1/2) * x^2)),← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [hm.pow_abs,sq_abs]
  ring

theorem fourth : ∫ x, x^4 ∂N = 3 := by
  have h := even_integral 2 (by decide)
  rw [square_mean] at h
  rw [even_integral 4 (by decide)]
  norm_num only [Nat.cast_ofNat] at h ⊢
  rw [show (5:ℝ)/2 = 3/2 + 1 by norm_num,
    Gamma_add_one (by norm_num : (3:ℝ)/2 ≠ 0),
    show -((3:ℝ)/2 + 1) = -(3/2) - 1 by norm_num,rpow_sub (by norm_num : (0:ℝ)<1/2),rpow_one]
  linarith only [h]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {Z : Ω → ℝ}

theorem transfer {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {m : Measure α} {n : Measure β} {z : α → β} (h : MeasurePreserving z m n)
    {f : β → ℝ} (hf : Measurable f) :
    (∫ w, f (z w) ∂m) = ∫ x, f x ∂n := by
  have he := integral_map h.measurable.aemeasurable
    (show AEStronglyMeasurable f (m.map z) from hf.aestronglyMeasurable)
  rw [h.map_eq] at he
  exact he.symm

theorem sq_int (h : MeasurePreserving Z μ N) : Integrable (fun w => Z w ^ 2) μ :=
  h.integrable_comp_of_integrable (integrable_of_integral_eq_one square_mean)

theorem sq_mean (h : MeasurePreserving Z μ N) : (∫ w, Z w ^ 2 ∂μ) = 1 :=
  (transfer h (f := fun x => x^2) (by fun_prop)).trans square_mean

theorem sq_mem (h : MeasurePreserving Z μ N) : MemLp (fun w => Z w ^ 2) 2 μ := by
  apply (memLp_two_iff_integrable_sq (sq_int h).aestronglyMeasurable).mpr
  have int : Integrable (fun x : ℝ => x^4) N := by
    by_contra h
    have := (integral_undef h).symm.trans fourth
    norm_num at this
  have hi := h.integrable_comp_of_integrable int
  exact hi.congr (ae_of_all _ fun w => by simp [Function.comp_apply,← pow_mul])

theorem sq_var [IsProbabilityMeasure μ] (h : MeasurePreserving Z μ N) : Var[fun w => Z w ^ 2; μ] = 2 := by
  rw [variance_eq_sub (sq_mem h),sq_mean h]
  have hf := (transfer h (f := fun x => x^4) (by fun_prop)).trans fourth
  simp only [Pi.pow_apply,← pow_mul,show 2*2 = 4 from rfl,hf]
  norm_num

theorem contrast_stats (Q : Pattern) :
    MemLp (contrast Q) 2 pathLaw ∧
    (∫ w, contrast Q w ∂pathLaw) = Q.k - (1:ℝ) ∧
    Var[contrast Q; pathLaw] = 2*((Q.k:ℝ)-1) ∧
    ∀ᵐ w ∂pathLaw, 0 ≤ contrast Q w := by
  let i : Fin Q.k := ⟨0,Q.kpos⟩
  obtain ⟨Z,hZ,hi,h⟩ := rotate Q i
  let A := Finset.univ.erase i
  let Y := fun j w => Z j w ^ 2
  have eq : contrast Q =ᵐ[pathLaw] ∑ j ∈ A, Y j := by
    filter_upwards [h] with w hw
    rw [Finset.sum_apply]
    exact hw
  have card : (A.card : ℝ) = Q.k - (1:ℝ) := by
    simp [A,Finset.card_erase_of_mem,Nat.cast_sub Q.kpos]
  refine ⟨(memLp_finsetSum' A fun j _ => sq_mem (hZ j)).ae_eq eq.symm,?_,?_,?_⟩
  · rw [integral_congr_ae h,integral_finsetSum _ fun j _ => sq_int (hZ j)]
    simp only [sq_mean (hZ _),Finset.sum_const,nsmul_eq_mul,mul_one]
    exact card
  · rw [variance_congr eq,IndepFun.variance_sum (X := Y) (fun j _ => sq_mem (hZ j))
      (fun j _ k _ hjk => (hi.indepFun hjk).comp (measurable_id.pow_const 2)
        (measurable_id.pow_const 2))]
    simp only [Y,sq_var (hZ _),Finset.sum_const,nsmul_eq_mul,card,mul_comm]
  · filter_upwards [h] with w hw
    rw [hw]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
#print axioms contrast_stats

end OracleCount.Patterns.Equal
