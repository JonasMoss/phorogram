module
public import Penalised.FastRefreshBlind
import Mathlib.Tactic

/-! Orthogonality of masked Gaussian scores. For each pair it suffices for one decision to ignore the other coordinate. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RefreshMask
open Real MeasureTheory Set Filter Topology MarkedBase ProbabilityTheory RefreshNormal RefreshBlind
open scoped Classical

structure Mask (ι : Type) where
  keep : ι → Set (ι → ℝ)
  meas : ∀ i, MeasurableSet (keep i)
  own : ∀ i, Ignores i (keep i)
  pair : ∀ i j, i ≠ j → Ignores i (keep j) ∨ Ignores j (keep i)

variable {ι : Type} [Fintype ι] (M : Mask ι) {i j : ι}

def part (i : ι) := (M.keep i).indicator (term i)
def total (x : ι → ℝ) := ∑ i, part M i x
def budget := ∑ i, (joint ι).real (M.keep i)

omit [Fintype ι] in
theorem measurable_part (i : ι) : Measurable (part M i) :=
  (term_meas i).indicator (M.meas i)

theorem lp_part (i : ι) : MemLp (part M i) 2 (joint ι) :=
  (lp i).indicator (M.meas i).nullMeasurableSet

theorem lp_total : MemLp (total M) 2 (joint ι) :=
  memLp_finsetSum _ fun i _ => lp_part M i

theorem cancel {R : (ι → ℝ) → ℝ} (hR : Measurable R)
    (hi : Blind i ((M.keep i).indicator R)) :
    (∫ x, R x * part M i x ∂joint ι) = 0 := by
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
    (hi.cancel (hR.indicator (M.meas i)))
  exact (indicator_mul_right _ R (term i)).symm.trans (indicator_mul_left _ R (term i))

theorem cancel_total {R : (ι → ℝ) → ℝ} (hR : Measurable R) (hr : MemLp R 2 (joint ι))
    (hi : ∀ i, Blind i ((M.keep i).indicator R)) :
    (∫ x, R x * total M x ∂joint ι) = 0 := by
  simp only [total,Finset.mul_sum]
  have h (i : ι) : Integrable (fun x => R x * part M i x) (joint ι) :=
    hr.integrable_mul (lp_part M i)
  rw [integral_finsetSum _ (fun i _ => h i)]
  exact Finset.sum_eq_zero fun i _ => cancel M hR (hi i)

theorem diag (i : ι) :
    (∫ x, part M i x * part M i x ∂joint ι) = 2 * (joint ι).real (M.keep i) := by
  let f := (M.keep i).indicator (1 : (ι → ℝ) → ℝ)
  have hf : Measurable f := measurable_one.indicator (M.meas i)
  have hm : Measurable (fun x : ℝ => unitScore x ^ 2) := by unfold unitScore; fun_prop
  have hd : IndepFun f (fun x => term i x ^ 2) (joint ι) :=
    ((M.own i).one.indep hf).comp measurable_id hm
  have he := hd.integral_fun_mul_eq_mul_integral hf.aestronglyMeasurable
    ((term_meas i).pow_const 2).aestronglyMeasurable
  dsimp only [f] at he
  rw [RefreshNormal.second,integral_indicator_one (M.meas i),mul_comm] at he
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) he
  by_cases h : x ∈ M.keep i <;> simp [part,h,sq]

theorem orthogonal (hne : i ≠ j) :
    (∫ x, part M i x * part M j x ∂joint ι) = 0 := by
  rcases M.pair i j hne with h|h
  · simp_rw [mul_comm (part M i _)]
    exact cancel M (measurable_part M j) ((M.own i).indicator (h.indicator (other hne.symm)))
  exact cancel M (measurable_part M i) ((M.own j).indicator (h.indicator (other hne)))

theorem variance :
    (∫ x, total M x ^ 2 ∂joint ι) = 2 * budget M := by
  have h₁ (i : ι) : Integrable (fun x => part M i x * total M x) (joint ι) :=
    (lp_part M i).integrable_mul (lp_total M)
  simp_rw [sq,show ∀ x, total M x * total M x = ∑ i, part M i x * total M x from
    fun x => Finset.sum_mul ..]
  rw [integral_finsetSum _ (fun i _ => h₁ i),budget,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [total,Finset.mul_sum]
  have h₂ (j : ι) : Integrable (fun x => part M i x * part M j x) (joint ι) :=
    (lp_part M i).integrable_mul (lp_part M j)
  rw [integral_finsetSum _ (fun j _ => h₂ j),Finset.sum_eq_single i]
  · exact diag M i
  · exact fun j _ hne => orthogonal M hne.symm
  simp

end OracleCount.Penalised.Extreme.Fast.RefreshMask
