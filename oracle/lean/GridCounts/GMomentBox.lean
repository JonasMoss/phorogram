module
public import GridCounts.GaussProduct
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # A box for the centered increments

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3). On the box we
can compare densities. Outside it the union bound suffices even for
a quadratic loss in the number of cells.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k n : ℕ}

def normalBox (w : Fin k → ℝ≥0) (n : ℕ) : Set (Fin k → ℝ) :=
  {z | ∀ i, |z i| ≤ (4 * log (n:ℝ)) * √(w i : ℝ)}

theorem measurableSet_normalBox (w : Fin k → ℝ≥0) (n : ℕ) :
    MeasurableSet (normalBox w n) := by
  simp only [normalBox,ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const

theorem normal_abs_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) μ)
    (hv : 0 < v) (x : ℝ) :
    μ.real {ω | x * √(v:ℝ) < |X ω|} ≤ 4 * exp (-x) := by
  have hv' : 0 < (v:ℝ) := hv
  let t := (√(v:ℝ))⁻¹
  let u := x * √(v:ℝ)
  have ht : 0 ≤ t := by unfold t; positivity
  have hi (r : ℝ) : 0 < mgf X μ r := by rw [mgf_gaussianReal hX]; positivity
  have hu := measure_ge_le_exp_mul_mgf u ht (mgf_pos_iff.mp (hi t))
  have hd := measure_le_le_exp_mul_mgf (-u) (neg_nonpos.mpr ht) (mgf_pos_iff.mp (hi (-t)))
  have hs : {ω | u < |X ω|} ⊆ {ω | u ≤ X ω} ∪ {ω | X ω ≤ -u} := by
    intro ω h
    exact (le_abs.mp (le_of_lt (show u < |X ω| from h))).imp id
      (fun h' => show X ω ≤ -u by linarith)
  refine ((measureReal_mono hs).trans (measureReal_union_le _ _)).trans
    ((add_le_add hu hd).trans ?_)
  have he : exp (1/2) ≤ 2 := by
    have h : exp (1/2) ^ 2 < 4 := by
      rw [sq,← exp_add,show (1:ℝ)/2+1/2=1 by norm_num]
      exact Real.exp_one_lt_d9.trans (by norm_num)
    nlinarith
  have htu : t*u = x := by unfold t u; field_simp
  have hvv : (v:ℝ) * t^2 = 1 := by
    unfold t
    rw [inv_pow,sq_sqrt hv'.le,mul_inv_cancel₀ hv'.ne']
  simp only [mgf_gaussianReal hX,neg_neg,neg_sq,zero_mul,zero_add,hvv,mul_neg,neg_mul,htu]
  linarith only [mul_le_mul_of_nonneg_left he (exp_pos (-x)).le]

theorem normalBox_tail {w : Fin k → ℝ≥0} (hw : ∀ i, 0 < w i) (hn : 0 < n) :
    (normalProduct 0 w).real (normalBox w n)ᶜ ≤ (k:ℝ) * (4 / (n:ℝ)^4) := by
  let E := fun i => {z : Fin k → ℝ | 4 * log (n:ℝ) * √(w i : ℝ) < |z i|}
  have he : (normalBox w n)ᶜ = ⋃ i, E i := by ext; simp [normalBox,E]
  rw [he]
  refine (measureReal_iUnion_fintype_le E).trans ?_
  have hp : exp (-(4 * log (n:ℝ))) = ((n:ℝ)^4)⁻¹ := by
    rw [exp_neg,show 4 * log (n:ℝ) = ((4:ℕ):ℝ) * log (n:ℝ) by norm_num,
      exp_natCast_mul,exp_log (by positivity)]
  calc
    _ ≤ ∑ _i : Fin k, 4 / (n:ℝ)^4 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hl : HasLaw (fun z => z i) (gaussianReal 0 (w i)) (normalProduct 0 w) :=
        (measurePreserving_eval (fun j => gaussianReal 0 (w j)) i).hasLaw
      simpa only [hp,div_eq_mul_inv] using normal_abs_tail hl (hw i) (4 * log (n:ℝ))
    _ = _ := by simp

end OracleCount.GridCone
