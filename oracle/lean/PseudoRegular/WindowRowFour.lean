module

public import PseudoRegular.WindowCorrection
public import PseudoRegular.WindowEnergy
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

private theorem norm_pow_int (v : ℝ≥0) (n : ℕ) :
    Integrable (fun x => x^n) (gaussianReal 0 v) := by
  by_cases h : n = 0
  · simp [h]
  have hi := (memLp_id_gaussianReal' (μ := 0) (v := v) (n:ℝ≥0∞) (by simp)).integrable_norm_pow h
  exact hi.mono' (by fun_prop) (ae_of_all _ fun x => by simp [norm_pow])

private theorem gauss_step (n : ℕ) :
    (∫ x, x^(n+2) ∂gaussianReal 0 1) = ((n:ℝ)+1)*(∫ x, x^n ∂gaussianReal 0 1) := by
  have hd (x : ℝ) : HasDerivAt (fun y => y^(n+1)) (((n:ℝ)+1)*x^n) x := by
    simpa using (hasDerivAt_id' x).fun_pow (n+1)
  have h := menu_stein (f' := fun x => ((n:ℝ)+1)*x^n) hd (norm_pow_int _ _)
    (by simpa [pow_succ' _ (n+1)] using norm_pow_int 1 (n+2))
    ((norm_pow_int _ _).const_mul _)
  rw [integral_const_mul] at h
  simpa only [pow_succ' _ (n+1)] using h

private theorem gauss_eight (v : ℝ≥0) :
    (∫ x, x^8 ∂gaussianReal 0 v) = 105*(v:ℝ)^4 := by
  have h8 : (∫ x, x^8 ∂gaussianReal 0 1) = 105 := by
    have h := gauss_step 6
    have h6 := gauss_step 4
    have h4 := gauss_step 2
    have h2 := gauss_step 0
    norm_num at h h6 h4 h2
    linarith
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (√v)
  have e : gaussianReal (√v * 0) (.mk (√(v:ℝ) ^ 2) (sq_nonneg _) * 1) = gaussianReal 0 v := by
    congr 1
    · simp
    · ext; simp
  rw [e] at h
  rw [← h, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_pow, integral_const_mul, h8, show √(v:ℝ)^8 = (√(v:ℝ)^2)^4 by ring,
    Real.sq_sqrt v.coe_nonneg,mul_comm _ (105:ℝ)]

private def lagLin (s : Finset ℕ) (x : ℕ → ℝ) (g : ℕ → ℝ) : ℝ := ∑ l ∈ s, x l * g l

private theorem lagLin_measurable (s : Finset ℕ) (x : ℕ → ℝ) : Measurable (lagLin s x) :=
  Finset.measurable_sum _ fun l _ => measurable_const.mul (measurable_pi_apply l)

private theorem lagLin_law (s : Finset ℕ) (x : ℕ → ℝ) :
    HasLaw (lagLin s x) (gaussianReal 0 (∑ l ∈ s, (x l)^2).toNNReal) gaussLaw := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨(lagLin_measurable _ x).aemeasurable, ?_⟩
    have : lagLin ∅ x = fun _ => 0 := by ext; simp [lagLin]
    rw [this]; simp [Measure.map_const]
  | insert i s hi ih =>
    refine ⟨(lagLin_measurable _ x).aemeasurable, ?_⟩
    have hI : iIndepFun (fun (l : ℕ) (g : ℕ → ℝ) => x l * g l) gaussLaw :=
      (iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ x => x)
        fun _ => measurable_id).comp (fun l y => x l * y) fun l => by fun_prop
    have h := hI.indepFun_finsetSum_of_notMem (fun l => by fun_prop) hi
    have h0 : HasLaw (fun g : ℕ → ℝ => g i) (gaussianReal 0 1) gaussLaw :=
      ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
    have h1 := gaussianReal_const_mul h0 (x i)
    have h2 : (∑ l ∈ s, fun g : ℕ → ℝ => x l * g l) = lagLin s x := by ext; simp [lagLin]
    rw [h2] at h
    have h3 := gaussianReal_add_gaussianReal_of_indepFun h ih h1
    convert h3 using 2
    · ext g; simp [lagLin, Finset.sum_insert hi, add_comm]
    · simp
    · rw [Finset.sum_insert hi, add_comm, Real.toNNReal_add (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (sq_nonneg _)]
      congr 1
      ext; simp [Real.coe_toNNReal _ (sq_nonneg (x i))]


private theorem law_eight {Y : (ℕ → ℝ) → ℝ} {v : ℝ≥0}
    (h : HasLaw Y (gaussianReal 0 v) gaussLaw) :
    Integrable (fun g => Y g ^ 8) gaussLaw ∧ (∫ g, Y g^8 ∂gaussLaw) = 105*(v:ℝ)^4 := by
  have hi := norm_pow_int v 8
  refine ⟨?_,(h.integral_comp hi.aestronglyMeasurable).trans (gauss_eight v)⟩
  rw [← h.map_eq] at hi
  exact hi.comp_aemeasurable h.aemeasurable

private theorem fourth_add (a b : ℝ) :
    (a+b)^4 ≤ 8*(a^4+b^4) := by
  have h : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  nlinarith [pow_le_pow_left₀ (sq_nonneg _) h 2, sq_nonneg (a^2-b^2)]

private theorem row_bound {x : ℝ} (hx : 0 < x) (hu : x ≤ 2) (a b : ℝ) :
    (x*(a^2-1)+2*a*b)^4 ≤ x^2*(96*a^8 + 32) + 64*b^8/x^2 := by
  have ha : (a^2-1)^4 ≤ a^8 + 1 := by
    by_cases h : a^2 ≤ 1
    · have he := pow_le_one₀ (sub_nonneg.mpr h) (show 1-a^2 ≤ 1 by nlinarith) (n := 4)
      nlinarith [show (a^2-1)^4 = (1-a^2)^4 by ring,show 0 ≤ a^8 by positivity]
    · have he := pow_le_pow_left₀ (sub_nonneg.mpr (le_of_not_ge h)) (show a^2-1 ≤ a^2 by linarith) 4
      nlinarith
  have hb : (2*a*b)^4 ≤ 8*(x^2*a^8 + b^8/x^2) := by
    field_simp
    nlinarith [sq_nonneg (x^2*a^4-b^4)]
  have hc : (x*(a^2-1))^4 ≤ 4*x^2*(a^8+1) := by
    rw [mul_pow]
    apply mul_le_mul _ ha (by positivity) (by positivity)
    nlinarith [mul_nonneg (show 0 ≤ 4-x^2 by nlinarith) (sq_nonneg x)]
  rw [mul_div_assoc]
  linarith [fourth_add (x*(a^2-1)) (2*a*b)]


private theorem lagLin_decomp (x : ℝ) (k : ℕ) (g : ℕ → ℝ) :
    lagForm k (tent x) g =
      x*((g k)^2-1) + 2*g k*lagLin (range k) (fun j => tent x (k-j)) g := by
  unfold lagForm lagLin
  rw [sum_range_succ',add_comm]
  have he : tent x 0 = x := by simp [tent]
  rw [he]
  congr 1
  rw [← sum_range_reflect (fun j => tent x (k-j)*g j) k,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  simp only [lagNoise,Nat.succ_ne_zero, ite_false, show k-(k-1-i) = i+1 by omega,
    show k-(i+1) = k-1-i by omega]
  ring

private theorem lagVar {x : ℝ} (hx : 0 < x) (hu : x ≤ 2) (k : ℕ) :
    (∑ j ∈ range k, (tent x (k-j))^2) ≤ 3/2*x := by
  rw [← sum_range_reflect (fun j => (tent x (k-j))^2) k]
  have he : ∑ j ∈ range k, (tent x (k-(k-1-j)))^2 =
      ∑ j ∈ range k, (tent x (j+1))^2 := by
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [show k-(k-1-j) = j+1 by omega]
  rw [he]
  nlinarith [tent_sq_row hx hu k,mul_le_mul_of_nonneg_right (show x^2 ≤ 4 by nlinarith) hx.le]


/-- Fourth moment of a single row of the additive triangular correction. -/
theorem lagForm_four {x : ℝ} (hx : 0 < x) (hu : x ≤ 2) (k : ℕ) :
    Integrable (fun g => (lagForm k (tent x) g)^4) gaussLaw ∧
    (∫ g, (lagForm k (tent x) g)^4 ∂gaussLaw) ≤ 100000*x^2 := by
  let f := fun j => tent x (k-j)
  let Y := lagLin (range k) f
  let v := (∑ j ∈ range k, (f j)^2).toNNReal
  have hv : (v:ℝ) ≤ 3/2*x := by
    unfold v
    rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact lagVar hx hu k
  have h0 : HasLaw (fun g : ℕ → ℝ => g k) (gaussianReal 0 1) gaussLaw :=
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  obtain ⟨hi,he⟩ := law_eight h0
  obtain ⟨hj,hh⟩ := law_eight (lagLin_law (range k) f)
  let U := fun g : ℕ → ℝ => x^2*(96*g k^8 + 32) + 64*Y g^8/x^2
  have hm (g) : lagForm k (tent x) g ^ 4 ≤ U g := by
    rw [lagLin_decomp]
    exact row_bound hx hu _ _
  have h1 : Integrable (fun g : ℕ → ℝ => 96*g k^8 + 32) gaussLaw :=
    (hi.const_mul _).add (integrable_const _)
  have h2 : Integrable (fun g => 64*Y g^8/x^2) gaussLaw := (hj.const_mul _).div_const _
  have hU : Integrable U gaussLaw := (h1.const_mul _).add h2
  have hi' : Integrable (fun g => lagForm k (tent x) g ^ 4) gaussLaw := by
    refine hU.mono' ?_ (ae_of_all _ fun g => ?_)
    · simp_rw [lagLin_decomp]
      unfold lagLin
      fun_prop
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hm g
  refine ⟨hi',(integral_mono hi' hU hm).trans ?_⟩
  unfold U
  rw [integral_add (h1.const_mul _) h2, integral_const_mul,
    integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,he,integral_const,
    probReal_univ, one_smul,integral_div,integral_const_mul]
  change (∫ g, Y g^8 ∂gaussLaw) = 105*(v:ℝ)^4 at hh
  rw [hh,NNReal.coe_one]
  field_simp
  nlinarith [pow_le_pow_left₀ v.coe_nonneg hv 4,show 0 ≤ x^4 by positivity]

end OracleCount.PseudoRegular
