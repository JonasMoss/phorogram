module
public import Patterns.Single
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic

/-! # The contrast of one split

See oracle/notes/split-patterns.md, §4. Rotate the vector of standardized
increments so that its first coordinate is the standardized total.
The other coordinates give the increase in noise at a split.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Equal
open MeasureTheory ProbabilityTheory Filter Set Real HaarRisk WithLp
open scoped NNReal Topology RealInnerProductSpace

abbrev W := ℝ → ℝ
abbrev N := gaussianReal 0 1
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem unit_end : MeasurePreserving (fun w : W => w 1) pathLaw N := by
  have h := path_clock.gaussian.hasGaussianLaw_eval 1
  refine ⟨measurable_pi_apply _,?_⟩
  rw [h.map_eq_gaussianReal,path_clock.centered,← covariance_self h.aemeasurable,path_clock.cov]
  simp [N,whiteEnd]

theorem at_zero : ∀ᵐ w ∂pathLaw, w 0 = 0 := by
  have h := path_clock.gaussian.hasGaussianLaw_eval 0
  have he : pathLaw.map (fun w : W => w 0) = Measure.dirac 0 := by
    rw [h.map_eq_gaussianReal,path_clock.centered,← covariance_self h.aemeasurable,path_clock.cov]
    simp [whiteEnd]
  apply ae_of_ae_map (μ := pathLaw) (f := fun w : W => w 0) (p := fun z : ℝ => z = 0)
    (measurable_pi_apply _).aemeasurable
  rw [he]
  simp

def coord (Q : Pattern) (j : Fin Q.k) (w : W) := child Q j w 1

theorem coord_law (Q : Pattern) (j : Fin Q.k) :
    MeasurePreserving (coord Q j) pathLaw N := unit_end.comp (child_law Q j)

theorem coord_formula (Q : Pattern) (j : Fin Q.k) (w : W) :
    coord Q j w = (√(Q.p j))⁻¹ * (w (Q.cut (j+1)) - w (Q.cut j)) := by
  unfold coord child zoom
  rw [atTime_eq (right_mem_Icc.mpr zero_le_one),mul_one,add_sub_cancel,one_mul,
    show Q.cut (j+1) - Q.cut j = Q.p j by rw [Q.cut_succ,add_sub_cancel_left]]

theorem coord_indep (Q : Pattern) : iIndepFun (coord Q) pathLaw := by
  let Z := fun j : Fin Q.k => (fun w : W => w (Q.cut (j+1))) - (fun w : W => w (Q.cut j))
  have gauss : HasGaussianLaw (fun w i => Z i w) pathLaw :=
    path_clock.gaussian.hasGaussianLaw_increments (t := fun i : Fin (Q.k+1) => Q.cut i)
  have aux {i j : Fin Q.k} (h : i < j) : cov[Z i,Z j; pathLaw] = 0 := by
    have h₁ := Q.cut_mono (show i.val+1 ≤ j.val from h)
    have h₂ := (Q.cut_lt i).le.trans h₁
    unfold Z
    rw [path_clock.increment_cov,min_eq_left (h₁.trans (Q.cut_lt j).le),min_eq_left h₁,
        min_eq_left (h₂.trans (Q.cut_lt j).le),min_eq_left h₂]
    ring
  have hi : iIndepFun Z pathLaw := by
    apply gauss.iIndepFun_of_covariance_eq_zero
    intro i j h
    rcases lt_or_gt_of_ne h with e|e
    · exact aux e
    · rw [covariance_comm]; exact aux e
  have eq : coord Q = fun j => (fun z : ℝ => (√(Q.p j))⁻¹ * z) ∘ Z j :=
    funext fun j => funext (coord_formula Q j)
  rw [eq]
  exact hi.comp _ fun j => measurable_const.mul measurable_id

def total (Q : Pattern) (w : W) := ∑ j, coord Q j w ^ 2
def contrast (Q : Pattern) (w : W) := total Q w - w 1 ^ 2

theorem coord_sum (Q : Pattern) (w : W) :
    ∑ j, √(Q.p j) * coord Q j w = w 1 - w 0 := by
  calc
    _ = ∑ j : Fin Q.k, (w (Q.cut (j+1)) - w (Q.cut j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [coord_formula,← mul_assoc,mul_inv_cancel₀ (sqrt_pos.mpr (Q.pos j)).ne',one_mul]
    _ = _ := by
      simpa only [← Fin.sum_univ_eq_sum_range,Q.cut_top,Q.cut_zero] using
        Finset.sum_range_sub (fun j => w (Q.cut j)) Q.k

theorem vector_law (Q : Pattern) :
    MeasurePreserving (fun w => toLp 2 fun j => coord Q j w) pathLaw (stdGaussian (Vec Q.k)) := by
  let v := fun w j => coord Q j w
  have mv : Measurable v := Measurable.of_eval fun j => (coord_law Q j).measurable
  have map : pathLaw.map v = Measure.pi (fun _ : Fin Q.k => N) := by
    rw [show pathLaw.map v = _ from (coord_indep Q).map_fun_eq_pi_map
      (fun j => (coord_law Q j).measurable.aemeasurable)]
    simp_rw [(coord_law Q _).map_eq]
  have hl := (PiLp.continuous_toLp 2 (fun _ : Fin Q.k => ℝ)).measurable
  refine ⟨hl.comp mv,?_⟩
  rw [← Function.comp_def (toLp 2) v,← Measure.map_map hl mv,map]
  exact map_pi_eq_stdGaussian

/-- Under an orthogonal change of coordinates the first coordinate
becomes the total, leaving one fewer independent square. -/
theorem rotate (Q : Pattern) (i : Fin Q.k) :
    ∃ Z : Fin Q.k → W → ℝ, (∀ j, MeasurePreserving (Z j) pathLaw N) ∧
      iIndepFun Z pathLaw ∧ ∀ᵐ w ∂pathLaw,
        contrast Q w = ∑ j ∈ Finset.univ.erase i, Z j w ^ 2 := by
  let a : Vec Q.k := toLp 2 (fun j => √(Q.p j))
  let b : Vec Q.k := EuclideanSpace.single i 1
  have hnorm : ‖a‖ = ‖b‖ := by
    have ha : ‖a‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq,← Q.sum]
      exact Finset.sum_congr rfl fun j _ => sq_sqrt (Q.pos j).le
    have hb : ‖b‖ = 1 := by simp [b]
    nlinarith [norm_nonneg a]
  let U := (ℝ ∙ (a-b))ᗮ.reflection
  have swap : U a = b := Submodule.reflection_sub hnorm
  let v : W → Vec Q.k := fun w => toLp 2 fun j => coord Q j w
  let Z := fun j w => (U (v w)) j
  have hu : MeasurePreserving U (stdGaussian (Vec Q.k)) (stdGaussian (Vec Q.k)) :=
    ⟨U.continuous.measurable,stdGaussian_map U⟩
  have mv := hu.comp (vector_law Q)
  have erase : MeasurePreserving (fun x : Vec Q.k => x.ofLp) (stdGaussian (Vec Q.k))
      (Measure.pi (fun _ : Fin Q.k => N)) := by
    have hm := (PiLp.continuous_ofLp 2 (fun _ : Fin Q.k => ℝ)).measurable
    refine ⟨hm,?_⟩
    rw [← map_pi_eq_stdGaussian,Measure.map_map hm (PiLp.continuous_toLp 2 _).measurable]
    exact Measure.map_id
  have law : MeasurePreserving (fun w i => Z i w) pathLaw
      (Measure.pi (fun _ : Fin Q.k => N)) := erase.comp mv
  have each (j) : MeasurePreserving (Z j) pathLaw N :=
    (measurePreserving_eval (fun _ : Fin Q.k => N) j).comp law
  refine ⟨Z,each,?_,?_⟩
  · rw [iIndepFun_iff_map_fun_eq_pi_map (fun j => (each j).measurable.aemeasurable),law.map_eq]
    simp_rw [(each _).map_eq]
  filter_upwards [at_zero] with w hw
  have proj : Z i w = w 1 := by
    have e := U.inner_map_map (v w) a
    rw [swap,show b = EuclideanSpace.single i (1:ℝ) from rfl,
      EuclideanSpace.inner_single_right,PiLp.inner_apply] at e
    simpa [Z,v,a,Real.inner_apply,coord_sum,hw] using e
  have sum : total Q w = ∑ j, Z j w ^ 2 := by
    have e := congrArg (fun z : ℝ => z^2) (U.norm_map (v w))
    simp only [EuclideanSpace.real_norm_sq_eq] at e
    exact e.symm
  rw [contrast,sum,← Finset.add_sum_erase _ _ (Finset.mem_univ i),proj,add_sub_cancel_left]

#print axioms rotate

end OracleCount.Patterns.Equal
