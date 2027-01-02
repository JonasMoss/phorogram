module
public import Penalised.FastCombGaussian
import Mathlib.Tactic

/-! Redrawing the orthogonal projection onto the local fine bridges preserves the product law. The original and replacement bridges are then interchangeable. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CombRedraw
open Real Set MeasureTheory ProbabilityTheory RefreshFrame RefreshNormal PressureGaussian CombSpace CombGaussian
open scoped Classical

variable {m : ℕ}

theorem perpendicular (K : Submodule ℝ (Space m)) (x y : Space m) :
    inner ℝ (K.starProjection x) (y - K.starProjection y) = 0 := by
  apply (K.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal y)
  rw [Submodule.starProjection_apply]
  exact (K.orthogonalProjectionOnto x).property

theorem self_adjoint (K : Submodule ℝ (Space m)) (x y : Space m) :
    inner ℝ (K.starProjection x) y = inner ℝ x (K.starProjection y) := by
  have h₁ := perpendicular K x y
  have h₂ := perpendicular K y x
  rw [inner_sub_right] at h₁
  rw [real_inner_comm,inner_sub_left] at h₂
  linarith

theorem split (K : Submodule ℝ (Space m)) (x : Space m) :
    ‖x - K.starProjection x‖ ^ 2 + ‖K.starProjection x‖ ^ 2 = ‖x‖^2 := by
  have h := perpendicular K x x
  rw [real_inner_comm,inner_sub_left,real_inner_self_eq_norm_sq] at h
  rw [norm_sub_sq_real]
  linarith

variable (m q : ℕ) (d l r : ℝ)
def replace (p : Vec m × Vec m) := p.1 - proj m q d l r p.1 + proj m q d l r p.2

variable {m}

theorem along (u : Vec m) (p : Vec m × Vec m) :
    dot (replace m q d l r p) u =
      dot p.1 (u - proj m q d l r u) + dot p.2 (proj m q d l r u) := by
  simp only [replace,dot,WithLp.toLp_add,WithLp.toLp_sub,inner_add_left,inner_sub_left,
    inner_sub_right,formula,WithLp.toLp_ofLp,self_adjoint]

theorem pythagoras (u : Vec m) :
    PressureGaussian.energy (u - proj m q d l r u) + PressureGaussian.energy (proj m q d l r u) =
      PressureGaussian.energy u := by
  have he := split (fine m q d l r) (WithLp.toLp 2 u)
  simp only [EuclideanSpace.real_norm_sq_eq] at he
  exact he

theorem law :
    MeasurePreserving (replace m q d l r) ((joint (Fin m)).prod (joint (Fin m))) (joint (Fin m)) := by
  apply CombGaussian.test
  · have hp := (proj m q d l r).continuous_of_finiteDimensional.measurable
    exact (measurable_fst.sub (hp.comp measurable_fst)).add (hp.comp measurable_snd)
  intro u
  simp_rw [along,Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [integral_prod_mul (fun x => Complex.exp ((dot x (u-proj m q d l r u):ℂ)*Complex.I))
    (fun s => Complex.exp ((dot s (proj m q d l r u):ℂ)*Complex.I)),
    CombGaussian.char,CombGaussian.char,← Complex.exp_add,← pythagoras q d l r u,Complex.ofReal_add]
  congr 1
  ring

end OracleCount.Penalised.Extreme.Fast.CombRedraw
