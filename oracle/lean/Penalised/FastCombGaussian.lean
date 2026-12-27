module
public import Penalised.FastCombSpace
import Mathlib.Tactic

/-! Distribution of a standard Gaussian vector after replacing an orthogonal projection or a single unit coordinate by independent noise. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CombGaussian
open Real Set MeasureTheory ProbabilityTheory RefreshFrame RefreshNormal PressureGaussian
open scoped Classical

variable {m : ℕ}

def dot (x y : Vec m) := inner ℝ (WithLp.toLp 2 x : Space m) (WithLp.toLp 2 y : Space m)

theorem lift_law : MeasurePreserving (WithLp.toLp 2) (joint (Fin m)) (stdGaussian (Space m)) :=
  ⟨by fun_prop,map_pi_eq_stdGaussian⟩

theorem char (u : Vec m) :
    (∫ x, Complex.exp ((dot x u:ℂ) * Complex.I) ∂joint (Fin m)) =
    Complex.exp (-(PressureGaussian.energy u:ℂ)/2) := by
  have hv := charFun_stdGaussian (WithLp.toLp 2 u : Space m)
  rw [charFun_apply,← lift_law.map_eq,integral_map lift_law.measurable.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop)),← Complex.ofReal_pow,
    EuclideanSpace.real_norm_sq_eq] at hv
  exact hv

theorem test {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → Vec m} (hf : Measurable F)
    (h : ∀ u, (∫ x, Complex.exp ((dot (F x) u:ℂ) * Complex.I) ∂μ) =
      Complex.exp (-(PressureGaussian.energy u:ℂ)/2)) :
    MeasurePreserving F μ (joint (Fin m)) := by
  have he : MeasurePreserving (WithLp.toLp 2 ∘ F) μ (stdGaussian (Space m)) := by
    refine ⟨lift_law.measurable.comp hf,Measure.ext_of_charFun ?_⟩
    funext u
    rw [charFun_stdGaussian,charFun_apply,integral_map (lift_law.measurable.comp hf).aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop)),← Complex.ofReal_pow,
      EuclideanSpace.real_norm_sq_eq]
    exact h u.ofLp
  have hinv : MeasurePreserving WithLp.ofLp (stdGaussian (Space m)) (joint (Fin m)) := by
    refine ⟨by fun_prop,?_⟩
    rw [← lift_law.map_eq,Measure.map_map (by fun_prop) lift_law.measurable]
    exact Measure.map_id
  exact hinv.comp he

def replace (v : Vec m) (p : Vec m × ℝ) := p.1 - dot p.1 v • v + p.2 • v

theorem along (v u : Vec m) (p : Vec m × ℝ) :
    dot (replace v p) u = dot p.1 (u - dot v u • v) + dot v u * p.2 := by
  simp only [dot,replace,WithLp.toLp_add,WithLp.toLp_sub,WithLp.toLp_smul,
    inner_add_left,inner_sub_left,real_inner_smul_left,inner_sub_right,real_inner_smul_right]
  ring

theorem split (v u : Vec m) (hv : PressureGaussian.energy v = 1) :
    PressureGaussian.energy (u - dot v u • v) + dot v u ^ 2 = PressureGaussian.energy u := by
  let U : Space m := WithLp.toLp 2 u
  let V : Space m := WithLp.toLp 2 v
  have h₁ : ‖V‖ ^ 2 = 1 := (EuclideanSpace.real_norm_sq_eq V).trans hv
  have h₂ : ‖U - dot v u • V‖^2 + dot v u ^ 2 = ‖U‖^2 := by
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,
      sq_abs,h₁,real_inner_comm V U]
    change ‖U‖^2 - 2*(dot v u * dot v u) + _ + _ = _
    ring
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at h₂
  exact h₂

theorem redraw (v : Vec m) (hv : PressureGaussian.energy v = 1) :
    MeasurePreserving (replace v) ((joint (Fin m)).prod normal) (joint (Fin m)) := by
  apply test
  · unfold replace dot
    fun_prop
  intro u
  simp_rw [along,Complex.ofReal_add,Complex.ofReal_mul,add_mul,Complex.exp_add]
  rw [integral_prod_mul (fun x => Complex.exp ((dot x (u-dot v u • v):ℂ)*Complex.I))
    (fun s : ℝ => Complex.exp ((dot v u:ℂ)*(s:ℂ)*Complex.I)),char,← charFun_apply_real,
    normal,charFun_gaussianReal,← Complex.exp_add,← split v u hv,Complex.ofReal_add,
    Complex.ofReal_pow]
  simp only [Complex.ofReal_zero,NNReal.coe_one,Complex.ofReal_one]
  congr 1
  ring

end OracleCount.Penalised.Extreme.Fast.CombGaussian
