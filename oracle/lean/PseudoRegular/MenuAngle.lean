module

public import PseudoRegular.MenuSoft
public import PseudoRegular.MenuError
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open Finset
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {n : ℕ} {β : ℝ}

/-- Log-sum-exp preserves integrability on a finite measure space. -/
theorem menuSoft_integrable (hn : 0 < n) (hb : 0 < β) {X : Ω → Fin n → ℝ}
    (hx : ∀ i, Measurable fun ω => X ω i)
    (hi : ∀ i, Integrable (fun ω => X ω i) μ) :
    Integrable (fun ω => menuSoft β (X ω)) μ := by
  have he : Integrable (fun ω => ∑ i, |X ω i|) μ :=
    integrable_finsetSum _ fun i _ => (hi i).abs
  refine (he.add (integrable_const |log n / β|)).mono' ?_ (ae_of_all _ fun ω => ?_)
  · unfold menuSoft
    exact Measurable.aestronglyMeasurable (by fun_prop)
  have hu (i : Fin n) : |X ω i| ≤ ∑ j, |X ω j| :=
    single_le_sum (f := fun j => |X ω j|) (fun _ _ => abs_nonneg _) (mem_univ i)
  rw [Real.norm_eq_abs, Pi.add_apply,abs_le]
  constructor
  · let i : Fin n := ⟨0,hn⟩
    linarith [le_menuSoft hb (X ω) i, hu i, neg_le_abs (X ω i), abs_nonneg (log n / β)]
  · exact (menuSoft_le hn hb (fun i => (le_abs_self _).trans (hu i))).trans
      (add_le_add le_rfl (le_abs_self _))

/-- Rotate the two input vectors without singular endpoint derivatives. -/
def menuAngle (X Y : Ω → Fin n → ℝ) (θ : ℝ) (ω : Ω) (i : Fin n) :=
  cos θ * X ω i + sin θ * Y ω i

def menuMean (μ : Measure Ω) (β : ℝ) (X Y : Ω → Fin n → ℝ) (θ : ℝ) :=
  ∫ ω, menuSoft β (menuAngle X Y θ ω) ∂μ

def menuAverage (μ : Measure Ω) (p X : Ω → Fin n → ℝ) :=
  ∫ ω, ∑ i, p ω i * X ω i ∂μ


theorem menuMean_deriv (hn : 0 < n) (hb : 0 < β) {X Y : Ω → Fin n → ℝ}
    (hx : ∀ i, Measurable fun ω => X ω i) (hy : ∀ i, Measurable fun ω => Y ω i)
    (ix : ∀ i, Integrable (fun ω => X ω i) μ) (iy : ∀ i, Integrable (fun ω => Y ω i) μ)
    (θ : ℝ) :
    let p := fun ω => menuWeight β (menuAngle X Y θ ω)
    HasDerivAt (menuMean μ β X Y)
      (-sin θ * menuAverage μ p X + cos θ * menuAverage μ p Y) θ := by
  let p := fun t ω => menuWeight β (menuAngle X Y t ω)
  let F := fun t ω => menuSoft β (menuAngle X Y t ω)
  let v := fun t ω i => -sin t * X ω i + cos t * Y ω i
  let d := fun t ω => ∑ i, p t ω i * v t ω i
  have hm (t : ℝ) (i : Fin n) : Measurable fun ω => p t ω i := by
    unfold p menuWeight menuAngle
    fun_prop
  have hp (t : ℝ) (ω : Ω) (i : Fin n) : ‖p t ω i‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (menuWeight_pos _ _ _)]
    exact menuWeight_le_one _ _ _
  have hF (t : ℝ) : Integrable (F t) μ :=
    menuSoft_integrable hn hb (fun i => by unfold menuAngle; fun_prop)
      (fun i => ((ix i).const_mul _).add ((iy i).const_mul _))
  have hd (t : ℝ) (ω : Ω) : HasDerivAt (fun s => F s ω) (d t ω) t := by
    apply hasDerivAt_menuSoft (x := fun s => menuAngle X Y s ω) (v := v t ω) hn hb
    intro i
    exact ((hasDerivAt_cos t).mul_const _).add ((hasDerivAt_sin t).mul_const _)
  have he : Integrable (fun ω => ∑ i, (|X ω i| + |Y ω i|)) μ :=
    integrable_finsetSum _ fun i _ => (ix i).abs.add (iy i).abs
  have hu (ω : Ω) (t : ℝ) : ‖d t ω‖ ≤ ∑ i, (|X ω i| + |Y ω i|) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hp t ω i)).trans ?_
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_neg,Real.norm_eq_abs]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))
      (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := d)
    (x₀ := θ) (s := univ) univ_mem (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    (hF θ) (Measurable.aestronglyMeasurable (by unfold d v; fun_prop))
    (ae_of_all _ fun ω t _ => hu ω t) he (ae_of_all _ fun ω t _ => hd t ω)).2
  have hI {Z : Ω → Fin n → ℝ} (iz : ∀ i, Integrable (fun ω => Z ω i) μ) :
      Integrable (fun ω => ∑ i, p θ ω i * Z ω i) μ :=
    integrable_finsetSum _ fun i _ => (iz i).bdd_mul (hm θ i).aestronglyMeasurable
      (ae_of_all _ fun ω => hp θ ω i)
  have heq (ω : Ω) : d θ ω = -sin θ * (∑ i, p θ ω i * X ω i) +
      cos θ * (∑ i, p θ ω i * Y ω i) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold v; ring
  simp_rw [heq] at h
  rw [integral_add ((hI ix).const_mul _) ((hI iy).const_mul _),
    integral_const_mul,integral_const_mul] at h
  exact h

end OracleCount.PseudoRegular
