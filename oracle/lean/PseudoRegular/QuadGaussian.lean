module

public import PseudoRegular.QuadTail
public import PseudoRegular.QuadRotation
public import PseudoRegular.QuadSpectrum
public import PseudoRegular.QuadDiagonal
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk

open ProbabilityTheory
variable {n : ℕ}

/-- Sharp upper tail of a centered quadratic form, with a row sum
bound on the spectral radius. -/
theorem quad_gaussian_min (A : Matrix (Fin n) (Fin n) ℝ) (h : A.IsHermitian)
    {b V u : ℝ} (hb : 0 ≤ b) (hr : ∀ i, ∑ j, |A i j| ≤ b)
    (hv : 0 < V) (he : (∑ i, ∑ j, (A i j)^2) ≤ V) (hu : 0 < u) :
    gaussLaw.real {g | 2*√(V*u)+2*min b (√V)*u ≤ quadValue A g} ≤ exp (-u) := by
  obtain ⟨a,U,hU,ha,ha',hg⟩ := quad_spectrum A h hr
  have ha0 (i) : |a i| ≤ min b (√V) := by
    refine le_min (ha i) (le_sqrt_of_sq_le ?_)
    rw [sq_abs]
    exact (Finset.single_le_sum (f := fun j => a j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (ha'.le.trans he)
  have hb0 := le_min hb (sqrt_nonneg V)
  let μ := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  let f := fun g : ℕ → ℝ => fun i : Fin n => g i
  have hm : Measurable U.mulVec := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  have hl : HasLaw (U.mulVec ∘ f) μ gaussLaw := by
    have hf : Measurable f := by unfold f; fun_prop
    refine ⟨(hm.comp hf).aemeasurable,?_⟩
    rw [← Measure.map_map hm hf,show gaussLaw.map f = μ from gaussLaw_fin n]
    exact quad_rotation U hU
  refine quad_chernoff hv hb0 hu ?_
  intro s hs hst
  let F := fun g : Fin n → ℝ => exp (s * ∑ i, a i * (g i ^ 2 - 1))
  have hF : Integrable F μ ∧ (∫ g, F g ∂μ) ≤ exp (s^2*(∑ i, a i ^ 2)/(1-2*min b (√V)*s)) :=
    quad_diag_mgf a hb0 ha0 hs hst
  have hh : (fun g => exp (s*quadValue A g)) = F ∘ (U.mulVec ∘ f) := by
    ext g
    exact congrArg (fun y => exp (s*y)) (hg (f g))
  rw [hh]
  refine ⟨hl.integrable_comp hF.1,?_⟩
  rw [hl.integral_comp hF.1.aestronglyMeasurable]
  refine hF.2.trans ?_
  rw [ha']
  have := sub_pos.mpr hst
  gcongr

theorem quad_gaussian (A : Matrix (Fin n) (Fin n) ℝ) (h : A.IsHermitian)
    {b V u : ℝ} (hb : 0 ≤ b) (hr : ∀ i, ∑ j, |A i j| ≤ b)
    (hv : 0 < V) (he : (∑ i, ∑ j, (A i j)^2) ≤ V) (hu : 0 < u) :
    gaussLaw.real {g | 2*√(V*u)+2*b*u ≤ quadValue A g} ≤ exp (-u) := by
  refine (measureReal_mono ?_).trans (quad_gaussian_min A h hb hr hv he hu)
  intro g hg
  exact le_trans (by gcongr; exact min_le_left _ _) (show 2*√(V*u)+2*b*u ≤ quadValue A g from hg)

end OracleCount.PseudoRegular
