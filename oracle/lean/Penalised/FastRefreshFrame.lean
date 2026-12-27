module
public import Penalised.FastRefreshBatch
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic

/-! Construction of a Gaussian score frame from any orthogonal transform of a chosen subset of coordinates. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RefreshFrame
open Real MeasureTheory Set Filter Topology MarkedBase ProbabilityTheory RefreshNormal RefreshBlind RefreshMask RefreshSwap LongResponse RefreshBound RefreshBatch PressureGaussian
open scoped Classical

abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Rotation (m : ℕ) := Space m ≃ₗᵢ[ℝ] Space m

variable {m : ℕ} {ι : Type} [Fintype ι] (e : Fin m ↪ ι) (R : Rotation m)

def project (x : ι → ℝ) : Vec m := fun i => x (e i)
def rotate (z : Vec m) : Vec m := (R (WithLp.toLp 2 z)).ofLp

theorem project_law : HasLaw (project e) (PressureGaussian.law m) (joint ι) := by
  have h : iIndepFun (fun i (x : ι → ℝ) => x i) (joint ι) :=
    iIndepFun_pi (X := fun _ : ι => id) (μ := fun _ => normal) fun _ => aemeasurable_id
  apply (h.precomp e.injective).hasLaw_pi (μ := fun _ => normal)
  intro i
  refine ⟨(measurable_pi_apply _).aemeasurable,?_⟩
  simpa using Measure.pi_map_eval (fun _ : ι => normal) (e i)

theorem rotate_law :
    HasLaw (rotate R) (PressureGaussian.law m) (PressureGaussian.law m) := by
  have ht : HasLaw (WithLp.toLp 2) (stdGaussian (Space m)) (PressureGaussian.law m) :=
    ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  have hr : HasLaw R (stdGaussian (Space m)) (stdGaussian (Space m)) :=
    ⟨by fun_prop,stdGaussian_map R⟩
  have hs : HasLaw (@WithLp.ofLp 2 (Vec m)) (PressureGaussian.law m) (stdGaussian (Space m)) := by
    refine ⟨by fun_prop,?_⟩
    rw [← ht.map_eq,Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  exact hs.comp (hr.comp ht)

theorem score_eq (z : Vec m) : PressureScore.score (rotate R z) = PressureScore.score z := by
  have h := congrArg (fun r : ℝ => r^2) (R.norm_map (WithLp.toLp 2 z))
  dsimp only at h
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at h
  unfold PressureScore.score rotate
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,h]

def frame : RefreshBatch.Frame ι m where
  live := Finset.univ.map e
  input := rotate R ∘ project e
  meas := by unfold rotate project; fun_prop
  law := (rotate_law R).comp (project_law e)
  score_eq x := by
    rw [Function.comp_apply,score_eq,Finset.sum_map]
    rfl
  source x y h := by
    have he : project e x = project e y := funext fun i => h (e i)
      (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    simp [he]

end OracleCount.Penalised.Extreme.Fast.RefreshFrame
