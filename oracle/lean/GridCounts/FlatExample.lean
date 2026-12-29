module
public import GridCounts.FlatFixed
public import GridCounts.VisitExample
import Mathlib.Tactic

/-! # A density with zero derivative on the whole interval

For oracle/notes/ratio-one-general.md, §3, Lemma 2(ii). The uniform
law satisfies every positive slope cutoff. The maximum includes all
targets under the cutoff and every choice of fitted endpoints.
-/

open MeasureTheory Set Real Filter Asymptotics
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem uniform_flat_count :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ᶠ n in atTop, ∀ a : ℝ,
      (∫ z, visitMax n (cubeTime n) (visitGrid n) a 0 1 (3*δ) 0 z ^ 2 ∂iidLaw uniformTime n) ≤
        (C*δ^((8:ℝ)/15)*(cubeTime n*(visitGrid n/cubeTime n)^((1:ℝ)/5)))^2 := by
  have h1 : densLaw (fun _ => 1) = uniformTime := by simp [densLaw,uniformTime]
  have : IsProbabilityMeasure (densLaw (fun _ => 1)) := by rw [h1]; infer_instance
  obtain ⟨C,hC,h⟩ := sample_flat_fixed zero_lt_one le_rfl
  refine ⟨C,hC,?_⟩
  intro δ hd hd1
  have hs : BoundedSlope 0 1 (3*δ) (fun _ => 1) :=
    ⟨by positivity,continuousOn_const,differentiableOn_const _,by intro t _; simp; positivity⟩
  filter_upwards [h integer_sample_regime integer_sample_small hd hd1
    (le_refl 0) zero_lt_one le_rfl] with n hn
  intro a
  have he := (hn (f := fun _ => 1) continuousOn_const (fun _ _ => le_rfl)
    (fun _ _ => le_rfl) hs a).2
  rw [h1,sub_zero,mul_one] at he
  exact he

end OracleCount.GridCone
