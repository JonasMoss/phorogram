module

public import RegularSecond.Aggregate.LineGain

/-! # The ten anchored resolutions used in the unbounded experiment -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate
open Anchored LineSpline

variable {Ω : Set ℝ} {f f' : ℝ → ℝ}

/-- Multipliers of the inverse knot spacing in standardized coordinates. -/
def lineMultipliers : Finset ℝ := {1/4, 1/2, 3/4, 1, 3/2, 2, 3, 4, 6, 8}

theorem lineMultipliers_nonempty : lineMultipliers.Nonempty :=
  ⟨1/4, Finset.mem_insert_self _ _⟩

/-- Exact reproducing kernels. Only positive sample sizes and positive
multipliers are needed. -/
def lineKernels (hΩ : Ω ∈ lineDomains) : Kernels ℝ := fun a n =>
  if h : 0 < gap4 a⁻¹ n then Classical.choose ((exact_choice_line Ω hΩ).1 _ h)
  else fun _ _ => 0

theorem lineKernels_spacing (hΩ : Ω ∈ lineDomains) (a : ℝ) (ha : a ∈ lineMultipliers) :
    0 < a⁻¹ ∧ ∀ n, 0 < n → SplineKernel Ω (gap4 a⁻¹ n) (lineKernels hΩ a n) := by
  have hp : 0 < a := by
    simp only [lineMultipliers, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num
  refine ⟨by positivity,fun n hn => ?_⟩
  have h : 0 < gap4 a⁻¹ n := by unfold gap4; positivity
  unfold lineKernels
  rw [dite_eq_left h]
  exact Classical.choose_spec ((exact_choice_line Ω hΩ).1 _ h)

theorem lineKernels_valid (hΩ : Ω ∈ lineDomains) : Valid Ω lineMultipliers (lineKernels hΩ) := by
  intro a ha
  exact ⟨a⁻¹,lineKernels_spacing hΩ a ha⟩

/-- Smallest optimal reciprocal width in the empirical anchored menu. -/
def frozenLinePick (hΩ : Ω ∈ lineDomains) {n : ℕ} (X : Fin n → ℝ) :=
  linePick lineMultipliers (lineKernels hΩ) X

theorem frozen_line_regret (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (hs : HalfSmooth Ω f') :
    Tendsto (fun n => (∫ X, lossAt f (frozenLinePick hΩ X) X - bestLoss integerGrids f X
      ∂sampleLaw f n) / lineScale f f' n) atTop (𝓝 0) :=
  second_order_regret_line hΩ hf hs lineMultipliers_nonempty (lineKernels_valid hΩ)

theorem frozen_line_gain (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (hs : HalfSmooth Ω f') :
    Tendsto (fun n => (bestRisk integerGrids f n -
      ∫ X, lossAt f (frozenLinePick hΩ X) X ∂sampleLaw f n) / lineScale f f' n) atTop (𝓝 1) :=
  gain_empirical_line hΩ hf hs lineMultipliers_nonempty (lineKernels_valid hΩ)

end OracleCount.RegularSecond.Aggregate
