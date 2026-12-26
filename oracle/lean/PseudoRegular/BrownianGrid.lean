module

public import PseudoRegular.QuarterLaw
public import PseudoRegular.WindowCorners
public import PseudoRegular.WindowStarts
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

namespace TimeGrid
variable {K J : Type} [TopologicalSpace K] [CompactSpace K] [Fintype J] {n : ℕ}
    (g : TimeGrid K J n)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

theorem brownian_mass (h : IsBrownianReal W P) {a d : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < d i) (hs : ∀ i j, i < j → a i + d i < a j) :
    ∀ᵐ ω ∂P, g.mass (windowVec h a d ω) = 0 := by
  have := h.isGaussianProcess.isProbabilityMeasure
  let b := fun j i => a i + d i * g.offset j i
  let D := fun i => d i / 4
  let U := fun j => windowVec h (b j) D
  let T := fun j ω i => W (b j i).toNNReal ω - W (a i).toNNReal ω
  have hl : b g.lo = a := by funext i; simp [b,g.left]
  have hr : b g.hi = (fun i => a i + 3*d i/4) := by
    funext i; simp only [b,g.right]; ring
  have hv (i : Fin n) : (d i / 2).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (half_pos (hd i))).ne'
  refine g.null_mass (U := U) (T := T) (windowVec_meas h a d)
    (fun j => windowVec_meas h (b j) D) (middleGap_meas h a d) (windowVec_moment h a d ha hd)
    ?_ ?_ ?_ (gap_equivalent 0 hv).1 ?_
  · intro j
    apply window_quarter_law h ha hd hs
    intro i
    obtain ⟨h1,h2⟩ := g.bounds j i
    dsimp [b]
    constructor <;> nlinarith [hd i]
  · filter_upwards [windowVec_ae h a d, ae_all_iff.mpr (fun j => windowVec_ae h (b j) D)]
      with ω hx hu j k
    funext i
    simp only [field,U,T,Pi.add_apply,hx,hu,g.proj]
    rw [show a i + d i * (g.offset j i + (g.q i k).val / 4) =
        b j i + D i * (g.q i k).val by unfold b D; ring]
    ring
  · filter_upwards [middleGap_ae h a d, windowVec_ae h a D] with ω hg hu
    funext i
    simp only [T, U,hl,hr,Pi.add_apply,hu,hg,show (1:unitInterval).val = 1 from rfl,
      mul_one,D]
    ring
  · simp only [U,hr,hl]
    exact window_corners h ha hd hs


/-- A simultaneous zero in a separated critical time grid is polar.
The starting height may be any fixed real number. -/
theorem brownian_avoids (h : IsBrownianReal W P) (z : ℝ) {a d : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < d i) (hs : ∀ i j, i < j → a i + d i < a j) :
    ∀ᵐ ω ∂P, ∀ k, (fun i => z + W (a i + d i * (g.q i k).val).toNNReal ω) ≠ 0 := by
  have hx := windowVec_meas h a d
  have hn : ∀ᵐ x ∂P.map (windowVec h a d), g.mass x = 0 := by
    rw [ae_map_iff hx.aemeasurable (measurableSet_eq_fun g.mass_meas measurable_const)]
    exact g.brownian_mass h ha hd hs
  have hy : AEMeasurable (fun ω => (windowVec h a d ω, -(fun i => z + W (a i).toNNReal ω))) P :=
    hx.aemeasurable.prodMk (AEMeasurable.of_eval fun i =>
      (aemeasurable_const.add (h.aemeasurable _)).neg)
  have hm := miss_image g.continuous_field hy (window_start_ac h z ha hd hs) hn
  filter_upwards [hm,windowVec_ae h a d] with ω hw he k hk
  apply hw k
  funext i
  have hi := congrFun hk i
  simp only [field,he,Pi.neg_apply]
  simp only [Pi.zero_apply] at hi
  linarith
end TimeGrid
end OracleCount.PseudoRegular
