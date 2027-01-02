module

public import BrownianC.Cut
public import Penalised.Mean
import Mathlib.Tactic

/-! # The constant C is the Brownian limit

`sharpC` is defined by finite Gaussian chains and is the constant of the sharp oracle risk. Here it
is identified with the limit for Brownian motion, over all finite partitions of [0,T). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianC
open AlmostSure SharpRisk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- **The constant is the Brownian limit**, with all definitions written out. -/
theorem sharpC_brownian (h : IsBrownianReal W P) :
    Tendsto (fun T : ℝ => (∫ ω, ⨅ B : {B : Bins // PartOn 0 T B}, ∑ e ∈ B.1,
      ((e.2 - e.1)^3 / 12 +
        (W e.2.toNNReal ω - W e.1.toNNReal ω)^2 / (e.2 - e.1)) ∂P) / T) atTop (𝓝 sharpC) :=
  pin_tendsto h

/-- The same limit if the first and the last bin do not pay for their increments. -/
theorem sharpC_brownian_open (h : IsBrownianReal W P) :
    Tendsto (fun T : ℝ => (∫ ω, ⨅ B : {B : Bins // PartOn 0 T B}, ∑ e ∈ B.1,
      ((e.2 - e.1)^3 / 12 + if e.1 = 0 ∨ e.2 = T then 0 else
        (W e.2.toNNReal ω - W e.1.toNNReal ω)^2 / (e.2 - e.1)) ∂P) / T) atTop (𝓝 sharpC) :=
  open_tendsto h

/-- **Every finite interval brackets the constant.** -/
theorem sharpC_bracket (h : IsBrownianReal W P) {T : ℝ} (hT : 0 < T) :
    (∫ ω, openOpt T (path W ω) ∂P) / T ≤ sharpC ∧ sharpC ≤ (∫ ω, pinOpt T (path W ω) ∂P) / T :=
  ⟨(div_le_iff₀ hT).2 (open_le_sharpC h hT), (le_div_iff₀ hT).2 (sharpC_le_pin h hT)⟩

/-- The hypothesis holds for the Wiener measure on continuous paths. -/
example : Tendsto (fun T : ℝ => (∫ w, pinOpt T
    (path (fun (t : ℝ≥0) (w : Penalised.Local.Path) => w t) w) ∂Penalised.Local.wiener) / T)
      atTop (𝓝 sharpC) :=
  pin_tendsto Penalised.Local.wiener_brownian

end OracleCount.BrownianC
