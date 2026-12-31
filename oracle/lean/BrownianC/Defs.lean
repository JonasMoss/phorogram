module

public import PseudoRegular.PathBestLimit
import Budget.PriceConst
import Mathlib.Tactic

/-! # The constant C as a Brownian limit: definitions and the pinned form

On [0,T] a finite partition pays h³/12 for each bin of length h, and (ΔW)²/h for the increment ΔW
of a path W over the bin. `pinOpt T w` is the least cost for the path w. In `openOpt T w` the first
and the last bin do not pay for their increments. The mean of `pinOpt` per unit length tends to
`sharpC` from above. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianC
open AlmostSure SharpRisk PseudoRegular

/-- Cost of the bin [e.1,e.2) for the path w. -/
def pinCost (w : ℝ → ℝ) (e : ℝ × ℝ) : ℝ :=
  (e.2 - e.1)^3 / 12 + (w e.2 - w e.1)^2 / (e.2 - e.1)

/-- The same on [0,T], but the first and the last bin pay only the cube. -/
def openCost (T : ℝ) (w : ℝ → ℝ) (e : ℝ × ℝ) : ℝ :=
  (e.2 - e.1)^3 / 12 + if e.1 = 0 ∨ e.2 = T then 0 else (w e.2 - w e.1)^2 / (e.2 - e.1)

/-- Least cost over all finite partitions of [0,T). -/
def pinOpt (T : ℝ) (w : ℝ → ℝ) : ℝ := ⨅ B : {B : Bins // PartOn 0 T B}, ∑ e ∈ B.1, pinCost w e

/-- Least cost over all finite partitions of [0,T), with free ends. -/
def openOpt (T : ℝ) (w : ℝ → ℝ) : ℝ :=
  ⨅ B : {B : Bins // PartOn 0 T B}, ∑ e ∈ B.1, openCost T w e

/-- One path of a process indexed by t ≥ 0, extended by its value at 0. -/
def path {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ) : ℝ := W t.toNNReal ω

theorem pinCost_eq (w : ℝ → ℝ) (e : ℝ × ℝ) : pinCost w e = pathCost 1 1 1 w e := by
  simp [pinCost, pathCost]

theorem pinOpt_eq (T : ℝ) (w : ℝ → ℝ) : pinOpt T w = pathBest false 0 w T := by
  simp only [pinOpt, pathBest, pathPay, pinCost_eq, zero_mul, add_zero]

theorem price_eq : (if false then priceU 0 else Budget.priceP 0) = sharpC := by
  simp [Budget.priceP_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {T : ℝ}

theorem pinOpt_integrable (h : IsBrownianReal W P) (T : ℝ) :
    Integrable (fun ω => pinOpt T (path W ω)) P := by
  simp only [pinOpt_eq]
  exact pathBest_integrable h false le_rfl T

/-- Every finite interval gives an upper bound for the constant. -/
theorem sharpC_le_pin (h : IsBrownianReal W P) (hT : 0 < T) :
    sharpC * T ≤ ∫ ω, pinOpt T (path W ω) ∂P := by
  have := pathBest_integral_ge h false le_rfl hT
  rw [price_eq] at this
  simp only [pinOpt_eq]
  exact this

/-- **The constant is the Brownian limit.** -/
theorem pin_tendsto (h : IsBrownianReal W P) :
    Tendsto (fun T : ℝ => (∫ ω, pinOpt T (path W ω) ∂P) / T) atTop (𝓝 sharpC) := by
  have := pathBest_tendsto h false le_rfl
  rw [price_eq] at this
  simp only [pinOpt_eq]
  exact this

/-! ### Elementary facts -/

theorem len_pos {B : Bins} {a b : ℝ} (hB : PartOn a b B) {e : ℝ × ℝ} (he : e ∈ B) :
    0 < e.2 - e.1 := sub_pos.2 (hB.proper e he).2.1

theorem pinCost_nonneg (w : ℝ → ℝ) {e : ℝ × ℝ} (h : 0 < e.2 - e.1) : 0 ≤ pinCost w e := by
  unfold pinCost; positivity

theorem openCost_nonneg (T : ℝ) (w : ℝ → ℝ) {e : ℝ × ℝ} (h : 0 < e.2 - e.1) :
    0 ≤ openCost T w e := by
  unfold openCost; split_ifs <;> positivity

theorem openCost_le (T : ℝ) (w : ℝ → ℝ) {e : ℝ × ℝ} (h : 0 < e.2 - e.1) :
    openCost T w e ≤ pinCost w e := by
  unfold openCost pinCost
  split_ifs
  · have : 0 ≤ (w e.2 - w e.1)^2 / (e.2 - e.1) := by positivity
    linarith
  · exact le_rfl

theorem pinOpt_le (w : ℝ → ℝ) {B : Bins} (hB : PartOn 0 T B) :
    pinOpt T w ≤ ∑ e ∈ B, pinCost w e :=
  ciInf_le (f := fun B : {B : Bins // PartOn 0 T B} => ∑ e ∈ B.1, pinCost w e)
    ⟨0, forall_mem_range.2 fun B => Finset.sum_nonneg fun _ he =>
      pinCost_nonneg w (len_pos B.2 he)⟩ ⟨B, hB⟩

theorem openOpt_le (w : ℝ → ℝ) {B : Bins} (hB : PartOn 0 T B) :
    openOpt T w ≤ ∑ e ∈ B, openCost T w e :=
  ciInf_le (f := fun B : {B : Bins // PartOn 0 T B} => ∑ e ∈ B.1, openCost T w e)
    ⟨0, forall_mem_range.2 fun B => Finset.sum_nonneg fun _ he =>
      openCost_nonneg T w (len_pos B.2 he)⟩ ⟨B, hB⟩

theorem openOpt_nonneg (T : ℝ) (w : ℝ → ℝ) : 0 ≤ openOpt T w :=
  Real.iInf_nonneg fun B => Finset.sum_nonneg fun _ he => openCost_nonneg T w (len_pos B.2 he)

theorem openOpt_le_pinOpt (hT : 0 ≤ T) (w : ℝ → ℝ) : openOpt T w ≤ pinOpt T w := by
  have := pathPart_nonempty hT
  exact le_ciInf fun B => (openOpt_le w B.2).trans
    (Finset.sum_le_sum fun _ he => openCost_le T w (len_pos B.2 he))

/-- Only increments matter. -/
theorem openOpt_sub (T : ℝ) (w : ℝ → ℝ) (c : ℝ) : openOpt T (fun t => w t - c) = openOpt T w := by
  simp only [openOpt, openCost, sub_sub_sub_cancel_right]

end OracleCount.BrownianC
