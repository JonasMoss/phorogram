module
public import Penalised.FastBridgeScore
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! Phase prediction for two constrained classes in one segment.
After fixing the orthogonal coordinates, shift the Gaussian comb
coordinate. A uniform score gain for each candidate passes through
the optimisation and bridge average. No independence of winners
given the revealed data is required. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LongResponse.Phase
open Real MeasureTheory ProbabilityTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- An attained maximum of scores, with any index type for candidates. -/
def Best {ι : Type*} (score : ι → ℝ) (value : ℝ) :=
  (∀ i, score i ≤ value) ∧ ∃ i, score i = value

/-- Uniform lower directional growth of every candidate passes to
the constrained maximum and then to its conditional mean. -/
theorem mean_gain {ι : Type*} {score : ℝ → Ω → ι → ℝ} {value : ℝ → Ω → ℝ} {g : ℝ}
    (best : ∀ t ω, Best (score t ω) (value t ω))
    (integ : ∀ t, Integrable (value t) μ)
    (gain : ∀ x y : ℝ, x ≤ y → ∀ ω i, score x ω i + g*(y-x) ≤ score y ω i)
    {x y : ℝ} (hxy : x ≤ y) :
    (∫ ω, value x ω ∂μ) + g*(y-x) ≤ ∫ ω, value y ω ∂μ := by
  have hi := integral_mono ((integ x).add (integrable_const (g*(y-x)))) (integ y) (by
    intro ω
    obtain ⟨i, hi⟩ := (best x ω).2
    change value x ω + _ ≤ _
    rw [← hi]
    exact (gain x y hxy ω i).trans ((best y ω).1 i))
  simp only [Pi.add_apply] at hi
  rw [integral_add (integ x) (integrable_const _)] at hi
  simpa using hi

/-- A standard Gaussian coordinate gives at most length times peak density. -/
theorem normal_interval {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 1).real (Icc a b) ≤ (b-a) * (√(2*π))⁻¹ := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  have hi : Integrable (fun _ : ℝ => (√(2*π))⁻¹) (volume.restrict (Icc a b)) :=
    integrableOn_const (by finiteness)
  refine (integral_mono (integrable_gaussianPDFReal 0 1).restrict hi ?_).trans_eq ?_
  · intro x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
  · rw [setIntegral_const, volume_real_Icc_of_le hab, smul_eq_mul]

/-- A near-tie lies in an interval of length at most 4D/g, even when
the difference of the conditional means has jumps. -/
theorem normal_tie {f : ℝ → ℝ} {g D : ℝ} (hg : 0 < g) (hd : 0 ≤ D)
    (gain : ∀ x y : ℝ, x ≤ y → f x + g*(y-x) ≤ f y) :
    (gaussianReal 0 1).real {x | |f x| ≤ 2*D} ≤ 4*D/g * (√(2*π))⁻¹ := by
  let S := {x | |f x| ≤ 2*D}
  have narrow (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S) : y-x ≤ 4*D/g := by
    rcases le_total x y with h|h
    · rw [le_div_iff₀ hg]
      change |f x| ≤ 2*D at hx
      change |f y| ≤ 2*D at hy
      linarith [gain x y h, (abs_le.mp hx).1, (abs_le.mp hy).2]
    · exact (sub_nonpos.mpr h).trans (by positivity)
  by_cases hn : S.Nonempty
  · obtain ⟨z,hz⟩ := hn
    have hb : BddBelow S := ⟨z-4*D/g, fun x hx => by linarith [narrow x z hx hz]⟩
    have hsub : S ⊆ Icc (sInf S) (sInf S + 4*D/g) := by
      intro y hy
      refine ⟨csInf_le hb hy, ?_⟩
      rw [← sub_le_iff_le_add]
      exact le_csInf ⟨z,hz⟩ (fun x hx => by linarith [narrow x y hx hy])
    refine (measureReal_mono hsub).trans ?_
    simpa only [add_sub_cancel_left] using normal_interval
      (show sInf S ≤ sInf S + 4*D/g from le_add_of_nonneg_right (by positivity))
  · change (gaussianReal 0 1).real S ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn, measureReal_empty]
    positivity

/-- On E outside the exceptional set F the first label wins on path one
and the other label wins on path two. A₁, B₁, A₂, B₂ are the competing
scores. Z is the revealed comb coordinate under the conditional law. -/
theorem two_winners {Z : Ω → ℝ} (hn : MeasurePreserving Z μ (gaussianReal 0 1))
    {E F : Set Ω} {g D : ℝ} (hg : 0 < g) (hd : 0 ≤ D)
    {A B : ℝ → ℝ} (gain : ∀ x y : ℝ, x ≤ y → A x + g*(y-x) ≤ A y)
    (flat : ∀ x y, B x = B y)
    {A₁ B₁ A₂ B₂ : Ω → ℝ}
    (win : ∀ ω ∈ E, ω ∉ F → B₁ ω ≤ A₁ ω ∧ A₂ ω ≤ B₂ ω)
    (concentration : ∀ ω ∉ F,
      |A₁ ω - A (Z ω)| ≤ D ∧ |B₁ ω - B (Z ω)| ≤ D ∧
      |A₂ ω - A (Z ω)| ≤ D ∧ |B₂ ω - B (Z ω)| ≤ D) :
    μ.real E ≤ μ.real F + 4*D/g * (√(2*π))⁻¹ := by
  let f := fun t => A t - B t
  have hf (x y : ℝ) (h : x ≤ y) : f x + g*(y-x) ≤ f y := by
    dsimp [f]
    linarith [gain x y h,flat x y]
  have hm : Monotone f := fun x y h =>
    (le_add_of_nonneg_right (mul_nonneg hg.le (sub_nonneg.mpr h))).trans (hf x y h)
  let T := {x | |f x| ≤ 2*D}
  have ht : MeasurableSet T := by
    simpa only [T, Real.norm_eq_abs] using
      (measurableSet_le hm.measurable.norm (measurable_const (a := 2*D)))
  have sub : E ⊆ F ∪ (Z ⁻¹' T) := by
    intro ω he
    by_cases h : ω ∈ F
    · exact Or.inl h
    right
    obtain ⟨h₁,h₂⟩ := win ω he h
    obtain ⟨ha,hb,hc,hd'⟩ := concentration ω h
    change |A (Z ω) - B (Z ω)| ≤ 2 * D
    rw [abs_le] at ha hb hc hd' ⊢
    constructor <;> linarith
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
  rw [hn.measureReal_preimage ht.nullMeasurableSet]
  exact add_le_add le_rfl (normal_tie hg hd hf)

end OracleCount.Penalised.Extreme.Fast.LongResponse.Phase
