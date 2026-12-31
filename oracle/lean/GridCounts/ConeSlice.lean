module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Independent increments around two competing minima (ratio-one-general, §3).
The separating increment is reserved for anti-concentration. Each exterior walk
must stay above its own block minimum minus h, independently of that increment. -/
open MeasureTheory ProbabilityTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Integrate a bound on each independent slice. -/
theorem slice_bound {E : Type*} [MeasurableSpace E] {U : Ω → E} {Z : Ω → ℝ}
    (hu : Measurable U) (hz : Measurable Z) (hi : IndepFun U Z μ)
    {s : Set (E × ℝ)} (hs : MeasurableSet s) {g : E → ℝ} (hg : Measurable g)
    (hint : Integrable (g ∘ U) μ)
    (h : ∀ u, μ.real {ω | (u, Z ω) ∈ s} ≤ g u) :
    μ.real {ω | (U ω, Z ω) ∈ s} ≤ ∫ ω, g (U ω) ∂μ := by
  have hp := hu.prodMk hz
  have hm := hi.map_prod_eq_prod_map_map hu.aemeasurable hz.aemeasurable
  have hf : Integrable (s.indicator (1 : E × ℝ → ℝ)) ((μ.map U).prod (μ.map Z)) :=
    (integrable_const _).indicator hs
  change (μ ((fun ω => (U ω, Z ω)) ⁻¹' s)).toReal ≤ _
  rw [← Measure.map_apply hp hs, hm, ← integral_map hu.aemeasurable hg.aestronglyMeasurable]
  change ((μ.map U).prod (μ.map Z)).real s ≤ _
  rw [← integral_indicator_one hs, integral_prod _ hf]
  refine integral_mono hf.integral_prod_left
    ((integrable_map_measure hg.aestronglyMeasurable hu.aemeasurable).mpr hint) ?_
  intro u
  have hm' : MeasurableSet (Prod.mk u ⁻¹' s) :=
    hs.preimage (measurable_const.prodMk measurable_id')
  change ∫ z, (Prod.mk u ⁻¹' s).indicator (1 : ℝ → ℝ) z ∂(μ.map Z) ≤ _
  rw [integral_indicator_one hm', measureReal_def, Measure.map_apply hz hm']
  exact h u

/-- A random nonnegative allowance U for the downward excursion of the outer walk. -/
theorem side_bound {U Z : Ω → ℝ} {h C r : ℝ} (hh : 0 ≤ h)
    (hu : Measurable U) (hz : Measurable Z) (hi : IndepFun U Z μ)
    (hint : Integrable U μ) (hn : ∀ ω, 0 ≤ U ω)
    (hsurv : ∀ y, 0 ≤ y → μ.real {ω | Z ω ≤ y} ≤ C * (1+y) / r) :
    μ.real {ω | Z ω - U ω ≤ h} ≤ C * (1+h+∫ ω, U ω ∂μ) / r := by
  let g := fun x : ℝ => C * (1+h+max x 0) / r
  have he : g ∘ U = fun ω => C * (1+h+U ω) / r := by
    ext ω; simp [g, max_eq_left (hn ω)]
  have hint' : Integrable (g ∘ U) μ := by
    rw [he]; exact (((integrable_const _).add hint).const_mul _).div_const _
  have b := slice_bound hu hz hi (s := {p : ℝ × ℝ | p.2 - p.1 ≤ h})
    (measurableSet_le (measurable_snd.sub measurable_fst) measurable_const)
    (g := g) (by unfold g; fun_prop) hint' (by
      intro u
      refine le_trans (measureReal_mono (s₂ := {ω | Z ω ≤ h + max u 0}) ?_) ?_
      · intro ω hω
        change Z ω - u ≤ h at hω
        exact show Z ω ≤ h + max u 0 by linarith [le_max_left u 0]
      · simpa only [g, add_assoc] using hsurv (h + max u 0) (by positivity))
  refine b.trans_eq ?_
  change ∫ ω, (g ∘ U) ω ∂μ = _
  rw [he, integral_div, integral_const_mul, integral_add (integrable_const _) hint]
  simp

/-- The centre D of the strip and both one-sided tests L and R may use
the same data. Only the gap increment must be independent of all three. -/
theorem strip_bound {D L R Z : Ω → ℝ} {h p : ℝ}
    (hd : Measurable D) (hl : Measurable L) (hr : Measurable R) (hz : Measurable Z)
    (hi : IndepFun (fun ω => (D ω, max (L ω) (R ω))) Z μ) (hlr : IndepFun L R μ)
    (hac : ∀ u, μ.real {ω | |Z ω - u| ≤ h} ≤ p) :
    μ.real {ω | |Z ω - D ω| ≤ h ∧ max (L ω) (R ω) ≤ h} ≤
      μ.real {ω | L ω ≤ h} * μ.real {ω | R ω ≤ h} * p := by
  let A := {x : ℝ × ℝ | x.2 ≤ h}
  have ha : MeasurableSet A := measurableSet_le measurable_snd measurable_const
  let U := fun ω => (D ω, max (L ω) (R ω))
  have hu : Measurable U := hd.prodMk (hl.max hr)
  let g := A.indicator (fun _ => p)
  have he : g ∘ U = (U ⁻¹' A).indicator (fun _ => p) := rfl
  have hint : Integrable (g ∘ U) μ := by
    rw [he]; exact (integrable_const _).indicator (ha.preimage hu)
  have b := slice_bound hu hz hi
    (s := {x : (ℝ × ℝ) × ℝ | max (x.2 - x.1.1) (-(x.2 - x.1.1)) ≤ h ∧ x.1.2 ≤ h})
    ((measurableSet_le ((measurable_snd.sub measurable_fst.fst).max (measurable_snd.sub measurable_fst.fst).neg) measurable_const).inter
      (ha.preimage measurable_fst))
    (g := g) (measurable_const.indicator ha) hint (by
      intro u
      by_cases h' : u ∈ A
      · rw [show g u = p from indicator_of_mem h' _]
        refine le_trans ?_ (hac u.1)
        exact measureReal_mono (fun _ hx => hx.1)
      · change ¬ u.2 ≤ h at h'
        simp [g,A,h'])
  refine b.trans_eq ?_
  change ∫ ω, (g ∘ U) ω ∂μ = _
  rw [he, integral_indicator (ha.preimage hu), setIntegral_const, smul_eq_mul]
  have eq : U ⁻¹' A = L ⁻¹' Iic h ∩ R ⁻¹' Iic h := by ext; simp [U,A]
  rw [eq, measureReal_def, hlr.measure_inter_preimage_eq_mul _ _ measurableSet_Iic
    measurableSet_Iic, ENNReal.toReal_mul]
  rfl

end OracleCount.GridCone
