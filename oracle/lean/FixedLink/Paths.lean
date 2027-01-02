import CutLaw.Example
import BestWidth.Floor
import Penalised.Homogeneous
import Mathlib.Tactic

/-! # Brownian scaling for the limit law of the cuts

`stretch c` and `turn` map a two-sided Brownian motion to another one: x ↦ B(cx)/√c and x ↦ -B(x).
`exists_spot` gives the highest point V of B(v) - v²/4 as a measurable function of the path. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
namespace OracleCount.FactorFour.FixedLink
open CutLaw HistogramAIC.Linear Penalised.Local BestWidth

/-- The two-sided path x ↦ B(cx)/√c. -/
def stretch (c : ℝ) (p : Pair) : Pair := (dil c p.1, dil c p.2)
/-- The two-sided path -B. -/
def turn (p : Pair) : Pair := (Penalised.flip p.1, Penalised.flip p.2)

theorem stretch_law {c : ℝ} (hc : 0 < c) : MeasurePreserving (stretch c) law law :=
  (dil_law hc).prod (dil_law hc)
theorem turn_law : MeasurePreserving turn law law :=
  Penalised.flip_law.prod Penalised.flip_law

theorem B_stretch {c : ℝ} (hc : 0 < c) (p : Pair) (x : ℝ) :
    B (stretch c p) x = B p (c*x) / √c := by
  have h1 : max (c*x) 0 = c * max x 0 := by rw [mul_max_of_nonneg _ _ hc.le, mul_zero]
  have h2 : max (-(c*x)) 0 = c * max (-x) 0 := by
    rw [mul_max_of_nonneg _ _ hc.le, mul_zero, mul_neg]
  simp only [B, W, stretch, dil, ContinuousMap.coe_mk, h1, h2, neg_zero, max_self, mul_zero,
    max_eq_left (le_max_right x 0), max_eq_left (le_max_right (-x) 0)]
  ring

theorem B_turn (p : Pair) (x : ℝ) : B (turn p) x = -B p x := by
  simp only [B, W, turn, Penalised.flip, ContinuousMap.coe_mk, neg_zero, max_self,
    max_eq_left (le_max_right x 0), max_eq_left (le_max_right (-x) 0)]
  ring

/-- **The spot V.** The highest point of B(v) - v²/4 is unique almost surely, and measurable. -/
theorem exists_spot : ∃ V : Pair → ℝ, Measurable V ∧
    ∀ᵐ q ∂law, ∀ v, v ≠ V q → B q v - v^2/4 < B q (V q) - V q^2/4 := by
  have := half_dens.prob
  obtain ⟨V₀, hm, h0, -⟩ := half_law
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Pair) 1
  have he : MeasurePreserving e (paths 2) (law.prod (Measure.pi fun _ : Fin 2 => law)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 3 => law) 1
  have he' : MeasurePreserving (fun z : (Fin 2 → Pair) × Pair => e.symm (z.2, z.1))
      ((Measure.pi fun _ : Fin 2 => law).prod law) (paths 2) :=
    (he.symm e).comp Measure.measurePreserving_swap
  have h1 := Measure.ae_ae_of_ae_prod (he'.quasiMeasurePreserving.ae h0)
  obtain ⟨r, hr⟩ := h1.exists
  have hz (q : Pair) : e.symm (q, r) 1 = q := by
    have := e.apply_symm_apply (q, r)
    exact congrArg Prod.fst this
  let V := fun q : Pair => V₀ (e.symm (turn q, r))
  refine ⟨V, hm.comp (e.symm.measurable.comp (turn_law.measurable.prodMk measurable_const)), ?_⟩
  filter_upwards [turn_law.quasiMeasurePreserving.ae hr] with q hq v hv
  have := hq v hv
  simp only [hz, B_turn] at this
  change -B q (V q) + V q^2/4 < _ at this
  linarith

/-- Limits in law depend on the law of the limit only. -/
theorem law_limit {E Ω' Ω'' : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω'] [MeasurableSpace Ω''] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {X : ∀ n, Ω n → E} {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {ν' : Measure Ω''} [IsProbabilityMeasure ν']
    {Z : Ω' → E} {Z' : Ω'' → E} (h : TendstoInDistribution X atTop Z μ ν)
    (hZ : IdentDistrib Z Z' ν ν') : TendstoInDistribution X atTop Z' μ ν' where
  forall_aemeasurable := h.forall_aemeasurable
  aemeasurable_limit := hZ.aemeasurable_snd
  tendsto := by
    have h1 := h.tendsto
    refine h1.trans_eq (congrArg 𝓝 (Subtype.ext hZ.map_eq))

end OracleCount.FactorFour.FixedLink
