module
public import Penalised.FastPressureTransfer
import Mathlib.Tactic

/-! Upper bounds on pressure increments by pathwise repair. A comparison partition can use the full auxiliary randomness and requires no measurable selection. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressureRepair
open Real MeasureTheory Set Filter Topology MarkedBase ScanSampleRate ScanPooled PressureValue PressureFit MarkedPieces PressureTransfer PressureComparison PressureIntegral ProbabilityTheory
open scoped Classical

variable {n : ℕ} {f F : ℝ → ℝ} {b U α γ v p w h L δ : ℝ}
  {fit : (Fin n → ℝ) → Bins} {D S : Bins}

theorem estimate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Fin n → ℝ} {Z : Ω → ℝ}
    (hf : H1Density f) (hg : 0 ≤ γ) (hu : w ≤ 1)
    (hb : ∀ u, Bounded n α γ f w h L p u)
    (r : Pick (data f n) α γ f w h L p v δ fit)
    (hx : HasLaw X (data f n) μ) (hz : Integrable Z μ)
    (hr : ∀ᵐ x ∂μ, ∃ E, Valid w E ∧
      scoreAt α γ f h L p v (X x) (fit (X x)) ≤ scoreAt α γ f h L p 0 (X x) E + Z x) :
    pressure α γ f n w h L p v - pressure α γ f n w h L p 0 ≤ (∫ x, Z x ∂μ) + δ := by
  have := hf.prob
  have hi := r.integrable hf.dens.cont hg (hb v)
  have hi' := PressureValue.integrable (μ := data f n) hf.dens.cont hg hu (hb 0)
  have hle := integral_mono_ae (hx.integrable_comp hi) ((hx.integrable_comp hi').add hz) (by
    filter_upwards [hr] with x h
    obtain ⟨E,he,hE⟩ := h
    exact hE.trans (add_le_add_left (major (hb 0) (X x) he) _))
  rw [integral_add' (hx.integrable_comp hi') hz,hx.integral_comp hi.aestronglyMeasurable,
    hx.integral_comp hi'.aestronglyMeasurable] at hle
  have hs := (r.sandwich hf hg hu (hb v)).2
  unfold meanAt at hs
  unfold pressure at hs ⊢
  linarith only [hle,hs]

variable {N : ℕ → ℕ} {h L W z : ℕ → ℝ}

/-- A coupling can be chosen separately for each tilted near-maximiser. Only
the upper bound Z on the score difference must be integrated. -/
def Repair (F f : ℝ → ℝ) (S : Bins) (α γ : ℝ) (N : ℕ → ℕ) (W h L z : ℕ → ℝ)
    (v : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ fit,
    Pick (data f (N i)) α γ f (W i) (h i) (L i) (z i) v (h i) fit →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : Ω → Fin (N i) → ℝ) (Z : Ω → ℝ),
    HasLaw X (data f (N i)) μ ∧ Integrable Z μ ∧
    (∀ᵐ x ∂μ, ∃ E, Valid (W i) E ∧
      scoreAt α γ f (h i) (L i) (z i) v (X x) (fit (X x)) ≤
      scoreAt α γ f (h i) (L i) (z i) 0 (X x) E + Z x) ∧
    L i * ((∫ x, Z x ∂μ) + totalInc F f α γ (L i) (z i) v S) ≤
      ε * PressurePair.width γ f S z L i

theorem repair_iff (reg : Regime atTop N L h W) (hf : H1Density f)
    (P : Conditions f D S b U) (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ) :
    Compare F f S α γ N W h L z v ↔ Repair F f S α γ N W h L z v := by
  have := hf.prob
  constructor
  · intro ht ε he
    have hc := (compare_iff reg hf P hs ha hg).mp ht
    filter_upwards [hc ε he,eventually_pick reg hf P ha hg,reg.pos,bounds reg hf P ha hg]
      with i hi hp hh hb fit hr
    obtain ⟨base,hl⟩ := hp.2 (z i) 0 _ hh
    have h₁ := hr.integrable hf.dens.cont hg (hb _ _)
    have h₂ := hl.integrable hf.dens.cont hg (hb _ _)
    refine ⟨_,_,_,id,_,HasLaw.id,h₁.sub h₂,?_,?_⟩
    · filter_upwards [hl.near] with x hx
      refine ⟨base x,hx.valid,?_⟩
      simp
    rw [integral_sub' h₁ h₂]
    exact hi _ _ hr hl
  intro ht ε he
  filter_upwards [ht _ (half_pos he),PressureTransfer.slack reg (MarkedRisk.positive hf P hs γ) z ε he,
    reg.level.eventually (eventually_gt_atTop 0),bounds reg hf P ha hg,
    eventually_pick reg hf P ha hg,reg.pos] with i hi he' hl hb hp hh
  obtain ⟨fit,hr⟩ := hp.2 (z i) v _ hh
  obtain ⟨Ω,m,μ,X,Z,hx,hz,hE,hu⟩ := hi _ hr
  have h₁ := estimate hf hg hp.1 (hb (z i)) hr hx hz hE
  unfold discrepancy PressureSupport.changeAt PressureSupport.V
  linarith only [mul_le_mul_of_nonneg_left h₁ hl.le,he',hu]

end OracleCount.Penalised.Extreme.Fast.PressureRepair
