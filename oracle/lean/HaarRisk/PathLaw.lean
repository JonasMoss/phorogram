module
public import HaarRisk.WhiteZoom
public import HaarRisk.GaussianKernel
public import HaarRisk.WhiteBasis
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-! Canonical Brownian split field on the product sigma algebra. All child
maps are defined pathwise. No path continuity is required for the oracle. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

def unitKernel (s t : ℝ) := whiteEnd (min s t)

theorem unitKernel_psd (J : Finset ℝ) :
    (Matrix.of fun s t : J => unitKernel s.val t.val).PosSemidef := by
  let v : ℝ → ℝ := fun _ => 1
  have hk (s t : ℝ) : unitKernel s t = whiteKernel (whiteCut v s) (whiteCut v t) := by
    rw [whiteKernel_self intervalIntegrable_const intervalIntegrable_const]
    simp [unitKernel]
  simp_rw [hk]
  exact Matrix.posSemidef_gram ℝ (fun i : J => whiteCut v i.val)

def pathLaw := gaussianLaw unitKernel

instance pathLaw_prob : IsProbabilityMeasure pathLaw := gaussianLaw_prob unitKernel_psd

theorem path_clock : GaussianClock pathLaw (fun t (w : ℝ → ℝ) => w t) whiteEnd :=
  ⟨gaussianLaw_gaussian unitKernel_psd,measurable_pi_apply,
    gaussianLaw_centered unitKernel_psd,gaussianLaw_cov unitKernel_psd⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℝ → Ω → ℝ} {A : ℝ → ℝ} {l r q : ℝ}

theorem zoom_law (hx : GaussianClock μ X A) (hq : 0 < q) (hlr : l < r)
    (hlin : ∀ u v, l ≤ u → u ≤ v → v ≤ r → A v - A u = q*(v-u)) :
    MeasurePreserving (fun ω => zoom q l r (fun t => X t ω)) μ pathLaw := by
  have h := zoom_clock hx hq hlr hlin
  exact ⟨Measurable.of_eval h.measurable,
    gaussianLaw_unique unitKernel_psd h.gaussian h.measurable h.centered h.cov⟩

theorem path_zoom (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    MeasurePreserving (zoom 1 l r) pathLaw pathLaw := by
  refine zoom_law path_clock one_pos hlr ?_
  intro u v hu huv hv
  rw [whiteEnd_eq (show v ∈ Icc (0:ℝ) 1 from ⟨hl.trans (hu.trans huv),hv.trans hr⟩),
    whiteEnd_eq (show u ∈ Icc (0:ℝ) 1 from ⟨hl.trans hu,huv.trans (hv.trans hr)⟩),one_mul]

end OracleCount.HaarRisk
