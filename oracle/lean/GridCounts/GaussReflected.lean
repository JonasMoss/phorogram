module
public import GridCounts.GaussLimit
public import GridCounts.GaussSlope
public import GridCounts.VisitGaps
public import KernelSlope.UniformDensity
import Mathlib.Tactic

/-! # The reflected pilot in the ideal Gaussian window

For oracle/notes/ratio-one-general.md §5, Step 2, (5.2). In the product
law of (4.1) the slope is independent of the path. We therefore test
the Gaussian law at the slope of each sample outside one exceptional
set. The comparison is simultaneous over all events on the grid.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

/-- The comparison at a given slope, uniformly over all windows at x.
The rescaled comparison is used only away from zero true slope. -/
def GridComparison (f : ℝ → ℝ) (T Λ x R δ s ε : ℝ) : Prop :=
  ∀ {k : ℕ} {l r : ℝ} {t : Fin (k+1) → Icc l r} {P : Measure (WindowPath l r)},
    IsProbabilityMeasure P → WindowGaussian f l r T P → WindowGrid T Λ x R t →
    let Q := latticeLaw k f x Λ
    let Y := driftPath f T x s t
    let σ := deriv f x
    (∀ E, MeasurableSet E → |P.real (Y ⁻¹' E) - Q.real E| ≤ ε) ∧
    (δ ≤ |σ| → |s/σ-1| ≤ 1/4 ∧
      ∀ E, MeasurableSet E → |P.real ((fun g => |σ/s| • Y g) ⁻¹' E) - Q.real E| ≤ ε)

def ReflectedGridTV (f : ℝ → ℝ) (b G : ℕ → ℝ) (ζ R δ : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
    ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧ (iidLaw (densLaw f) n).real bad ≤ 8/(n:ℝ) ∧
      ∀ X ∉ bad, ∀ {x : ℝ} {χ : ℝ → ℝ}, x ∈ Icc ζ (1-ζ) → LocalCutoff ζ x χ →
        GridComparison f (cubeTime n) (G n/cubeTime n) x R δ (cutSlope χ (b n) x X) ε

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {L : ℝ≥0}
  {G b : ℕ → ℝ} {d ζ R δ : ℝ}

/-- A single slope tolerance gives both comparisons for any pilot. -/
theorem uniform_grid_tv (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hg : SampleRegime cubeTime G) (hR : 0 ≤ R) (hδ : 0 < δ) {ε : ℝ} (he : 0 < ε) :
    ∃ η > (0:ℝ), ∀ᶠ n in atTop,
      let T := cubeTime n
      let Λ := G n/T
      ∀ {x s : ℝ}, x ∈ Ioo (0:ℝ) 1 → √Λ*|s-deriv f x| ≤ η →
        GridComparison f T Λ x R δ s ε := by
  have hp' : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t := fun t ht => (hp t ht).le
  have hf' := smooth_h1_density hf hp'
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    hf.continuousOn
  obtain ⟨D,hD⟩ := visit_density_slope hf
  obtain ⟨η,hη,hsmall⟩ := gauss_tolerance hg (f a) D L hR hδ he
  refine ⟨η,hη,?_⟩
  filter_upwards [hsmall,hg.fine.eventually_ge_atTop 1] with n hn hΛ
  intro T Λ x s hx' hs' k l r t P hP hpath ht
  have hlow : ∀ y ∈ Icc (0:ℝ) 1, f a ≤ f y := fun _ hy => hmin hy
  constructor
  · intro E he'
    exact (hpath.grid_tv hf' (hp a ha) hlow hD hl hx' hR ht _ he').trans
      (hn.1 _ ((le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_sqrt.mpr hΛ)).trans hs'))
  · intro hσ
    obtain ⟨hclose,herr⟩ := hn.2 ht.size hσ hs'
    exact ⟨hclose,fun E he' => (hpath.scaled_grid_tv hf' (hp a ha) hlow hD hl hx' hR ht
      (abs_pos.mp (hδ.trans_le hσ)) (hclose.trans (by norm_num)) he').trans herr⟩

/-- The fifth-root pilot gives both total variation limits on both
polynomial grid ranges, with the same bad event even across centers. -/
theorem reflected_grid_tv (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1)) (hb : FifthRange b)
    (hg : SampleRegime cubeTime G) (hd : d ≤ 2/3)
    (hG : ∀ᶠ n : ℕ in atTop, G n ≤ (n:ℝ)^d)
    (hz : 0 < ζ) (hR : 0 ≤ R) (hδ : 0 < δ) :
    ReflectedGridTV f b G ζ R δ := by
  have hp' : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t := fun t ht => (hp t ht).le
  have hr : ReflectedRates f b G (1/2) (1/2) :=
    reflected_rates hf hp' hl hb ((hg.size.mono fun _ h => h.le).and hG)
      (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
  intro ε he
  obtain ⟨η,hη,hsmall⟩ := uniform_grid_tv hf hp hl hg hR hδ he
  filter_upwards [hsmall,gauss_cut_slope hr hb hg hz hη] with n hn hcut
  obtain ⟨bad,hm,hw,hs⟩ := hcut
  refine ⟨bad,hm,hw,?_⟩
  intro X hX x χ hx hc
  exact hn ⟨hz.trans_le hx.1,hx.2.trans_lt (sub_lt_self _ hz)⟩ (hs X hX hx hc)

end OracleCount.GridCone
