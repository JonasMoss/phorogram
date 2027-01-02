module
public import GridCounts.PriceCharge
import Mathlib.Tactic

/-! # The Gaussian boundary cost is uniform in the window length

For oracle/notes/ratio-one-general.md §3, (3.2). Sum the missed cell
bounds by depth and integrate the common-knot comparison.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {C c u β Q : ℝ} {k : ℕ}

theorem line_boundary (hu : 0 < u) (hk : 0 < k) (hc : 0 < c) (hQ : 0 ≤ Q)
    (hp : linePrice u β ∈ Icc (-(u/10^13)) (1/10^26))
    (h : ∀ L d : ℝ, 1 ≤ d → lineLaw.real {p | ¬ lineSite (linePath p) 0 u L d} ≤
      C * exp (-c*√d))
    (hs : ∀ᵐ p ∂lineLaw, optimalLine (latticeSites 0 u) (fee (linePath p) id (linePrice u β))
      (priceKnots 0 u β p))
    (henv : ∀ L : ℝ, ∃ V : Path × Path → ℝ, MemLp V 2 lineLaw ∧
      (∫ p, V p ^ 2 ∂lineLaw) ≤ Q^2 ∧ ∀ᵐ p ∂lineLaw, LineEnvelope u β L (V p) p) :
    (∫ p, |((lineBins k u β p:ℝ)+1) - lineTotal k u β p| ∂lineLaw) ≤
      windowConstant (max 1 (2*C)) c 4 * Q := by
  let r := ⌈u*k⌉₊
  have hlen : (r:ℝ)-1 < u*k := sub_lt_iff_lt_add.mpr
    (Nat.ceil_lt_add_one (by positivity))
  have hlen' : u*k ≤ r := Nat.le_ceil _
  choose V hv hsq he using fun i : Fin r => henv i.val
  have h₂ (i : Fin r) (hi : 1 < windowDepth i) :=
    And.intro (lineFlank_rate h 0 i hi)
      (lineFlank_rate h (u*k-((windowDepth i-1:ℕ):ℝ)) i hi)
  obtain ⟨hint,hb⟩ := flanks_moment 1 hc hQ (fun i => lineFlank_meas u 0 i)
    (fun i => lineFlank_meas u (u*k-((windowDepth i-1:ℕ):ℝ)) i) h₂ hv hsq
  have hi := ((integrable_lineBins hk hu β).add (integrable_const 1)).sub (lineTotal_mean hu k β).1
  refine (integral_mono_ae hi.abs hint ?_).trans hb
  have hcount : (latticeSites 0 u).Countable := countable_range _
  filter_upwards [hs,ae_all_iff.mpr he,uniqueFirst_ae hcount (linePrice u β)]
    with p hopt henv' hfirst
  exact line_charge (V := V) hu hk hp hlen hlen' hfirst hopt henv'

theorem latticePsi_mem (θ β : ℝ) : latticePsi θ β ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg,(measureReal_mono (μ := lineLaw) (subset_univ _)).trans_eq probReal_univ⟩

theorem line_expectation (hu : 0 < u) (hk : 0 < k) {D : ℝ}
    (h : (∫ p, |((lineBins k u β p:ℝ)+1) - lineTotal k u β p| ∂lineLaw) ≤ D) :
    |(∫ p, (lineBins k u β p:ℝ) ∂lineLaw) - (k:ℝ)*latticePsi (u^3) β| ≤ D+1 := by
  obtain ⟨hi,he⟩ := lineTotal_mean hu k β
  have hb := (abs_integral_le_integral_abs (μ := lineLaw)
    (f := fun p => ((lineBins k u β p:ℝ)+1) - lineTotal k u β p)).trans h
  have hj := integrable_lineBins hk hu β
  have hj' : Integrable (fun p => (lineBins k u β p:ℝ)+1) lineLaw := hj.add (integrable_const 1)
  rw [integral_sub hj' hi,integral_add hj (integrable_const 1),
    integral_const,probReal_univ,one_smul,he,abs_le] at hb
  have hp := latticePsi_mem (u^3) β
  rw [abs_le]
  constructor <;> linarith only [hp.1,hp.2,hb.1,hb.2]

end OracleCount.GridCone
