module
public import GridCounts.CostPhysical
import Mathlib.Tactic

/-! # Comparing both families of priced fits

For oracle/notes/ratio-one-general.md, §5, Step 1, (5.1).
Both problems may be optimized at a signed price. This lets us
use a lower price on the sample to control the Gaussian bin count.
-/

open Real Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {M N g q : ℝ → ℝ} {x : ℕ → ℝ} {n k : ℕ}
  {l r a T G β D ρ ω H R C β₀ u : ℝ}

def stepGap (n : ℕ) (T l r : ℝ) (M N g q : ℝ → ℝ) (x : ℕ → ℝ) (k : ℕ) :=
  (n:ℝ)*(pathCost (histogramFee N q 0) x 0 k - pathCost (histogramFee M g 0) x 0 k) -
      stepOffset M N g q T l r

/-- The same offset for every grid origin, every price and all ties. -/
def StepControl (n : ℕ) (T G l r β₀ H u ω : ℝ) (M N g q : ℝ → ℝ) : Prop :=
  ∀ {a β : ℝ} {x : ℕ → ℝ} {k : ℕ}, |β| ≤ β₀ → x 0 = l → x k = r →
    (BestPath (latticeSites a (1/G)) (histogramFee M g (samplePrice n T G β)) x k ∨
      BestPath (latticeSites a (1/G)) (histogramFee N q (samplePrice n T G β)) x k) →
    |stepGap n T l r M N g q x k| ≤ H * stepCount (G/T) k * stepRate (G/T) β u ω

theorem step_control (hD : 0 ≤ D) (hR : 0 ≤ R) (hC : 0 ≤ C) (hb : 0 ≤ β₀) :
    ∃ H > (0:ℝ), ∀ {n : ℕ} {T G l r u ω : ℝ} {M N g q : ℝ → ℝ},
      0 < T → T^3 = (n:ℝ) → 1 ≤ G/T → l ≤ r → T*(r-l) ≤ 2*R → 0 ≤ u → ω ≤ 1 →
      BoundedSlope l r D g → BoundedSlope l r D q → BoundedSlope l r ω (g-q) →
      MassClose 0 (T*(r-l)) (C*u) (stepMass T l M) (stepMass T l N) →
      StepControl n T G l r β₀ H u ω M N g q := by
  obtain ⟨H,hH,he⟩ := stepError_rate hD hR hC hb
  refine ⟨H,hH,?_⟩
  intro n T G l r u ω M N g q ht hc hL hlr hr hu hω hg hq hw hm a β x k hβ ha hk hx
  have hG := ht.trans_le ((one_le_div ht).mp hL)
  have hcount := step_count_bound (zero_lt_one.trans_le hL) k
  refine le_trans ?_ (he hL (mul_nonneg ht.le (sub_nonneg.mpr hlr)) hr hcount.1 hcount.2
    hβ hw.nonneg hω hu)
  rcases hx with hx|hx
  · rw [← abs_neg]
    have h := step_physical (Or.inr hx) hq hg hw.reverse_sub hm.symm
      (mul_nonneg hC hu) ha hk ht hc hG
    unfold stepGap stepOffset
    unfold stepOffset at h
    convert h using 2
    ring
  · exact step_physical (Or.inr hx) hg hq hw hm (mul_nonneg hC hu) ha hk ht hc hG

end OracleCount.GridCone
