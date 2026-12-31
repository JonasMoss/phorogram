module
public import GridCounts.ConeSampleBlock
public import GridCounts.ConeSampleCentre
public import GridCounts.ConeSampleSlope
public import GridCounts.ConeSampleTransportIntervals
import Mathlib.Tactic

/-! # A successful sample block forces a common physical knot

For oracle/notes/ratio-one-general.md, §3, Lemma 1. The tip is chosen
from the data before the price, target or fitted interval. The physical
price range is checked at every possible origin so that this choice
places no further restrictions on the successful block.
-/

open Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- A single lattice site in the test interval is an interior knot of
every admissible fit. The second interval alternative restricts only
the bins of the minimizer that meet the middle half of [A,B]. -/
def SampleKnot (f : ℝ → ℝ) (n : ℕ) (b : Batch) (a δ A B L U σ : ℝ) : Prop :=
  ∃ t ∈ latticeSites a δ, t ∈ Icc L U ∧
    ∀ {q : ℝ → ℝ} {price : ℝ} {x : ℕ → ℝ} {j : ℕ},
      PhysicalSlope A B σ q →
      (∀ y ∈ Icc A B, ∀ h : ℝ, 0 < h → (n:ℝ)*h^3*σ^2 = f y →
        -(δ/h/10^13) ≤ (n:ℝ)/f y*price ∧ (n:ℝ)/f y*price ≤ 1/10^26) →
      BestPath (latticeSites a δ) (histogramFee (observedMass n b) q price) x j →
      x 0 ≤ L → U ≤ x j →
      ((A ≤ x 0 ∧ x j ≤ B) ∨
        (A+(B-A)/4 ≤ L ∧ U ≤ B-(B-A)/4 ∧
          ∀ k < j, x k ≤ B-(B-A)/4 → A+(B-A)/4 ≤ x (k+1) → x (k+1)-x k ≤ (B-A)/4)) →
      ∃ k, 0 < k ∧ k < j ∧ x k = t

theorem SampleBlock.forces {f : ℝ → ℝ} {n : ℕ} {b : Batch} {a δ A B L U σ t : ℝ}
    (v : SampleBlock A B) (hN : 0 < n) (hf : ContinuousOn f (Icc 0 1))
    (hl : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hs : PhysicalSlope A B σ f) (hσ : σ ≠ 0)
    (hv : (n:ℝ)*v.h^3*σ^2 = f v.x) (ha : v.a = (a-v.x)/v.h) (hu : v.u = δ/v.h)
    (hL : L ≤ v.loc (-256)) (hU : v.loc 257 ≤ U)
    (he : ReferenceSpike v.grid (v.path f n b) t) :
    SampleKnot f n b a δ A B L U σ := by
  have ht : t ∈ Icc (-256:ℝ) 257 := by
    constructor <;> linarith only [abs_le.mp he.centre]
  have hlat : v.loc t ∈ latticeSites a δ := by
    apply (mem_lattice_normalize v.pos).mp
    rw [← ha,← hu]
    exact he.site.1
  refine ⟨v.loc t,hlat,⟨hL.trans (v.mono ht.1),(v.mono ht.2).trans hU⟩,?_⟩
  intro q price x j hq hprice hx hxl hxu hfit
  obtain ⟨hk,hscale,hcost⟩ := sample_scale hN (hl v.x v.centre) v.pos hσ hv
  have hp := hprice v.x v.origin v.h v.pos hv
  rw [← hcost] at hp
  have hc := observedMass_centred hN hf (fun y hy => (hl y hy).le)
    v.pos v.in_support (v.height f n) b
  have hsign : |σ / (|σ|)| = 1 := by rw [abs_div,abs_abs,div_self (abs_ne_zero.mpr hσ)]
  have mesh := v.mesh
  have fine := v.fine
  unfold grid at he hc
  rw [ha,hu] at he hc
  rw [hu] at mesh fine
  refine he.physical_knot v.pos hk mesh fine v.left v.right hc hsign
    (hs.normalize v.pos hk hscale v.x) (hq.normalize v.pos hk hscale v.x)
    hp.1 hp.2 hx (hxl.trans hL) (hU.trans hxu) ?_
  exact hfit.imp_right fun h => ⟨h.1.trans hL,hU.trans h.2.1,h.2.2⟩

end OracleCount.GridCone
