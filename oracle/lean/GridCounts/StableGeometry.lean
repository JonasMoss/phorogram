module
public import GridCounts.StableCrossCount
public import GridCounts.StableRefineCount
public import GridCounts.StableUniform
public import GridCounts.StableTurnDef
import Mathlib.Tactic

/-! # Uniform control of crossings and refinements

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At any fixed positive resolution on the natural bin scale, choose
the allowed loss δLu before taking u small. The same good event
controls all pairs of an exact fit and a nearly optimal fit.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {a A η ε q t u L : ℝ}

private theorem stable_ratio (ha : 0 < a) (ht : 0 < t) (hη : 0 < η) (h5 : u*t^5 = 1)
    (ε L : ℝ) :
    10*((ε*η*a^3/20)*L*u)/(η*(a/t^2)^3) = ε/2*L*t := by
  rw [show u = 1/t^5 from (eq_div_iff (by positivity)).mpr h5]
  field_simp
  ring

/-- Each count has its own test. Crossing bins have four separated
endpoints. The refinement count tests sites on optimal edges whose
two endpoints survive. The cutoff D applies to the split radius. -/
theorem stable_geometry (ha : 0 < a) (hA : 0 < A) (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u →
      let t := (1/u)^((1:ℝ)/5)
      let L := (k:ℝ)*u
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*k) x j →
        BestPath S (fee (linePath p) id 0) x j → turnNear S 0 (u*k) (δ*L*u) (linePath p) y m →
        ((crossBins (linePath p) (a/t^2) (A/t^4) x j y m).card:ℝ) +
          (refinedSites (a/t^2) (A/t^4) x j y m).card ≤ ε*L*t := by
  obtain ⟨η,hη,hcov⟩ := stable_cover hA (show 0 < ε/6 by positivity) hq
  have hp := hη.1
  let δ := ε*η*a^3/20
  refine ⟨δ,by unfold δ; positivity,?_⟩
  filter_upwards [hcov,self_mem_nhdsWithin] with u hcov hu k hk hl
  change 0 < u at hu
  let t := (1/u)^((1:ℝ)/5)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨E,hE,hgood⟩ := hcov k hk hl
  refine ⟨E,hE,?_⟩
  intro p hpe x y j m hx hb hy
  obtain ⟨N,hn,hN⟩ := hgood p hpe
  have hs := sampleSites_finite 0 0 (u*k) hu
  have hw : 0 < a/t^2 := by positivity
  have hc := crossBins_bound hs hx hb hy.1 hp hη.2 hw (hN hx hb)
  have hr := refinedSites_card hs hx hb hy.1 hw hp (hN hx hb)
  let e := pathCost (fee (linePath p) id 0) y 0 m -
    segmentValue (latticeSites 0 u) 0 (u*k) (fee (linePath p) id 0)
  have he : e ≤ δ*((k:ℝ)*u)*u := sub_le_iff_le_add'.mpr hy.2
  have hd : 10*e/(η*(a/t^2)^3) ≤ ε/2*((k:ℝ)*u)*t := by
    rw [← stable_ratio ha ht hp (jump_units hu (show t = _ from rfl)).1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity)
  unfold e t at hd
  unfold t at hc hr
  simp only [div_eq_mul_inv] at hc hr hd hn ⊢
  linarith only [hn,hc,hr,hd]

end OracleCount.GridCone
