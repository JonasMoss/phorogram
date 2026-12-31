module
public import GridCounts.StableTurnCover
import Mathlib.Tactic

/-! # Uniform stability for changes between nearby shared knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Give the two fits arbitrary numbers of crossings. On either path
count disputed knots lying between shared knots at most M edges
apart on that path. Only a bounded incoming length and a lower
bound on the chord error are needed, in natural bin units.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {a B ε q : ℝ} {M : ℕ}

theorem stable_local (ha : 0 < a) (hB : 0 < B) (hM : 0 < M) (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u →
      let t := (1/u)^((1:ℝ)/5)
      let L := (k:ℝ)*u
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*k) x j →
        BestPath S (fee (linePath p) id 0) x j → turnNear S 0 (u*k) (δ*L*u) (linePath p) y m →
        ((localDisputed (linePath p) (B/t^2) (a/t^4) M x j y m).card:ℝ) +
          (localDisputed (linePath p) (B/t^2) (a/t^4) M y m x j).card ≤ ε*L*t := by
  obtain ⟨g,hg,hcov⟩ := stable_turn_cover ha hB (show 0 < ε/4 by positivity) hq
  let δ := ε*g/(8*M)
  refine ⟨δ,by unfold δ; positivity,?_⟩
  filter_upwards [hcov,self_mem_nhdsWithin] with u hcov hu k hk hl
  change 0 < u at hu
  let t := (1/u)^((1:ℝ)/5)
  have ht : 0 < t := by unfold t; positivity
  have h5 := (jump_units hu (show t = _ from rfl)).1
  obtain ⟨E,hE,hgood⟩ := hcov k hk hl
  refine ⟨E,hE,?_⟩
  intro p hpe x y j m hx hb hy
  obtain ⟨N,hn,hN⟩ := hgood p hpe
  have hs := sampleSites_finite 0 0 (u*k) hu
  have hc : 0 < g/t^6 := by positivity
  have h₁ := localDisputed_opt (M := M) hs hx hb hy.1 hc hN
  have h₂ := localDisputed_alt (M := M) hs hx hb hy.1 hc hN
  let e := pathCost (fee (linePath p) id 0) y 0 m -
    segmentValue (latticeSites 0 u) 0 (u*k) (fee (linePath p) id 0)
  have he : e ≤ δ*((k:ℝ)*u)*u := sub_le_iff_le_add'.mpr hy.2
  have hd : 2*(M:ℝ)*e/(g/t^6) ≤ ε/4*((k:ℝ)*u)*t := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hc.le).trans_eq ?_
    unfold δ
    rw [show u = 1/t^5 from (eq_div_iff (by positivity)).mpr h5]
    field_simp
    ring
  refine (add_le_add h₁ h₂).trans ?_
  have hu' := add_le_add hn hd
  exact (add_le_add hu' hu').trans_eq (by unfold t; ring)

end OracleCount.GridCone
