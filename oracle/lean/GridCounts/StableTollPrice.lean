module
public import GridCounts.StableTollTail
public import GridCounts.StablePinPrice
import Mathlib.Tactic

/-! # The return estimate at small prices on the Gaussian lattice

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the return cutoff before the price range. The set of good
samples works simultaneously for all toll cutoffs and thresholds,
both of which may be chosen after seeing the sample.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_toll_tail {R ε q : ℝ} (hR : 1 ≤ R) (C : ℝ) (hε : 0 < ε) (hq : 0 < q) :
    ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n : ℕ,
      0 < n → 1 ≤ (n:ℝ)*u → (n:ℝ)*u ≤ R →
        let L := (n:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*n) x j →
            BestPath S (fee (linePath p) id 0) x j →
            ∀ h : ℝ, 0 ≤ h → h ≤ a → ∀ D H : ℝ,
              let v := linePrice u h
              pinTail S 0 (u*n) (linePath p) D x j v H -
                tollTail S 0 (u*n) (linePath p) D (C/t^2) x j v H ≤ h*ε*L*u := by
  obtain ⟨a,ha,hw⟩ := stable_pin_price hR C (show 0 < ε/3 by positivity) hq
  refine ⟨a,ha,?_⟩
  filter_upwards [hw,self_mem_nhdsWithin] with u hw hu n hn hl hr
  change 0 < u at hu
  intro L t S
  obtain ⟨E,hE,he⟩ := hw n hn hl hr
  refine ⟨E,hE,?_⟩
  intro p hp x j hx hb h hh hha D H v
  have hs : (S ∩ Icc 0 (u*n)).Finite := sampleSites_finite _ _ _ hu
  have hm : pathCost (fee (linePath p) id 0) x 0 j = lineZeroMin n u p :=
    hx.optimum_cost hs hb
  refine (hx.tollTail_error hs (linePath p) D (C/t^2) v H).trans ?_
  rw [hm]
  refine (mul_le_mul_of_nonneg_left (he p hp hx hb h hh hha) (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_
  rw [linePrice_window hu]
  unfold L
  ring

end OracleCount.GridCone
