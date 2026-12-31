module
public import GridCounts.StableReturnRate
import Mathlib.Tactic

/-! # Counting unshared large turns between returns in a lattice window

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The tolerance is proportional to the square root of the turn scale
divided by the number of bins allowed. The same exceptional event
works for all span bounds, including bounds varying with the mesh.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_return_count {R A s ε q : ℝ} (hR : 1 ≤ R) (hA : 0 < A) (hs : 0 < s)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∃ B₀ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        ∀ B : ℝ, B₀ ≤ B → B ≤ t^2 →
          ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ M : ℕ, 0 < M →
            ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*k) x j →
              BestPath S (fee (linePath p) id 0) x j →
              turnNear S 0 (u*k) (δ*√B/M*L*u) (linePath p) y m →
              let X := returnOpt (linePath p) (B/t^2) (1/(B*t^2)) (A/t^4) (s/t^2) M x j y m
              let Y := returnAlt (linePath p) (B/t^2) (1/(B*t^2)) (A/t^4) (s/t^2) M x j y m
              (X.card:ℝ) + Y.card ≤ ε*L*t/√B := by
  obtain ⟨c,hc,h⟩ := stable_return_rate hR hq
  let e := min ε 1
  have he : 0 < e := lt_min hε zero_lt_one
  refine ⟨c*e^2,by positivity,A^2/(c*e*s),by positivity,?_⟩
  filter_upwards [h he (min_le_right _ _),self_mem_nhdsWithin] with u h hu k hk hl hr
  change 0 < u at hu
  intro L t S B hB hB'
  have hb : 0 < B := lt_of_lt_of_le (by positivity) hB
  obtain ⟨E,hE,ha⟩ := h k hk hl hr B hb hB' A s hA hs ((div_le_iff₀' (by positivity)).mp hB)
  refine ⟨E,hE,?_⟩
  intro p hp M hM x y j m hx hx' hy
  have ht : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  exact (ha p hp M hM hx hx' hy).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (min_le_left _ _) hL.le) ht.le) (sqrt_nonneg _))

end OracleCount.GridCone
