module
public import GridCounts.StableSlideShift
import Mathlib.Tactic

/-! # Conflicts on cells finer than the natural width

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each knot forces visits at only a bounded number of translates per
cell. The knot count thus replaces the square-root estimate in the
first term. The oscillation term still uses the full cell bound.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_fine_shift_many {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
      1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ {L D g γ h : ℝ} {J n m N f : ℕ},
      0 < g → 0 ≤ γ → 0 < n → g = m*u → h = n*g → 3 ≤ N → L = N*h → f*h ≤ L/4 →
      1024*(100*((J:ℝ)+1))^2*h ≤ L → 8*h ≤ D → L ≤ D → 32*γ < D^2*g → L*2^(2*J) ≤ 1 →
      ∀ A : Finset ℤ, ∀ v : ℕ → (ℝ → ℝ) → ℤ, (∀ i, Measurable (v i)) →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath w) x j →
            ∃ I : Finset ℕ, (∀ a ∈ A, ∀ i ∈ slideInterior (u*k) h L,
              (i+2)/N ∈ occupiedCells L x j →
              |slideDir D (v i (outsideTrace (i*h) (i*h+L) w) + a)| * √L ≤ 1 →
              ∀ hu : 0 < u, pairConflict (latticeSites 0 u) (u*k) D γ (i*h) (i*h+L)
                (slideSites hu (i*h+2*h) (i*h+3*h+f*h)) (fun W => v i W + a) w → i ∈ I) ∧
              (I.card:ℝ) ≤
              (K*(A.card+1))*N*((1/u)^((1:ℝ)/5))/n + (K*(A.card+1))*N/(2^J*√L) := by
  obtain ⟨K,hK,h⟩ := stable_pair_shift_many_max hR hq
  refine ⟨K,hK,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with u hu hu₀ k hk hl hr L D g γ h J n m N f
    hg hγ hn hm hh hN hL hf hs hd hD hgap hJ A v hv
  change 0 < u at hu₀
  obtain ⟨E,hE,he⟩ := hu k hk hl hr hg hγ hn hm hh hN hL hf hs hd hD hgap hJ A v hv
  refine ⟨E,hE,?_⟩
  intro w hw x j hx
  obtain ⟨I,hI,hc⟩ := he w hw hx
  refine ⟨I,hI,hc.trans (add_le_add ?_ le_rfl)⟩
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (le_max_right (√L) (1/((1/u)^((1:ℝ)/5)))) (by positivity : (0:ℝ) ≤ n))).trans_eq ?_
  rw [← mul_div_assoc,mul_one,div_div_eq_mul_div]

end OracleCount.GridCone
