module
public import GridCounts.StableSlideReturnRate
import Mathlib.Tactic

/-! # Disputed rival knots for a finite family of shifts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Specialize the simultaneous estimate to the rival and a fixed finite set of labels.
-/

open Real MeasureTheory Filter Finset
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_slide_return_family {R A s q : ℝ} (hR : 1 ≤ R) (hA : 0 < A)
    (hs : 0 < s) (hq : 0 < q) (I : Finset ℤ) :
    ∃ K > (0:ℝ), ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ),
      let t := (1/u)^((1:ℝ)/5)
      let D := (2:ℝ)^(8*d)/t^2
      let G := 1+4*A^2/s
      ∃ h > (0:ℝ),
        let l := 2^d*h
        1/(2^(6*d)*t^2) ≤ l ∧ l ≤ (64*G+2)/(2^(6*d)*t^2) ∧ l ≤ D ∧
        ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
          let L := (k:ℝ)*u
          let S := latticeSites 0 u
          ∀ v : ℕ → (ℝ → ℝ) → ℤ, (∀ i, Measurable (v i)) →
            ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E, ∀ M : ℕ, 0 < M →
              ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*k) x j →
                BestPath S (fee (linePath w) id 0) x j →
                turnNear S 0 (u*k) (1/2^(5*d)/M*L*u) (linePath w) y m →
                ((I.biUnion fun a => slideAlt D h l (fun i W => v i W + a) w
                  (A/t^4) (s/t^2) M x j y m).card:ℝ) ≤ K*L*t/2^(5*d) := by
  obtain ⟨K,hK,h⟩ := stable_slide_return_many hR hA hs hq
  refine ⟨K*(I.card+1),by positivity,?_⟩
  filter_upwards [h] with d hd
  filter_upwards [hd] with u hu
  intro t D G
  obtain ⟨h,hh,hl,hr,hD,h'⟩ := hu
  refine ⟨h,hh,?_⟩
  intro l
  refine ⟨hl,hr,hD,?_⟩
  intro k hk h₁ h₂ L S v hv
  obtain ⟨E,hE,he⟩ := h' k hk h₁ h₂ I v hv
  refine ⟨E,hE,?_⟩
  intro w hw M hM x y j m hx hb hy
  exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (he w hw M hM hx hb hy)

end OracleCount.GridCone
