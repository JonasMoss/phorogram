module
public import GridCounts.StableSlideReturnRate
import Mathlib.Tactic

/-! # Disputed rival knots for a finite family of shifts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The slide scale is chosen before the predictor. Use that same scale for
every integer shift and sum their exceptional probabilities.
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
  obtain ⟨K,hK,h⟩ := stable_slide_return_rate hR hA hs
    (show 0 < q/(I.card+1) by positivity)
  refine ⟨(I.card+1)*K,by positivity,?_⟩
  filter_upwards [h] with d hd
  filter_upwards [hd,self_mem_nhdsWithin] with u hu hu₀
  change 0 < u at hu₀
  intro t D G
  obtain ⟨h,hh,hl,hr,hD,h'⟩ := hu
  refine ⟨h,hh,?_⟩
  intro l
  refine ⟨hl,hr,hD,?_⟩
  intro k hk h₁ h₂ L S v hv
  choose E hE he using fun a : ℤ => h' k hk h₁ h₂ (fun i W => v i W + a)
    (fun i => (hv i).add measurable_const)
  refine ⟨⋃ a ∈ I, E a,?_,?_⟩
  · refine (measureReal_biUnion_finset_le I E).trans ((sum_le_sum fun a _ => hE a).trans ?_)
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  intro w hw M hM x y j m hx hb hy
  let Y (a : ℤ) := slideAlt D h l (fun i W => v i W + a) w (A/t^4) (s/t^2) M x j y m
  have ha (a : ℤ) (ha : a ∈ I) : ((Y a).card:ℝ) ≤ K*L*t/2^(5*d) := by
    have hw' : w ∉ E a := fun hwa => hw (Set.mem_biUnion ha hwa)
    exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (he a w hw' M hM hx hb hy)
  calc
    _ ≤ ∑ a ∈ I, ((Y a).card:ℝ) := by exact_mod_cast (card_biUnion_le (s := I) (t := Y))
    _ ≤ ∑ _a ∈ I, K*L*t/2^(5*d) := sum_le_sum ha
    _ ≤ _ := by
      have hL : 0 < L := zero_lt_one.trans_le h₁
      have ht : 0 < t := by unfold t; positivity
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (show (I.card:ℝ) ≤ I.card+1 by simp)
        (by positivity)).trans_eq ?_
      ring

end OracleCount.GridCone
