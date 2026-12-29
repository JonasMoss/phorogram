module
public import GridCounts.StableLongSlide
public import GridCounts.StableSlideGentle
import Mathlib.Tactic

/-! # Isolated rival edges of any turn size

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Add the rival edges to the long-run test. A missed large turn is already covered. The other turns are covered by the exterior predictor and the comparison of secants between returns.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem longExceptions_mono {U V : Finset ℕ} (h : U ⊆ V) (D : ℝ) (P : ℕ) (x : ℕ → ℝ) (j : ℕ) :
    longExceptions D P U x j ⊆ longExceptions D P V x j := by
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · exact mem_union.mpr (Or.inl hi)
  obtain ⟨hi,v,hv,hm⟩ := mem_filter.mp hi
  exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi,v,hv,h hm⟩))

theorem stable_long_isolated_uniform {R A s ε q : ℝ} (hR : 1 ≤ R) (hA : 0 < A) (hs : 0 < s)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ d : ℕ in atTop, ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ C > (0:ℝ), (longSpan d:ℝ)*(K*((slideLabels C).card+1))/2^(5*d) ≤ ε/2 → ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        let B := (2:ℝ)^(6*d)
        let D := (2:ℝ)^(8*d)/t^2
        let b := 1/(B*t^2)
        let ρ := (64*(1+4*A^2/s)+2)/(B*t^2)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E, ∀ M : ℕ, 0 < M →
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄ ⦃T : Set ℝ⦄, Route S 0 (u*k) x j →
            BestPath S (fee (linePath w) id 0) x j →
            turnNear S 0 (u*k) (δ/M*L*u) (linePath w) y m →
            BestPath T (fee (linePath w) id 0) y m →
            let X := returnOpt (linePath w) (B/t^2) b (A/t^4) (s/t^2) M x j y m
            let Y := returnAlt (linePath w) (B/t^2) b (A/t^4) (s/t^2) M x j y m
            let V := isolatedAlt (linePath w) D b ρ C (A/t^4) (s/t^2) M x j y m
            ((longExceptions D (longSpan d) X x j).card:ℝ) +
              (longExceptions D (longSpan d) (Y ∪ V) y m).card ≤ ε*L*t := by
  obtain ⟨K,hK,h₁⟩ := stable_gentle_many hR hA hs (half_pos hq)
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [h₁,stable_long_return hR hA hs (half_pos hε) (half_pos hq)] with d h₁ h₂
  obtain ⟨g,hg,h₁⟩ := h₁
  obtain ⟨f,hf,h₂⟩ := h₂
  refine ⟨min f g,lt_min hf hg,?_⟩
  filter_upwards [h₁,h₂,self_mem_nhdsWithin] with u h₁ h₂ hu C hC h₃ k hk hl hr
  change 0 < u at hu
  intro L t S B D b ρ
  have ht : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  obtain ⟨E,hE,he⟩ := h₂ k hk hl hr
  obtain ⟨F,hF,hf⟩ := h₁ C hC k hk hl hr
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro w hw M hM x y j m T hx hb hy ho X Y V
  let U := gentleAlt (linePath w) D b ρ C (A/t^4) (s/t^2) M x j y m
  have hnear {a : ℝ} (ha : min f g ≤ a) :
      turnNear S 0 (u*k) (a/M*L*u) (linePath w) y m := hy.mono (by gcongr)
  have ha := he w (fun h => hw (Or.inl h)) M hM hx hb (hnear (min_le_left _ _))
  let K' := K*((slideLabels C).card+1)
  have hc : (U.card:ℝ) ≤ K'*L*t/2^(5*d) :=
    hf w (fun h => hw (Or.inr h)) M hM hx hb (hnear (min_le_right _ _)) ho
  have hp : 1 ≤ (longSpan d:ℝ) := by
    exact_mod_cast (show 0 < longSpan d by unfold longSpan; positivity)
  have hcharge : ((longSpan d:ℝ)+1)*U.card ≤ ε/2*L*t := by
    calc
      _ ≤ (2*longSpan d)*(K'*L*t/2^(5*d)) :=
        mul_le_mul (by linarith only [hp]) hc (by positivity) (by positivity)
      _ = ((longSpan d:ℝ)*(2*K*((slideLabels C).card+1))/2^(5*d))*L*t := by unfold K'; ring
      _ ≤ _ := by gcongr
  have hcover : V ⊆ Y ∪ U := isolatedAlt.cover (by unfold b B; positivity)
    (by unfold ρ B; positivity) (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega : 6*d ≤ 8*d)) (sq_nonneg _))
  have hsub : Y ∪ V ⊆ Y ∪ U := union_subset subset_union_left hcover
  have hy' := (Nat.cast_le (α := ℝ)).mpr ((card_le_card
    (longExceptions_mono hsub D (longSpan d) y m)).trans (longExceptions_union D (longSpan d) Y U y m))
  push_cast at hy'
  linarith only [hy',ha,hcharge]

theorem stable_long_isolated {R A s C ε q : ℝ} (hR : 1 ≤ R) (hA : 0 < A) (hs : 0 < s)
    (hC : 0 < C) (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ d : ℕ in atTop, ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        let B := (2:ℝ)^(6*d)
        let D := (2:ℝ)^(8*d)/t^2
        let b := 1/(B*t^2)
        let ρ := (64*(1+4*A^2/s)+2)/(B*t^2)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E, ∀ M : ℕ, 0 < M →
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄ ⦃T : Set ℝ⦄, Route S 0 (u*k) x j →
            BestPath S (fee (linePath w) id 0) x j →
            turnNear S 0 (u*k) (δ/M*L*u) (linePath w) y m →
            BestPath T (fee (linePath w) id 0) y m →
            let X := returnOpt (linePath w) (B/t^2) b (A/t^4) (s/t^2) M x j y m
            let Y := returnAlt (linePath w) (B/t^2) b (A/t^4) (s/t^2) M x j y m
            let V := isolatedAlt (linePath w) D b ρ C (A/t^4) (s/t^2) M x j y m
            ((longExceptions D (longSpan d) X x j).card:ℝ) +
              (longExceptions D (longSpan d) (Y ∪ V) y m).card ≤ ε*L*t := by
  obtain ⟨K,hK,h⟩ := stable_long_isolated_uniform hR hA hs hε hq
  filter_upwards [h,slide_span (show 0 < K*((slideLabels C).card+1) by positivity)
    (half_pos hε)] with d hd hc
  obtain ⟨δ,hδ,hδ'⟩ := hd
  exact ⟨δ,hδ,hδ'.mono fun _ hu => hu C hC hc⟩

end OracleCount.GridCone
