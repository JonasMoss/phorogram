module
public import GridCounts.StableLongIsolated
public import GridCounts.StableSlideNearby
public import GridCounts.StableSlideReach
import Mathlib.Tactic

/-! # Removing the time restriction for nearby returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use a polynomially growing separation bound to predict the slope. If a qualifying pair of returns is farther apart, charge the start using the truncated widths on the rival.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_long_nearby {R A s ε q : ℝ} (hR : 1 ≤ R) (hA : 0 < A) (hs : 0 < s)
    (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ d : ℕ in atTop, ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        let B := (2:ℝ)^(6*d)
        let D := (2:ℝ)^(8*d)/t^2
        let b := 1/(B*t^2)
        let ρ := (64*(1+4*A^2/s)+2)/(B*t^2)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E, ∀ M : ℕ, 0 < M → M ≤ slideSpan d →
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄ ⦃T : Set ℝ⦄, Route S 0 (u*k) x j →
            BestPath S (fee (linePath w) id 0) x j →
            turnNear S 0 (u*k) (δ/M*L*u) (linePath w) y m →
            BestPath T (fee (linePath w) id 0) y m →
            let X := returnOpt (linePath w) (B/t^2) b (A/t^4) (s/t^2) M x j y m
            let Y := returnAlt (linePath w) (B/t^2) b (A/t^4) (s/t^2) M x j y m
            let V := nearbyAlt (linePath w) D b ρ (A/t^4) (s/t^2) M x j y m
            ((longExceptions D (longSpan d) X x j).card:ℝ) +
              (longExceptions D (longSpan d) (Y ∪ V) y m).card ≤ ε*L*t := by
  obtain ⟨K,hK,h₁⟩ := stable_long_isolated_uniform hR hA hs (half_pos hε) (half_pos hq)
  obtain ⟨J,_,h₂⟩ := stable_wide_starts hR (half_pos hq)
  have hR' := zero_lt_one.trans_le hR
  filter_upwards [h₁,slideRange_span hK (half_pos (half_pos hε)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (J/(ε/2)),
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop
      (4*A/s)] with d hd hcost hJ ha
  obtain ⟨g,hg,hd⟩ := hd
  let δ := min g 1
  have hδ : 0 < δ := lt_min hg zero_lt_one
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hd,h₂,stable_large_scale.eventually_ge_atTop ((4*(d:ℝ)+1)^6*2^(4*d)),
    Ioo_mem_nhdsGT (show (0:ℝ) < (1/4)/R by positivity)] with u hd h₂ ht hu k hk hl hr
  intro L t S B D b ρ
  have hu₀ := hu.1
  have ht₀ : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hZ : 0 < slideTime d t := by unfold slideTime; positivity
  obtain ⟨E,hE,he⟩ := hd _ (slideRange_pos d) hcost k hk hl hr
  obtain ⟨F,hF,hf⟩ := h₂ k hk hl hr _ hZ (slideTime_le ht₀ ht)
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro w hw M hM hM' x y j m T hx hb hy ho X Y V
  have hM₀ : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hδ' : δ/M ≤ 1 := (div_le_self hδ.le hM₀).trans (min_le_right _ _)
  have htol : δ/M*L*u ≤ 1/4 := calc
    _ ≤ 1*R*u := by gcongr
    _ ≤ _ := by rw [one_mul]; exact ((lt_div_iff₀' hR').mp hu.2).le
  have hcost' := hf w (fun h => hw (Or.inr h)) _ (hM.trans_le hM') (hy.mono htol)
  have hruns := hcost'.trans (slideTime_cost ht₀ (half_pos hε) hJ)
  have hsub := nearbyAlt.cover hx hb hy.1 (show 0 < s/t^2 by positivity)
    (slideTime_ends ht₀ hs ha) (longSpan_le_slideSpan d) hM' (b:=b) (ρ:=ρ) Y
  have hcount := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hsub).trans (card_union_le _ _))
  rw [Nat.cast_add] at hcount
  have hδg : δ ≤ g := min_le_left _ _
  have hmain := he w (fun h => hw (Or.inl h)) M hM hx hb (hy.mono (by gcongr)) ho
  have hlast : ε/2*t ≤ ε/2*L*t :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (half_pos hε).le hl) ht₀.le
  refine (add_le_add le_rfl hcount).trans ?_
  rw [← add_assoc]
  exact (add_le_add hmain (hruns.trans hlast)).trans_eq (by ring)

end OracleCount.GridCone
