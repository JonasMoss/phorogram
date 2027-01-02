module
public import GridCounts.StableGroupMatch
public import GridCounts.StableFineSlides
public import GridCounts.StableFineSpan
import Mathlib.Tactic

/-! # Shared knots or large height differences between returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the short slide at the first knot of a group. For a rival without adjacent tiny bins the fine time margin absorbs the length of the run in the endpoint contact estimate.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_high_match {R A s ε q : ℝ} (hR : 1 ≤ R) (hA : 0 < A) (hs : 0 < s)
    (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        let D := (2:ℝ)^(8*(17*d))/t^2
        let F := (2:ℝ)^(8*(16*d))/t^2
        let b := 1/((2:ℝ)^(173*d)*t^2)
        let ρ := (64*(2+4*A^2/s)+2)/((2:ℝ)^(172*d)*t^2)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E, ∀ M : ℕ,
          0 < M → M ≤ slideSpan (17*d) →
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄ ⦃U : Set ℝ⦄, Route S 0 (u*k) x j →
            BestPath S (fee (linePath w) id 0) x j →
            turnNear S 0 (u*k) (1/2^(80*d)/M*L*u) (linePath w) y m →
            BestPath U (fee (linePath w) id 0) y m →
            (∀ i, i+2 ≤ m → b ≤ y (i+1)-y i ∨ b ≤ y (i+2)-y (i+1)) →
            ((highFailures (linePath w) D F b ρ (2^(2*d)/t^4) (A/t^4) (s/t^2)
              (longSpan (17*d)) M x j y m).card:ℝ) ≤ ε*L*t := by
  let C := 64*(2+4*A^2/s)+2
  have hC : 1 ≤ C := by
    unfold C
    linarith only [show 0 < 4*A^2/s by positivity]
  have hC' := zero_lt_one.trans_le hC
  obtain ⟨K,hK,h₁⟩ := stable_rim_rate hR (half_pos hq)
  have h₂ := group_match_of_slides hR hs (half_pos hε) (half_pos hq) (by decide : 80 ≤ 173)
    (fine_slides (G:=2+4*A^2/s) hR (by positivity) (by positivity))
  filter_upwards [fine_margin hC' hK (half_pos hε),h₂] with d h h₂
  obtain ⟨hh,hcnt⟩ := h
  filter_upwards [h₁ (by positivity) (by positivity) hh,h₂,self_mem_nhdsWithin]
    with u h₁ h₂ hu k hk hl hr
  change 0 < u at hu
  intro L t S D F b ρ
  have ht : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  obtain ⟨E,hE,he⟩ := h₁ hu k hk hl hr
  obtain ⟨F',hF,hf⟩ := h₂ k hk hl hr
  refine ⟨E ∪ F',(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro w hw M hM hM' x y j m U hx hb hy ho hgap
  have ha := he w (fun h => hw (Or.inl h)) hx hb
  have hg := hf w (fun h => hw (Or.inr h)) M hM hM' hx hb hy ho
    (Or.inr ⟨by rw [Nat.cast_one,one_mul],hgap⟩)
  rw [Nat.cast_one,one_mul] at hg
  rw [div_div] at ha
  have hbρ : b ≤ ρ := fine_interval hC ht d
  have hcount := (Nat.cast_le (α:=ℝ)).mpr
    (highFailures_count (W:=linePath w) (D:=D) (F:=F) (A:=A/t^4) (s:=s/t^2) (M:=M)
      (P:=longSpan (17*d)) (H:=2^(2*d)/t^4) hx hy.1 hbρ)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hcount
  have hv := (Nat.cast_le (α:=ℝ)).mpr (hx.rimKnots_le_all hu (linePath w) (hy:=hy.1)
    (s:=ρ) (H:=2^(2*d)/t^4))
  refine hcount.trans ((add_le_add hg ((mul_le_mul_of_nonneg_left (hv.trans ha)
    (by positivity)).trans ?_)).trans_eq (show ε/2*L*t + ε/2*L*t = ε*L*t by ring))
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcnt hL.le) ht.le

end OracleCount.GridCone
