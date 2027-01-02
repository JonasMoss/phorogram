module
public import GridCounts.StablePriceAttackSlope
import Mathlib.Tactic

/-! # Accounting for isolated endpoints on competing near optima

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Both the sliding route and the avoiding route may depend on the sample.
The avoiding route may also depend on the endpoint. Charge each failed
prediction to one ramp cell, all other endpoints to the slide bound.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc Ioo)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {r D d γ L h H P : ℝ}

theorem priceUnmatched.cover (hs : (S ∩ Icc 0 r).Finite) (hr : 0 < r)
    (hh : 0 < h) (hL : 0 < L) (hL' : L ≤ D) (hd : 3*h ≤ d) (hd' : 4*d ≤ D)
    (hH : 512*H ≤ D*d) (hp : 0 < P) (hD : D ≤ 1) (hD' : D ≤ (1/(P+1))^2) :
    ∃ v : ℕ → (ℝ → ℝ) → ℤ, (∀ i, Measurable (v i)) ∧
      ∀ {w : Path × Path} {x : ℕ → ℝ} {j : ℕ}, turnNear S 0 r γ (linePath w) x j →
        (∀ i ≤ j, ∀ l ≤ j, |linePath w (x i)-linePath w (x l)| ≤ P*|x i-x l|) →
        (priceUnmatched S r D γ h L w x j).card ≤
          (rampCells S r γ H d ⌊r/d⌋₊ (linePath w)).card +
          ((slideLabels 1).biUnion fun a => slideKnots S r D γ h L
            (fun i W => v i W+a) w x j).card := by
  choose v hv hex using fun i : ℕ =>
    exterior_secant_predict hs D d (i*h) (i*h+L) (priceCell d (i*h))
  refine ⟨v,hv,?_⟩
  intro w x j hx hsl
  let A := priceUnmatched S r D γ h L w x j
  let C := rampCells S r γ H d ⌊r/d⌋₊ (linePath w)
  let I := A.filter fun i => priceIndex d h x i ∈ C
  have hc : I.card ≤ C.card := by
    refine card_le_card_of_injOn (priceIndex d h x) (fun i hi => (mem_filter.mp hi).2) ?_
    exact (priceUnmatched.inj (w:=w) (γ:=γ) (L:=L) hx.1 hh hd hd').mono
      (fun i hi => (mem_filter.mp hi).1)
  rw [← card_filter_add_card_filter_not (s:=A) (fun i => priceIndex d h x i ∈ C)]
  refine Nat.add_le_add hc (card_le_card ?_)
  intro i hi
  obtain ⟨hi,hgood⟩ := mem_filter.mp hi
  obtain ⟨hl',hu'⟩ := priceUnmatched.inside hx.1 hi hh hd hd'
  obtain ⟨hi',hj,hl,hgap,hw,y,m,hy,hclear⟩ := mem_filter.mp hi
  let a := slideIndex h (x (i+1))
  let b : ℝ := a*h
  have h₀ : 3*h ≤ x (i+1) := by linarith only [hl,(hx.1.site (mem_range.mp hi').le).2.1]
  have hb : x (i+1)-3*h ≤ b ∧ b ≤ x (i+1) := slideIndex_interval hh h₀ le_rfl
  have ha (k) (hk : k ≤ m) : y k ∉ Ioo b (b+L) :=
    fun h => hclear k hk ⟨hb.1.trans_lt h.1,h.2.trans_le (by linarith only [hb.2])⟩
  obtain ⟨z,n,hz,he⟩ := hex a hr (lt_add_of_pos_right _ hL) hy ha
  have hD₀ := hL.trans_le hL'
  have hδ := hx.secant_predict hz (show i+1 < j from hj) (by linarith only [hh,hd])
    hD₀ hH hl' hu' hgood
  let s := edgeSlope (linePath w) (x (i+1)) (x (i+2))
  let t := v a (outsideTrace b (b+L) w)
  have hmem : ⌊8*s/D⌋ - t ∈ slideLabels 1 := by
    change secantCode D d (priceIndex d h x i) (linePath w) z n = t at he
    rw [he] at hδ
    exact hδ
  refine mem_biUnion.mpr ⟨_,hmem,mem_filter.mpr ⟨hi',hj,?_,?_⟩⟩
  · have hsp : |s| ≤ P := by
      have hw' := sub_pos.mpr (hx.1.inc (i+1) hj)
      unfold s
      rw [edgeSlope,abs_div,abs_of_pos hw',div_le_iff₀ hw']
      simpa only [abs_of_pos hw'] using hsl (i+2) hj (i+1) (Nat.le_of_succ_le hj)
    refine ⟨hl,hgap,hw,?_⟩
    change |slideDir D (t+(⌊8*s/D⌋-t))| * √L ≤ 1 ∧ s ∈ slideBand D (t+(⌊8*s/D⌋-t))
    rw [add_sub_cancel]
    exact ⟨slideDir_small hD₀ hL' hp hsp hD hD',slideBand_cover hD₀ s⟩
  exact ⟨x,y,j,m,i,hx,hy,hj,rfl,rfl,rfl,hclear⟩

end OracleCount.GridCone
