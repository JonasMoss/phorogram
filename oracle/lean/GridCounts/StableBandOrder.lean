module
public import GridCounts.StableBandBoth
public import GridCounts.StableOrderGap
import Mathlib.Tactic

/-! # Ordered runs with a prescribed height margin

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Remove starts whose next M edges meet a low site of either path. On each remaining run, vertical order at a small margin extends to the prescribed margin.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S : Set ℝ} {r h H : ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ} {j m : ℕ}

private theorem band_sign {σ a : ℝ} (hσ : |σ| = 1) (hp : 0 < σ*a)
    (ha : H < |a|) : H < σ*a := by
  rwa [← abs_of_pos hp,abs_mul,hσ,one_mul]

theorem Route.band_order_le (hx : Route S 0 r x j) (hy : Route S 0 r y m)
    (hh : 0 < h) (W : ℝ → ℝ) (H : ℝ) (M : ℕ) :
    (orderedKnots W h M x j y m).card ≤ (orderedKnots W H M x j y m).card +
      M*(2*((lowSites W H x j y m).card + (lowSites W H y m x j).card)) := by
  let B := hitBins (lowSites W H x j y m ∪ lowSites W H y m x j) x j
  let U := fun v : ℕ => B.image fun k => k-(v+1)
  refine le_trans (card_le_card (show orderedKnots W h M x j y m ⊆
    orderedKnots W H M x j y m ∪ (range M).biUnion U from ?_))
    ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  · intro i hi
    obtain ⟨hi,hij,σ,hσ,hr⟩ := mem_filter.mp hi
    by_contra he
    rw [mem_union,not_or] at he
    refine he.1 (mem_filter.mpr ⟨hi,hij,σ,hσ,?_⟩)
    intro v hv
    let k := i+v+1
    have hk : k < j := by unfold k; omega
    have hb : k ∉ B := fun h => he.2
      (mem_biUnion.mpr ⟨v,hv |> mem_range.mpr,mem_image.mpr ⟨k,h,by unfold k; omega⟩⟩)
    have hn (p : ℝ) (hl : x k ≤ p) (hr : p ≤ x (k+1)) :
        p ∉ lowSites W H x j y m ∪ lowSites W H y m x j :=
      fun h => hb (mem_filter.mpr ⟨mem_range.mpr hk,p,h,hl,hr⟩)
    have ha {a : ℕ} (ha : a ≤ j) (hl : x k ≤ x a) (hr : x a ≤ x (k+1))
        (h : aboveAt W h σ (x a) y m) : aboveAt W H σ (x a) y m := by
      obtain ⟨n,h₁,h₂,h₃,h₄⟩ := h
      exact ⟨n,h₁,h₂,h₃,band_sign hσ (hh.trans h₄) (lt_of_not_ge fun h' =>
        hn _ hl hr (mem_union_left _ (hx.lowSites_mem hy ha h₁ h₂ h₃ h')))⟩
    obtain ⟨h₁,h₂,h₃⟩ := hr v hv
    have hi' := (hx.inc k hk).le
    refine ⟨ha hk.le le_rfl hi' h₁,ha hk hi' le_rfl h₂,?_⟩
    intro n hn' hl hr'
    exact band_sign (by rwa [abs_neg]) (hh.trans (h₃ n hn' hl hr')) (lt_of_not_ge fun h' =>
      hn _ hl.le hr'.le (mem_union_right _ (hy.lowSites_mem hx hn' hk hl hr' h')))
  · refine card_biUnion_le.trans ?_
    refine (sum_le_sum (fun v (_ : v ∈ range M) => show (U v).card ≤ B.card from card_image_le)).trans ?_
    rw [sum_const,card_range,smul_eq_mul]
    exact Nat.mul_le_mul_left _ ((hx.hitBins_le _).trans (Nat.mul_le_mul_left _ (card_union_le _ _)))

theorem stable_band_order {R A ε q : ℝ} {M : ℕ} (hR : 1 ≤ R) (hA : 0 < A) (hM : 0 < M)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
      1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧
          orderControl k M u (δ*L*u) (A/t^4) (ε*L*t) E := by
  obtain ⟨c,hc,d,hd,h₁⟩ := stable_ordered hR hM (half_pos hε) (half_pos hq)
  obtain ⟨g,hg,h₂⟩ := stable_band_both hR hA (show 0 < ε/(8*M) by positivity) (half_pos hq)
  refine ⟨min d g,lt_min hd hg,?_⟩
  filter_upwards [h₁,h₂,self_mem_nhdsWithin] with u h₁ h₂ hu k hk hl hr
  change 0 < u at hu
  intro L t
  have ht : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  obtain ⟨E,hE,he⟩ := h₁ k hk hl hr
  obtain ⟨F,hF,hf⟩ := h₂ k hk hl hr
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp x y j m hx hb hy
  have hord := he p (fun h => hp (Or.inl h)) hx hb (hy.mono (by gcongr; exact min_le_left _ _))
  have hcount := hf p (fun h => hp (Or.inr h)) hx hb (hy.mono (by gcongr; exact min_le_right _ _))
  have hloss : ((lowSites (linePath p) (A/t^4) x j y m).card:ℝ) +
      (lowSites (linePath p) (A/t^4) y m x j).card ≤ ε/(8*M)*L*t := by
    linarith only [hcount,hx.lowSites_le hy.1 (linePath p) (A/t^4),
      hy.1.lowSites_le hx (linePath p) (A/t^4)]
  have h₃ := (Nat.cast_le (α:=ℝ)).mpr (hx.band_order_le hy.1
    (by positivity : 0 < c/t^4) (linePath p) (A/t^4) M)
  have h₄ := (Nat.cast_le (α:=ℝ)).mpr (hy.1.band_order_le hx
    (by positivity : 0 < c/t^4) (linePath p) (A/t^4) M)
  push_cast at h₃ h₄
  have h₅ := mul_le_mul_of_nonneg_left hloss (by positivity : (0:ℝ) ≤ 4*M)
  rw [show (4:ℝ)*M*(ε/(8*M)*L*t) = ε/2*L*t by field_simp; norm_num] at h₅
  linarith only [hord,h₃,h₄,h₅]

end OracleCount.GridCone
