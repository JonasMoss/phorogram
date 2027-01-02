module
public import GridCounts.StableCrossCost
public import GridCounts.StableCrossBound
public import GridCounts.StableSite
import Mathlib.Tactic

/-! # Charging a crossing to the two edges

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. The signed distances from the two chords have the same
sign precisely when their linear interpolants intersect. The
combined reduced cost bounds both splits and the exchange.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r a b c d : ℝ} {W : ℝ → ℝ}

/-- An optimal route has zero reduced cost on every edge. -/
theorem Route.edgeExcess_zero {F : ℝ → ℝ → ℝ} {x : ℕ → ℝ} {j i : ℕ}
    (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite) (hb : BestPath S F x j) (hi : i < j) :
    edgeExcess S l F (x i) (x (i+1)) = 0 := by
  have h₀ := edgeExcess_nonneg hs (hx.left ▸ hx.mem 0 (Nat.zero_le _))
    (hx.site hi.le) (hx.site hi) (hx.inc i hi) F
  have he := hx.edgeExcess_bound hs F (I := {i}) (by simpa using hi)
  rw [Finset.sum_singleton] at he
  have hm := hx.minimum (P := fun _ _ => True) trivial hs F
  obtain ⟨y,m,hy,_,heq⟩ := mem_routeCosts.mp hm.1
  have hh := hb.best y m (hy.left.trans hx.left.symm) (hy.right.trans hx.right.symm) hy.mem hy.inc
  rw [heq] at hh
  exact le_antisymm (he.trans (sub_nonpos.mpr hh)) h₀

theorem edgeTurn_chord (W : ℝ → ℝ) (hab : a < b) (hbc : b < c) :
    W b - splitChord W b a c = -((b-a)*(c-b)/(c-a))*edgeTurn W a b c := by
  have ha := sub_pos.mpr hab
  have hb := sub_pos.mpr hbc
  have hc := sub_pos.mpr (hab.trans hbc)
  unfold splitChord edgeTurn edgeSlope
  field_simp
  ring

theorem edgeTurn_cross (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hcross : 0 ≤ (W b - splitChord W b a c)*(W c - splitChord W c b d)) :
    0 ≤ edgeTurn W a b c * edgeTurn W b c d := by
  rw [edgeTurn_chord W hab hbc,edgeTurn_chord W hbc hcd,mul_mul_mul_comm,neg_mul_neg] at hcross
  exact nonneg_of_mul_nonneg_right hcross (mul_pos
    (div_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hbc)) (sub_pos.mpr (hab.trans hbc)))
    (div_pos (mul_pos (sub_pos.mpr hbc) (sub_pos.mpr hcd)) (sub_pos.mpr (hbc.trans hcd))))

theorem edgeExcess_split (hs : (S ∩ Icc l r).Finite) (hl : l ∈ S)
    (ha : a ∈ S ∩ Icc l r) (hb : b ∈ S ∩ Icc l r) (hc : c ∈ S ∩ Icc l r)
    (hab : a < b) (hbc : b < c) (W : ℝ → ℝ) :
    splitGain (b-a) (c-b) |edgeTurn W a b c| ≤ edgeExcess S l (fee W id 0) a c := by
  rw [← fee_splitGain W hab hbc]
  have hu := edgeExcess_nonneg hs hl ha hb hab (fee W id 0)
  have hv := edgeExcess_nonneg hs hl hb hc hbc (fee W id 0)
  unfold edgeExcess at *
  linarith only [hu,hv]

theorem edgeExcess_swap {F : ℝ → ℝ → ℝ} (hs : (S ∩ Icc l r).Finite) (hl : l ∈ S)
    (ha : a ∈ S ∩ Icc l r) (hb : b ∈ S ∩ Icc l r)
    (hc : c ∈ S ∩ Icc l r) (hd : d ∈ S ∩ Icc l r) (had : a < d) (hbc : b < c) :
    F a c + F b d - F a d - F b c ≤ edgeExcess S l F a c + edgeExcess S l F b d := by
  have hu := edgeExcess_nonneg hs hl ha hd had F
  have hv := edgeExcess_nonneg hs hl hb hc hbc F
  unfold edgeExcess at *
  linarith only [hu,hv]

theorem edgeExcess_cross (hs : (S ∩ Icc l r).Finite) (hl : l ∈ S)
    (ha : a ∈ S ∩ Icc l r) (hb : b ∈ S ∩ Icc l r)
    (hc : c ∈ S ∩ Icc l r) (hd : d ∈ S ∩ Icc l r)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hcross : 0 ≤ (W b - splitChord W b a c)*(W c - splitChord W c b d)) :
    crossGain (b-a) (c-b) (d-c) |edgeTurn W a b c| |edgeTurn W b c d| ≤
      edgeExcess S l (fee W id 0) a c + edgeExcess S l (fee W id 0) b d := by
  have he : crossGain (b-a) (c-b) (d-c) |edgeTurn W a b c| |edgeTurn W b c d| =
      crossGain (b-a) (c-b) (d-c) (edgeTurn W a b c) (edgeTurn W b c d) := by
    unfold crossGain
    rw [sq_abs,sq_abs,mul_assoc 2,← abs_mul,abs_of_nonneg (edgeTurn_cross hab hbc hcd hcross),
      mul_assoc 2]
  rw [he,← fee_crossGain W hab hbc hcd]
  exact edgeExcess_swap hs hl ha hb hc hd (hab.trans (hbc.trans hcd)) hbc

end OracleCount.GridCone
