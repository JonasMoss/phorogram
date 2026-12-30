module
public import GridCounts.StableRim
public import GridCounts.StableCrossExchange
import Mathlib.Tactic

/-! # Turning a short overlap into a lattice contact

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The distance to a chord is unchanged by an affine correction at the
three sites. Thus the original bin can be counted using the rim bound.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_rim_bin {W V : ℝ → ℝ} {u s D a b c e f : ℝ}
    (hu : 0 < u) (ha : a ∈ latticeSites 0 u) (hb : b ∈ latticeSites 0 u)
    (hc : c ∈ latticeSites 0 u) (hl : a < b) (hr : b < c) (hs : b-a ≤ s ∨ c-b ≤ s)
    (he : V a = W a - (e + f*a)) (hf : V b = W b - (e + f*b))
    (hg : V c = W c - (e + f*c))
    (ht : (b-a)*(c-b)/(b-a+(c-b))*|edgeTurn V a b c| ≤ 2*D^2) :
    rimContact u s (2*D^2) W a c := by
  have h₁ := lattice_sep 0 hu a ha b hb hl
  have h₂ := lattice_sep 0 hu b hb c hc hr
  refine ⟨b,⟨hb,by linarith only [h₁],by linarith only [h₂]⟩,hs,?_⟩
  have h₃ := sub_pos.mpr (hl.trans hr)
  have h : W b - splitChord W b a c = V b - splitChord V b a c := by
    unfold splitChord
    rw [he,hf,hg]
    field_simp
    ring
  rw [h,edgeTurn_chord V hl hr,abs_mul,abs_neg,abs_of_pos
    (div_pos (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hr)) h₃)]
  rwa [show b-a+(c-b) = c-a by ring] at ht

end OracleCount.GridCone
