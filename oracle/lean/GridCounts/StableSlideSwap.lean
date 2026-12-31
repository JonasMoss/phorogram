module
public import GridCounts.StableCrossCost
public import GridCounts.StableCrossExchange
import Mathlib.Tactic

/-! # Comparing two endpoint slides by exchanging tails

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Split the four chords at the fictitious point (z,Y). The costs of
the split pieces cancel in the exchange. A large slope difference
would then make both exchanged chords too cheap. The point z need
not be a site and Y need not equal the observed height there.
-/

open Set
namespace OracleCount.GridCone

private theorem slide_gain {D A B E x y : ℝ} (hD : 0 < D) (hA : 0 < A) (hA' : A ≤ D)
    (hB : 0 < B) (hE : E ∈ Icc (D/2) (4*D)) (hx : |x| ≤ 3*D) (hy : 30*D ≤ |y|) :
    100*D^2*A < splitGain A B |x| - splitGain A E |y| := by
  have hE' := (half_pos hD).trans_le hE.1
  have h₁ : A*B/(A+B) ≤ A := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg A]
  have h₂ : A/3 ≤ A*E/(A+E) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (show A ≤ 2*E by linarith only [hE.1,hA']) hA.le]
  have h₃ : (A+E)*A*E ≤ (5*D)*A*(4*D) := by
    have h : A+E ≤ 5*D := by linarith only [hA',hE.2]
    gcongr
    exact hE.2
  have h₄ : A*B/(A+B)*|x|^2 ≤ A*(3*D)^2 := by gcongr
  have h₅ : A/3*(30*D)^2 ≤ A*E/(A+E)*|y|^2 := by gcongr
  unfold splitGain
  linarith only [h₃,h₄,h₅,show 0 < D^2*A by positivity,show 0 < (A+B)*A*B by positivity]

private theorem slide_slopes {V : ℝ → ℝ} {a b z D Y s : ℝ} (hD : 0 < D) (haz : a < z)
    (hA : z-a ≤ D) (hB : D/2 ≤ b-z) (hz : V z = Y)
    (ha : |V a - (Y+s*(a-z))| ≤ D*(z-a)) (hb : |V b - (Y+s*(b-z))| ≤ D*(z-a)) :
    |edgeSlope V a z - s| ≤ D ∧ |edgeSlope V z b - s| ≤ 2*D := by
  have hw : D*(z-a) ≤ 2*D*(b-z) := by
    linarith only [mul_le_mul_of_nonneg_left hA hD.le,mul_le_mul_of_nonneg_left hB hD.le]
  have hb' := (half_pos hD).trans_le hB
  rw [edgeSlope,edgeSlope,hz,abs_le,abs_le]
  constructor
  · rw [le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ (sub_pos.mpr haz),
      div_le_iff₀ (sub_pos.mpr haz)]
    constructor <;> linarith only [abs_le.mp ha]
  rw [le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hb',div_le_iff₀ hb']
  constructor <;> linarith only [abs_le.mp hb,hw]

private theorem slide_change {V : ℝ → ℝ} {a b d z D s t : ℝ} (hD : 0 < D) (haz : a < z)
    (hA : z-a ≤ D) (hzb : z < b) (hE : d-z ∈ Icc (D/2) (4*D))
    (ha : |edgeSlope V a z - s| ≤ D) (hb : |edgeSlope V z b - s| ≤ 2*D)
    (hd : |edgeSlope V z d - t| ≤ 2*D) (hst : 100*D < |s-t|) :
    100*D^2*(z-a) < fee V id 0 a b - fee V id 0 z b - (fee V id 0 a d - fee V id 0 z d) := by
  have hx : |edgeTurn V a z b| ≤ 3*D := by
    unfold edgeTurn
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb]
  have hy : 30*D ≤ |edgeTurn V a z d| := by
    by_contra! h
    unfold edgeTurn at h
    apply hst.not_ge
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp ha,abs_le.mp hd,abs_lt.mp h,hD]
  have h := slide_gain hD (sub_pos.mpr haz) hA (sub_pos.mpr hzb) hE hx hy
  have hzd := sub_pos.mp ((half_pos hD).trans_le hE.1)
  rw [← fee_splitGain V haz hzb,← fee_splitGain V haz hzd] at h
  linarith only [h]

public theorem slide_swap {S : Set ℝ} {l r a b c d z D Y s t : ℝ} {W : ℝ → ℝ}
    (hs : (S ∩ Icc l r).Finite) (hl : l ∈ S) (hD : 0 < D)
    (ha : a ∈ S ∩ Icc l r) (hb : b ∈ S ∩ Icc l r)
    (hc : c ∈ S ∩ Icc l r) (hd : d ∈ S ∩ Icc l r)
    (haz : a < z) (hcz : c < z) (hA : z-a ≤ D) (hC : z-c ≤ D)
    (hB : b-z ∈ Icc (D/2) (4*D)) (hE : d-z ∈ Icc (D/2) (4*D))
    (hwa : |W a - (Y+s*(a-z))| ≤ D*(z-a)) (hwb : |W b - (Y+s*(b-z))| ≤ D*(z-a))
    (hwc : |W c - (Y+t*(c-z))| ≤ D*(z-c)) (hwd : |W d - (Y+t*(d-z))| ≤ D*(z-c))
    (hab : edgeExcess S l (fee W id 0) a b ≤ 100*D^2*(z-a))
    (hcd : edgeExcess S l (fee W id 0) c d ≤ 100*D^2*(z-c)) :
    |s-t| ≤ 100*D := by
  by_contra! hst
  have hzb := sub_pos.mp ((half_pos hD).trans_le hB.1)
  have hzd := sub_pos.mp ((half_pos hD).trans_le hE.1)
  let V := fun x => if x = z then Y else W x
  have hz : V z = Y := ite_eq_left rfl
  have hv {x : ℝ} (h : x ≠ z) : V x = W x := ite_eq_right h
  obtain ⟨h₁,h₂⟩ := slide_slopes hD haz hA hB.1 hz
    (by rwa [hv haz.ne]) (by rwa [hv hzb.ne'])
  obtain ⟨h₃,h₄⟩ := slide_slopes hD hcz hC hE.1 hz
    (by rwa [hv hcz.ne]) (by rwa [hv hzd.ne'])
  have hu := slide_change hD haz hA hzb hE h₁ h₂ h₄ hst
  have hw := slide_change hD hcz hC hzd hB h₃ h₄ h₂ (by rwa [abs_sub_comm])
  have he := edgeExcess_swap (F := fee W id 0) hs hl ha hc hb hd (haz.trans hzd) (hcz.trans hzb)
  have hf {x y : ℝ} (hx : x ≠ z) (hy : y ≠ z) : fee V id 0 x y = fee W id 0 x y := by
    simp only [fee,energy,hv hx,hv hy]
  rw [hf haz.ne hzb.ne',hf haz.ne hzd.ne'] at hu
  rw [hf hcz.ne hzd.ne',hf hcz.ne hzb.ne'] at hw
  linarith only [hu,hw,he,hab,hcd]

end OracleCount.GridCone
