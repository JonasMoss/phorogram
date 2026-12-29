module
public import GridCounts.StableSlideSwap
public import GridCounts.StableSlideSite
public import GridCounts.StableSlideTriangle
import Mathlib.Tactic

/-! # Slope consistency for two slides reaching the same point

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Merge the two pieces at each proposed site. The quadratic energy
decreases and the increase in cubic cost is proportional to the
shorter width. This bounds the reduced costs used in the exchange.
-/

open Set
namespace OracleCount.GridCone

private theorem slide_merge_le {A B D : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hD : 0 < D) (ha : A ≤ D/4) (hb : B ≤ 4*D) (X Y : ℝ) :
    slideFee (A+B) (X+Y) ≤ slideFee A X + slideFee B Y + 10*D^2*A := by
  have he : (X+Y)^2/(A+B) ≤ X^2/A + Y^2/B := by
    field_simp
    linarith only [sq_nonneg (B*X-A*Y)]
  have hc : (A+B)*A*B ≤ (5*D)*A*(4*D) := by
    have h : A+B ≤ 5*D := by linarith only [ha,hb,hD]
    gcongr
  unfold slideFee
  linarith only [he,hc,show 0 < D^2*A by positivity]

variable {S : Set ℝ} {l r D γ z Y p q y v a b c d s t : ℝ} {W : ℝ → ℝ}

private theorem SlideSite.edge_le (h : SlideSite S l r D γ W p y a b s)
    (hs : (S ∩ Icc l r).Finite) (hl : l ∈ S) (hr : r ∈ S) (hD : 0 < D)
    (hp : p < z) (hγ : γ ≤ D^2*(z-p)) :
    edgeExcess S l (fee W id 0) a b ≤ 100*D^2*(z-a) := by
  have hb := hD.trans_le h.long
  have hm := slide_merge_le (sub_pos.mpr h.before) hb hD h.short h.upper (y-W a) (W b-y)
  rw [show p-a+(b-p) = b-a by ring,show y-W a+(W b-y) = W b-W a by ring,
    ← fee_slide W (h.before.trans (sub_pos.mp hb))] at hm
  have ht := segmentValue_triangle hs hl hr h.right (fee W id 0)
  have hc := h.cost
  simp only [slideValue] at hc
  unfold edgeExcess
  linarith only [ht,hc,hm,hγ,mul_pos (sq_pos_of_pos hD) (sub_pos.mpr h.before),
    mul_pos (sq_pos_of_pos hD) (sub_pos.mpr hp)]

private theorem SlideSite.close (h : SlideSite S l r D γ W p y a b s) (hD : 0 < D)
    (hp : p < z) (hp' : z-p ≤ D/4) (hy : |Y-y-(z-p)*s| ≤ D*(z-p)/8) :
    z-a ≤ D ∧ b-z ∈ Icc (D/2) (4*D) ∧
      |W a - (Y+s*(a-z))| ≤ D*(z-a) ∧ |W b - (Y+s*(b-z))| ≤ D*(z-a) := by
  refine ⟨by linarith only [h.short,hp',hD],⟨by linarith only [h.long,hp',hD],
    by linarith only [h.upper,hp]⟩,?_,?_⟩
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp h.turn,abs_le.mp hy,mul_pos hD (sub_pos.mpr hp)]
  rw [abs_le]
  constructor <;> linarith only [h.slope,abs_le.mp hy,mul_pos hD (sub_pos.mpr hp),
    mul_pos hD (sub_pos.mpr h.before)]

public theorem SlideSite.slope_le (hs : (S ∩ Icc l r).Finite) (hl : l ∈ S) (hr : r ∈ S)
    (hD : 0 < D) (h₁ : SlideSite S l r D γ W p y a b s) (h₂ : SlideSite S l r D γ W q v c d t)
    (hp : p < z) (hq : q < z) (hp' : z-p ≤ D/4) (hq' : z-q ≤ D/4)
    (hγ : γ ≤ D^2*(z-p)) (hγ' : γ ≤ D^2*(z-q))
    (hy : |Y-y-(z-p)*s| ≤ D*(z-p)/8) (hv : |Y-v-(z-q)*t| ≤ D*(z-q)/8) :
    |s-t| ≤ 100*D := by
  obtain ⟨hA,hB,ha,hb⟩ := h₁.close hD hp hp' hy
  obtain ⟨hC,hE,hc,hd⟩ := h₂.close hD hq hq' hv
  exact slide_swap hs hl hD h₁.left h₁.right h₂.left h₂.right (h₁.before.trans hp)
    (h₂.before.trans hq) hA hC hB hE ha hb hc hd (h₁.edge_le hs hl hr hD hp hγ)
    (h₂.edge_le hs hl hr hD hq hγ')

end OracleCount.GridCone
