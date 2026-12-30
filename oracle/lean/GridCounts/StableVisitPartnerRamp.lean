module
public import GridCounts.StableVisitRampHit
public import GridCounts.StableVisitPartnerShift
import Mathlib.Tactic

/-! # Testing every source hit against the partner's interpolant

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The centers are fixed by the partial exchange. Pay once for their
separation and once for the height change, including at missed marks.
-/

open Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k j : ℕ} {A : VisitLayout k} {u D K J H κ b : ℝ} {x : ℕ → ℝ}
    {p w : Path × Path} {P R : Finset (Fin k)} {n : Fin k}

theorem VisitScheme.fits.gap_le {S : VisitScheme k} {v : Fin k → ℝ}
    (h : S.fits u D K J H κ v) (hn : n ∈ S.sites) :
    |S.right (visitHeights v) n - S.left (visitHeights v) n| ≤ κ*√u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hr,ha⟩ := h
  obtain ⟨i,hi,hx,hy⟩ := ha n hn
  exact ((hr i hi).gap hx hy).2

private theorem partner_ramp {c e : ℝ}
    (hshift : |visitHeights (lineSteps k 0 u w) n -
      visitHeights (lineSteps k 0 u p) n| ≤ κ*√u)
    (hgap : |e - c| ≤ κ*√u)
    (hh : |visitHeights (lineSteps k 0 u p) n - c| ≤ 2*D^2)
    (hr : |rampHeight (linePath w) x j (visitTime u n) - linePath w 0 - e| ≤ 2*D^2) :
    |rampHeight (linePath w) x j (visitTime u n) - linePath w (visitTime u n)| ≤
      4*D^2+2*κ*√u := by
  rw [visitHeights_steps k u w] at hshift
  unfold visitTime at *
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hshift,abs_le.mp hgap,abs_le.mp hh,abs_le.mp hr]

theorem VisitLayout.partner_ramp_left
    (hp : (A.scheme u).partners D b (lineSteps k 0 u p) (lineSteps k 0 u w) P R)
    (hf : (A.scheme u).fits u D K J H κ (lineSteps k 0 u p))
    (hκ : 0 < κ) (hn : n ∈ A.sites u)
    (hh : |visitHeights (lineSteps k 0 u p) n -
      A.center u A.a A.c (visitHeights (lineSteps k 0 u p)) n| ≤ 2*D^2)
    (hr : |rampHeight (linePath w) x j (visitTime u n) - linePath w 0 -
      A.center u A.d A.e (visitHeights (lineSteps k 0 u w)) n| ≤ 2*D^2) :
    |rampHeight (linePath w) x j (visitTime u n) - linePath w (visitTime u n)| ≤
      4*D^2+2*κ*√u := by
  refine partner_ramp (hp.shift_height hf hκ n) ?_ hh hr
  have he := ((A.scheme u).fixed _ _ (hp.data hf).1).2
  simp only [scheme] at he
  rw [← he]
  exact hf.gap_le hn

theorem VisitLayout.partner_ramp_right
    (hp : (A.scheme u).partners D b (lineSteps k 0 u p) (lineSteps k 0 u w) P R)
    (hf : (A.scheme u).fits u D K J H κ (lineSteps k 0 u p))
    (hκ : 0 < κ) (hn : n ∈ A.sites u)
    (hh : |visitHeights (lineSteps k 0 u p) n -
      A.center u A.d A.e (visitHeights (lineSteps k 0 u p)) n| ≤ 2*D^2)
    (hr : |rampHeight (linePath w) x j (visitTime u n) - linePath w 0 -
      A.center u A.a A.c (visitHeights (lineSteps k 0 u w)) n| ≤ 2*D^2) :
    |rampHeight (linePath w) x j (visitTime u n) - linePath w (visitTime u n)| ≤
      4*D^2+2*κ*√u := by
  refine partner_ramp (hp.shift_height hf hκ n) ?_ hh hr
  have he := ((A.scheme u).fixed _ _ (hp.data hf).1).1
  simp only [scheme] at he
  rw [← he,abs_sub_comm]
  exact hf.gap_le hn

end OracleCount.GridCone
