module
public import GridCounts.StableVisitTransport
import Mathlib.Tactic

/-! # Exchanges between two chords with fixed endpoints

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose four grid indices outside the sites being exchanged. Their
heights determine both chords, so changing the interior heights
leaves the centers fixed. The two spans need only overlap at the
requested sites.
-/

open MeasureTheory
open Set (Icc)
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k P r i j m l h l' h' : ℕ} {p : Path × Path} {b D u K J H κ : ℝ}
  {x y : ℕ → ℝ} {S : Set (Fin k)} {a c d e : Fin k}

def visitAnchorChord (u : ℝ) (a c : Fin k) (w : Fin k → ℝ) (n : Fin k) :=
  w a + (u*(n.val+1:ℕ)-u*(a.val+1:ℕ))/(u*(c.val+1:ℕ)-u*(a.val+1:ℕ))*(w c-w a)

def visitAnchor (u : ℝ) (S : Set (Fin k)) (a c d e : Fin k)
    (ha : a ∉ S) (hc : c ∉ S) (hd : d ∉ S) (he : e ∉ S) : VisitScheme k where
  sites := S
  left := visitAnchorChord u a c
  right := visitAnchorChord u d e
  left_m := by unfold visitAnchorChord; fun_prop
  right_m := by unfold visitAnchorChord; fun_prop
  fixed := by
    intro v w hw
    constructor
    · funext n
      rw [visitAnchorChord,visitAnchorChord,hw a ha,hw c hc]
    funext n
    rw [visitAnchorChord,visitAnchorChord,hw d hd,hw e he]

theorem visitAnchorChord_center (p : Path × Path)
    (hx : visitSpan b P r i x j l h) (hl : x l = u*(a.val+1:ℕ)) (hh : x h = u*(c.val+1:ℕ))
    {n : Fin k} (hn : u*(n.val+1:ℕ) ∈ Icc (x l) (x h)) :
    visitCenter b P r (linePath p) x j i (u*(n.val+1:ℕ))
      (visitAnchorChord u a c (visitHeights (lineSteps k 0 u p)) n) := by
  refine ⟨l,h,hx,hn,?_⟩
  rw [hl,hh,splitChord,visitAnchorChord,visitHeights_steps,visitHeights_steps]
  ring

theorem visitAnchor_aligned (p : Path × Path)
    (ha : a ∉ S) (hc : c ∉ S) (hd : d ∉ S) (he : e ∉ S)
    (hx : visitSpan b P r i x j l h) (hy : visitSpan b P r i y m l' h')
    (hl : x l = u*(a.val+1:ℕ)) (hh : x h = u*(c.val+1:ℕ))
    (hl' : y l' = u*(d.val+1:ℕ)) (hh' : y h' = u*(e.val+1:ℕ))
    (hs : ∀ n ∈ S, u*(n.val+1:ℕ) ∈ Icc (x l) (x h) ∩ Icc (y l') (y h')) :
    let T := visitAnchor u S a c d e ha hc hd he
    let w := visitHeights (lineSteps k 0 u p)
    visitAligned u b P r (linePath p) x j y m i T.sites (T.left w) (T.right w) := by
  intro T w n hn
  exact ⟨visitAnchorChord_center p hx hl hh (hs n hn).1,
    visitAnchorChord_center p hy hl' hh' (hs n hn).2⟩

theorem visitReady.anchor_fits (hr : visitReady u b P r (linePath p) D K J H κ x j y m i)
    (ha : a ∉ S) (hc : c ∉ S) (hd : d ∉ S) (he : e ∉ S)
    (hx : visitSpan b P r i x j l h) (hy : visitSpan b P r i y m l' h')
    (hl : x l = u*(a.val+1:ℕ)) (hh : x h = u*(c.val+1:ℕ))
    (hl' : y l' = u*(d.val+1:ℕ)) (hh' : y h' = u*(e.val+1:ℕ))
    (hs : ∀ n ∈ S, u*(n.val+1:ℕ) ∈ Icc (x l) (x h) ∩ Icc (y l') (y h')) :
    (visitAnchor u S a c d e ha hc hd he).fits u D K J H κ (lineSteps k 0 u p) :=
  ⟨p,b,P,r,x,y,j,m,{i},J,rfl,by simp,fun d h => (Finset.mem_singleton.mp h).symm ▸ hr,
    (visitAnchor_aligned p ha hc hd he hx hy hl hh hl' hh' hs).many⟩

end OracleCount.GridCone
