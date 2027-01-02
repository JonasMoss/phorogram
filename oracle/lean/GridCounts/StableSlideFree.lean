module
public import GridCounts.StableSlideSite
import Mathlib.Tactic

/-! # Excluding later slides with no upper bound on outgoing width

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The cost comparison for a slide along the outgoing slope only needs
lower bounds on the outgoing width and its increase over the incoming
width. The turn at the original site may have any size.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

structure FreeSlide (S : Set ℝ) (l r D γ : ℝ) (W : ℝ → ℝ) (p y a b s : ℝ) : Prop where
  left : a ∈ S ∩ Icc l r
  right : b ∈ S ∩ Icc l r
  before : a < p
  gap : p-a + 3*D/4 ≤ b-p
  long : D ≤ b-p
  slope : W b-y = (b-p)*s
  cost : slideValue S l r W a b p y ≤ γ
  lower : slideFloor S l r γ W p y

variable {S : Set ℝ} {l r D γ p y a b s z Y : ℝ} {W : ℝ → ℝ}

theorem SlideSite.freeSlide (h : SlideSite S l r D γ W p y a b s) :
    FreeSlide S l r D γ W p y a b s :=
  ⟨h.left,h.right,h.before,by linarith only [h.short,h.long],h.long,h.slope,h.cost,h.lower⟩

theorem FreeSlide.slideSite (h : FreeSlide S l r D γ W p y a b s)
    (short : p-a ≤ D/4) (upper : b-p ≤ 4*D) (turn : |y-W a-(p-a)*s| ≤ D*(p-a)) :
    SlideSite S l r D γ W p y a b s :=
  ⟨h.left,h.right,h.before,short,h.long,upper,h.slope,turn,h.cost,h.lower⟩

theorem FreeSlide.exclude (h : FreeSlide S l r D γ W p y a b s)
    (hD : 0 < D) (hpz : p < z) (hz : z-p ≤ D/4) (hγ : 32*γ < D^2*(z-p))
    (hY : |Y-y-(z-p)*s| ≤ D*(z-p)/8) : ¬ slideFloor S l r γ W z Y := by
  intro he
  have h₁ := he a h.left b h.right (h.before.trans hpz) (by linarith only [h.long,hz,hD])
  have h₂ := (slideValue_move_gap h.before h.gap h.long hD h.slope hpz hz hY).trans h.cost
  linarith only [h₁,h₂,hγ]

end OracleCount.GridCone
