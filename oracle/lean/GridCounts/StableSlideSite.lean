module
public import GridCounts.StableSlideCost
public import GridCounts.StableCrossCost
import Mathlib.Tactic

/-! # Moving a long bin to a later starting site

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Evaluate a proposed knot against fixed exterior prefix and suffix costs. A near tie rules out any second near tie in a forward cone, even when the turn at the first knot is zero.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def slideValue (S : Set ℝ) (l r : ℝ) (W : ℝ → ℝ) (a b p y : ℝ) :=
  let F := fee W id 0
  segmentValue S l a F + slideFee (p-a) (y-W a) + slideFee (b-p) (W b-y) +
    segmentValue S b r F - segmentValue S l r F

def slideFloor (S : Set ℝ) (l r γ : ℝ) (W : ℝ → ℝ) (p y : ℝ) : Prop :=
  ∀ a ∈ S ∩ Icc l r, ∀ b ∈ S ∩ Icc l r, a < p → p < b →
    -γ ≤ slideValue S l r W a b p y

/-- A near tie at (p,y), witnessed by sites a,b and outgoing slope s. -/
structure SlideSite (S : Set ℝ) (l r D γ : ℝ) (W : ℝ → ℝ) (p y a b s : ℝ) : Prop where
  left : a ∈ S ∩ Icc l r
  right : b ∈ S ∩ Icc l r
  before : a < p
  short : p-a ≤ D/4
  long : D ≤ b-p
  upper : b-p ≤ 4*D
  slope : W b-y = (b-p)*s
  turn : |y-W a-(p-a)*s| ≤ D*(p-a)
  cost : slideValue S l r W a b p y ≤ γ
  lower : slideFloor S l r γ W p y

variable {S : Set ℝ} {l r D γ p y a b s z Y : ℝ} {W : ℝ → ℝ}

theorem slideValue_move_gap (ha : a < p) (ha' : p-a + 3*D/4 ≤ b-p)
    (hb : D ≤ b-p) (hD : 0 < D) (hs : W b-y = (b-p)*s)
    (hpz : p < z) (hz : z-p ≤ D/4) (hY : |Y-y-(z-p)*s| ≤ D*(z-p)/8) :
    slideValue S l r W a b z Y + D^2*(z-p)/16 ≤ slideValue S l r W a b p y := by
  have h := slide_cost_of_error_gap (X := y-W a) (s := s)
    (sub_pos.mpr ha) hb hD ha' (sub_pos.mpr hpz) hz hY
  rw [show p-a+(z-p) = z-a by ring,
      show y-W a+(z-p)*s+(Y-y-(z-p)*s) = Y-W a by ring,
      show (b-p-(z-p))*s-(Y-y-(z-p)*s) = W b-Y by linarith only [hs],
      show b-p-(z-p) = b-z by ring,← hs] at h
  simp only [slideValue]
  linarith only [h]

theorem slideValue_move (ha : a < p) (ha' : p-a ≤ D/4)
    (hb : D ≤ b-p) (hD : 0 < D) (hs : W b-y = (b-p)*s)
    (hpz : p < z) (hz : z-p ≤ D/4) (hY : |Y-y-(z-p)*s| ≤ D*(z-p)/8) :
    slideValue S l r W a b z Y + D^2*(z-p)/16 ≤ slideValue S l r W a b p y :=
  slideValue_move_gap ha (by linarith only [ha',hb]) hb hD hs hpz hz hY

theorem SlideSite.exclude (h : SlideSite S l r D γ W p y a b s)
    (hD : 0 < D) (hpz : p < z) (hz : z-p ≤ D/4) (hγ : 32*γ < D^2*(z-p))
    (hY : |Y-y-(z-p)*s| ≤ D*(z-p)/8) : ¬ slideFloor S l r γ W z Y := by
  intro he
  have h₁ := he a h.left b h.right (h.before.trans hpz) (by linarith only [h.long,hz,hD])
  have h₂ := (slideValue_move h.before h.short h.long hD h.slope hpz hz hY).trans h.cost
  linarith only [h₁,h₂,hγ]

end OracleCount.GridCone
