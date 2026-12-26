module

public import TwoNormal.DecideTouch
public import TwoNormal.DecideNone
public import TwoNormal.DecideAlg
import Mathlib.Tactic

/-!
# The deviation from the chord of the data

`kdev X α β z` is the count at the knot `z` minus the chord of the data from `α` to `β`. It is `0`
at both ends (`kdev_left`, `kdev_right`), its changes are count errors up to the change of `flow`
and a tilt `κ` (`kdev_sub`), and at the left end of the zone it is `√m` times `tilt` (`tilt_sq`).
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace TwoNormal.Decide
open FreeCuts (Knot below upto)
open FreeCuts.Notch (Rel)
open TameBins.Gap (IsCore IsBest knots)
open TameBins.FlatPiece (core_iff dv at' num' smp)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {c α β x lo hi e : ℝ} {z z' : Knot}

/-- The count at a knot minus the chord of the data from `α` to `β`. -/
def kdev (X : Fin n → ℝ) (α β : ℝ) (z : Knot) : ℝ :=
  z.2 - (below X α + (z.1 - α) * num' α β X / (β - α))

/-- The tilt of the chord of the data against the constant density. -/
def kap (n : ℕ) (X : Fin n → ℝ) (c α β : ℝ) : ℝ := num' α β X / (β - α) - n * c

theorem lev_kdev (z z' : Knot) : lev n c z' - lev n c z =
    kdev X α β z' - kdev X α β z + kap n X c α β * (z'.1 - z.1) := by
  unfold lev kdev kap; ring

theorem kdev_sub (hf : Integrable f) (z z' : Knot) : kdev X α β z' - kdev X α β z =
    dv f n z z' + (flow f n c z'.1 - flow f n c z.1) - kap n X c α β * (z'.1 - z.1) := by
  have := lev_kdev (n := n) (c := c) (X := X) (α := α) (β := β) z z'
  rw [lev_sub hf] at this; linarith

theorem kdev_left : kdev X α β (at' X α) = 0 := by simp [kdev, at']

theorem kdev_right (h : α < β) : kdev X α β (at' X β) = 0 := by
  have e := TameBins.FlatPiece.num_eq h X
  have : (num' α β X : ℝ) + below X α = below X β := by exact_mod_cast e
  simp only [kdev, at']
  rw [mul_div_assoc, mul_div_cancel₀ _ (sub_pos.2 h).ne']
  linarith

/-- **Close to a place without observations**, `kdev` changes by a count error, the change of
`flow` and the tilt. -/
theorem kdev_close (hf : Integrable f) (hX : ∀ i, X i ≠ x) (hz : z ∈ knots D X) (hx : x ∈ D)
    (hE : TameBins.FlatPiece.Err f n D X lo hi e) (h1 : lo ≤ z.1) (h2 : z.1 ≤ hi) (h3 : lo ≤ x)
    (h4 : x ≤ hi) (he : 0 ≤ e) :
    |kdev X α β z - kdev X α β (at' X x)| ≤
      e + |flow f n c z.1 - flow f n c x| + |kap n X c α β| * |z.1 - x| := by
  have hA := TameBins.FlatPiece.at_mem (X := X) hx
  rcases lt_trichotomy z.1 x with h | h | h
  · have k := kdev_sub (c := c) (X := X) (α := α) (β := β) hf z (at' X x)
    have d := hE z hz _ hA h1 h h4
    simp only [at'] at k d ⊢
    rw [abs_sub_comm, k, abs_sub_comm z.1, abs_sub_comm (flow f n c z.1)]
    have := abs_sub (dv f n z (x, below X x) + (flow f n c x - flow f n c z.1))
      (kap n X c α β * (x - z.1))
    have := abs_add_le (dv f n z (x, below X x)) (flow f n c x - flow f n c z.1)
    rw [abs_mul] at *
    linarith
  · obtain ⟨-, k1, k2⟩ := hz
    have : z.2 = below X x := by
      rw [h] at k1 k2
      exact le_antisymm (k2.trans (TameBins.FlatPiece.upto_eq hX).le) k1
    have e2 : z = at' X x := Prod.ext h this
    rw [e2, sub_self, abs_zero]
    positivity
  · have k := kdev_sub (c := c) (X := X) (α := α) (β := β) hf (at' X x) z
    have d := hE _ hA z hz h3 h h2
    simp only [at'] at k d ⊢
    rw [k]
    have := abs_sub (dv f n (x, below X x) z + (flow f n c z.1 - flow f n c x))
      (kap n X c α β * (z.1 - x))
    have := abs_add_le (dv f n (x, below X x) z) (flow f n c z.1 - flow f n c x)
    rw [abs_mul] at *
    linarith

/-- The square of `tilt` is the square of `kdev` at the left end of the zone over `m`. -/
theorem tilt_sq (h : α < β) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (n' : ℕ) (p : ℝ)
    (hr : t = 1 / 2 - reach n' p) :
    tilt n' p (smp α β X) ^ 2 =
      kdev X α β (at' X (α + (β - α) * t)) ^ 2 / num' α β X := by
  have e := TameBins.FlatPiece.below_part h X ht
  have g := (sub_pos.2 h).ne'
  have : ((below (smp α β X) t : ℕ) : ℝ) = below X (α + (β - α) * t) - below X α := by
    have : ((below (smp α β X) t + below X α : ℕ) : ℝ) = below X (α + (β - α) * t) := by
      exact_mod_cast e
    push_cast at this; linarith
  rw [tilt, ← hr, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), this]
  simp only [kdev, at']
  congr 2
  field_simp
  ring

end TwoNormal.Decide
