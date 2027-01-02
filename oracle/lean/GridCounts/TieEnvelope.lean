module
public import GridCounts.TieWinners
public import GridCounts.TieQuadratic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Length of the near tie for a split envelope

For oracle/notes/ratio-one-general.md, §5, Step 3a(c).
The two families come from the possible left and right neighbours
of the disputed site. The cost of avoiding that site is fixed.
-/

open MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- The length of the set where the sum of the two minima is within
twice the tolerance of a fixed value. Only a linear number of pairs
contributes to the bound. -/
theorem tie_envelope {L R : Finset ℝ} (hl : L.Nonempty) (hr : R.Nonempty)
    (A B C D E F : ℝ → ℝ) {d ε v : ℝ} {s : Set ℝ} (hd : 0 < d) (hε : 0 ≤ ε)
    (ha : ∀ i ∈ L, ∀ j ∈ R, 2/d ≤ A i + D j)
    (hs : ∀ z ∈ s, ∀ i ∈ L, ∀ j ∈ R,
      (∀ k ∈ L, A i*z^2 + B i*z + C i ≤ A k*z^2 + B k*z + C k) →
      (∀ k ∈ R, D j*z^2 + E j*z + F j ≤ D k*z^2 + E k*z + F k) →
      |(A i*z^2 + B i*z + C i) + (D j*z^2 + E j*z + F j) - v| ≤ 2*ε) :
    volume s ≤ ENNReal.ofReal (2*((L.card:ℝ)+R.card) * (4*√(ε*d))) := by
  obtain ⟨I,hcard,hm,hw⟩ := tie_winners hl hr A B C D E F
  refine (quadratic_tie_cover I (fun q => A q.1 + D q.2) (fun q => B q.1 + E q.2)
    (fun q => C q.1 + F q.2) (v := v) hd hε ?_ ?_).trans ?_
  · exact fun q hq => ha _ (hm q hq).1 _ (hm q hq).2
  · intro z hz
    obtain ⟨q,hq,h₁,h₂⟩ := hw z
    refine ⟨q,hq,?_⟩
    convert hs z hz _ (hm q hq).1 _ (hm q hq).2 h₁ h₂ using 3
    ring
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hcard) (by positivity))

end OracleCount.GridCone
