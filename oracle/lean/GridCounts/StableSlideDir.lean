module
public import GridCounts.StableSlideSlope
import Mathlib.Tactic

/-! # Packing slides by their outgoing directions

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
When two translated heights agree, their possible slopes lie in a short interval. Within a fixed slope interval, a positive separation in time forces a cost improvement.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone


def slideDir (D : ℝ) (i : ℤ) : ℝ := i*D/8

def slideBand (D : ℝ) (i : ℤ) := {s : ℝ | |slideDir D i-s| ≤ D/8}

variable {S : Set ℝ} {l r D γ p q a b c d s t z Y : ℝ} {W : ℝ → ℝ} {i j : ℤ}

theorem measurableSet_slideBand (D : ℝ) (i : ℤ) : MeasurableSet (slideBand D i) :=
  measurableSet_le (by fun_prop) measurable_const

theorem slideBand_cover (hD : 0 < D) (s : ℝ) : s ∈ slideBand D ⌊8*s/D⌋ := by
  have hh := (le_div_iff₀ hD).mp (Int.floor_le (8*s/D))
  have ht := (div_lt_iff₀ hD).mp (Int.lt_floor_add_one (8*s/D))
  change |slideDir D ⌊8*s/D⌋-s| ≤ D/8
  exact abs_le.mpr (by unfold slideDir; constructor <;> linarith)

theorem slideBand.cone {y v : ℝ} (hs : s ∈ slideBand D i)
    (hp : p < z) (hy : v = y+(z-p)*slideDir D i) : |v-y-(z-p)*s| ≤ D*(z-p)/8 := by
  rw [hy,show y+(z-p)*slideDir D i-y-(z-p)*s = (z-p)*(slideDir D i-s) by ring,
    abs_mul,abs_of_pos (sub_pos.mpr hp)]
  exact (mul_le_mul_of_nonneg_left (show |slideDir D i-s| ≤ D/8 from hs)
    (sub_pos.mpr hp).le).trans_eq (by ring)

theorem slideDir_spread (hf : (S ∩ Icc l r).Finite) (hl : l ∈ S) (hr : r ∈ S)
    (hD : 0 < D) (hp : p < z) (hq : q < z) (hp' : z-p ≤ D/4) (hq' : z-q ≤ D/4)
    (hγ : γ ≤ D^2*(z-p)) (hγ' : γ ≤ D^2*(z-q))
    (h₁ : SlideSite S l r D γ W p (Y-(z-p)*slideDir D i) a b s) (hi : s ∈ slideBand D i)
    (h₂ : SlideSite S l r D γ W q (Y-(z-q)*slideDir D j) c d t) (hj : t ∈ slideBand D j) :
    |(i:ℝ)-j| ≤ 802 := by
  have h := SlideSite.slope_le (Y := Y) hf hl hr hD h₁ h₂ hp hq hp' hq' hγ hγ'
    (slideBand.cone hi hp (sub_add_cancel _ _).symm)
    (slideBand.cone hj hq (sub_add_cancel _ _).symm)
  change |slideDir D i-s| ≤ D/8 at hi
  change |slideDir D j-t| ≤ D/8 at hj
  have h₁ := abs_le.mp hi
  have h₂ := abs_le.mp hj
  unfold slideDir at h₁ h₂
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_right _ hD <;> linarith only [h₁,h₂,abs_le.mp h]

theorem slideDir_span (hD : 0 < D) (hp' : z-p ≤ D/4) (hpq : p < q)
    (hq : q < z) (h₁ : SlideSite S l r D γ W p (Y-(z-p)*slideDir D i) a b s)
    (hi : s ∈ slideBand D i) (h₂ : slideFloor S l r γ W q (Y-(z-q)*slideDir D i)) :
    D^2*(q-p) ≤ 32*γ := by
  by_contra! hγ
  exact h₁.exclude hD hpq (by linarith only [hp',hq]) hγ
    (slideBand.cone hi hpq (by ring)) h₂

end OracleCount.GridCone
