module
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-! Periodic tents with a flat central band and linear tapers at the segment ends. See oracle/notes/response-tubes.md, Predicting the phase from coarse observations. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CombTent
open Real Set
open scoped Classical

variable {x y b w u v : ℝ}

def phase (w u : ℝ) := |u-w-(round (u-w):ℝ)|

def tent (x y b w u : ℝ) :=
  max 0 (min b (min (3*b-phase w u) (min (u-x-b) (y-u-b))))

theorem near (w u : ℝ) (a : ℤ) : phase w u ≤ |u-w-a| := round_le _ _

theorem shift (w u v : ℝ) : phase w v ≤ phase w u + |v-u| := by
  refine (near w v (round (u-w))).trans ?_
  rw [show v-w-(round (u-w):ℝ) = (u-w-(round (u-w):ℝ))+(v-u) by ring]
  exact abs_add_le (u-w-(round (u-w):ℝ)) (v-u)

theorem bounds (hb : 0 ≤ b) (x y w u : ℝ) : tent x y b w u ∈ Icc 0 b :=
  ⟨le_max_left ..,max_le hb (min_le_left ..)⟩

theorem active (h : tent x y b w u ≠ 0) :
    x+b < u ∧ u < y-b ∧ phase w u < 3*b := by
  have h' := lt_of_le_of_ne (show 0 ≤ tent x y b w u from le_max_left ..) (Ne.symm h)
  simp only [tent,lt_max_iff,lt_self_iff_false,false_or,lt_min_iff] at h'
  exact ⟨by linarith [h'.2.2.1],by linarith [h'.2.2.2],by linarith [h'.2.1]⟩

theorem peak (hb : 0 ≤ b) (hl : x+2*b ≤ u) (hr : u ≤ y-2*b)
    (hw : phase w u ≤ 2*b) : tent x y b w u = b := by
  apply le_antisymm (bounds hb _ _ _ _).2
  exact le_max_of_le_right (le_min le_rfl (le_min (by linarith) (le_min (by linarith) (by linarith))))

theorem one_side (x y b w u v : ℝ) :
    tent x y b w u - tent x y b w v ≤ |u-v| := by
  rw [sub_le_iff_le_add]
  refine max_le (add_nonneg (abs_nonneg _) (le_max_left ..)) ?_
  apply sub_le_iff_le_add'.mp
  apply le_max_of_le_right
  have hv := abs_le.mp (le_refl |u-v|)
  have hp := shift w u v
  rw [abs_sub_comm v u] at hp
  generalize ht : min b (min (3*b-phase w u) (min (u-x-b) (y-u-b))) = t
  have hh := le_of_eq ht.symm
  simp only [le_min_iff] at hh ⊢
  rcases hh with ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨by linarith [abs_nonneg (u-v)],by linarith,by linarith,by linarith⟩

theorem lip (x y b w u v : ℝ) : |tent x y b w u - tent x y b w v| ≤ |u-v| :=
  abs_sub_le_iff.mpr ⟨one_side ..,by rw [abs_sub_comm u v]; exact one_side ..⟩

end OracleCount.Penalised.Extreme.Fast.CombTent
