module

public import PseudoRegular.CountOverlap
import Mathlib.Tactic

noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open Finset

private theorem prefix_mul (a j x w : ℕ) :
    cellPrefix a j x * w = cellPrefix (a*w) j (x*w) := by
  have hm : Monotone (fun z : ℝ => z * w) := fun _ _ h =>
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg w)
  unfold cellPrefix
  rw [← Nat.mul_assoc j a w, ← Nat.sub_mul, Nat.cast_mul, Nat.cast_mul]
  exact hm.map_min

/-- The size of a block intersection is the difference of its two prefix lengths. -/
theorem grid_inter_card (w u i j : ℕ) :
    ((Ico (i*w) ((i+1)*w) ∩ Ico (j*u) ((j+1)*u)).card : ℝ) =
      cellPrefix u j ((i+1)*w) - cellPrefix u j (i*w) := by
  rw [Ico_inter_Ico, Nat.card_Ico, Nat.succ_mul, Nat.succ_mul]
  unfold cellPrefix
  rw [← Nat.cast_min, ← Nat.cast_min, ← Nat.cast_sub (by omega)]
  congr 1
  omega

/-- The normalized sum of squared intersection sizes is independent of the
common refinement. It is the trace of the product of the block projections. -/
theorem countOverlap_grid {a b w u : ℕ} (hb : 0 < b)
    (hw : 0 < w) (hu : 0 < u) (h : a*w = b*u) :
    countOverlap a b = ∑ j ∈ range b, ∑ i ∈ range a,
      ((Ico (i*w) ((i+1)*w) ∩ Ico (j*u) ((j+1)*u)).card : ℝ)^2 / (w*u:ℝ) := by
  unfold countOverlap
  simp_rw [sum_div]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  have hp (k : ℕ) : cellPrefix a j (k*b) * w = cellPrefix u j (k*w) * b := by
    rw [prefix_mul, prefix_mul, h, Nat.mul_comm b u, Nat.mul_right_comm k b w]
  have hs : (cellPrefix a j ((i+1)*b) - cellPrefix a j (i*b)) * w =
      (cellPrefix u j ((i+1)*w) - cellPrefix u j (i*w)) * b := by
    rw [sub_mul, hp, hp, sub_mul]
  have he : (a:ℝ)*w = b*u := by exact_mod_cast h
  rw [grid_inter_card, (eq_div_iff (by positivity : (w:ℝ) ≠ 0)).mpr hs,
    (eq_div_iff (by positivity : (w:ℝ) ≠ 0)).mpr he]
  field_simp

end OracleCount.PseudoRegular
