module
public import Penalised.FastCombUnit
import Mathlib.Tactic

/-! Bridge perturbations preserve the coarse path. A localized bridge also preserves all values outside its block. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CombFine
open Real Set CombUnit CombMesh CombSignal
open scoped Classical

variable {m q : ℕ} {d l r u : ℝ} {z : Fin m → ℝ}

structure Local (q : ℕ) (d l r : ℝ) (z : Fin m → ℝ) : Prop where
  bridge : Bridge q z
  support : ∀ i, z i ≠ 0 → ((i.val:ℝ)+1)*d ∈ Ioc l r

theorem sum_zero (h : Bridge q z) (g : ℕ → ℝ) :
    ∑ i : Fin m, g (i.val/q)*z i = 0 := by
  let group := fun i : Fin m => i.val/q
  have hm : ∀ i ∈ Finset.univ, group i ∈ Finset.range m :=
    fun i _ => Finset.mem_range.mpr ((Nat.div_le_self _ _).trans_lt i.isLt)
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have he : ∑ i : Fin m with group i = j, g j * z i = 0 := by
    rw [← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (h j)
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro i hi
  change g (group i) * z i = _
  rw [(Finset.mem_filter.mp hi).2]

theorem at_anchor (h : Bridge q z) (hd : 0 < d) (hq : 0 < q) (j : ℕ) :
    signal d z (base q d j) = 0 := by
  have he (i : Fin m) : ((i.val:ℝ)+1)*d ≤ base q d j ↔ i.val/q < j/q := by
    rw [base,mul_le_mul_iff_left₀ hd,← Nat.cast_add_one,Nat.cast_le,Nat.div_lt_iff_lt_mul hq]
    omega
  unfold signal
  refine mul_eq_zero_of_right _ (Eq.trans (Finset.sum_congr rfl ?_)
    (sum_zero h (fun k => if k < j/q then 1 else 0)))
  exact fun i _ => by simp [he,ite_mul]

theorem Local.outside (h : Local q d l r z) (hu : u ∉ Ioo l r) : signal d z u = 0 := by
  unfold signal
  apply mul_eq_zero_of_right
  by_cases hx : l < u
  · have hr : r ≤ u := le_of_not_gt (fun he => hu ⟨hx,he⟩)
    refine Eq.trans (Finset.sum_congr rfl ?_) (sum_zero h.bridge (fun _ => 1))
    intro i _
    by_cases h' : z i = 0
    · simp [h']
    simp [(h.support i h').2.trans hr]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with hi
  · exact Classical.byContradiction fun h' => hx ((h.support i h').1.trans_le hi)
  exact rfl

theorem linear (d u : ℝ) (a : ℝ) (z v : Fin m → ℝ) :
    signal d (z+a • v) u = signal d z u + a*signal d v u := by
  unfold signal
  rw [mul_left_comm a,← mul_add,Finset.mul_sum _ _ a,← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by split <;> simp

theorem sub (d u : ℝ) (z v : Fin m → ℝ) :
    signal d z u - signal d v u = signal d (z-v) u := by
  simpa [sub_eq_add_neg] using (linear d u (-1) z v).symm

end OracleCount.Penalised.Extreme.Fast.CombFine
