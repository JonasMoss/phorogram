module
public import GridCounts.GaussGrid
public import GridCounts.GaussRead
import Mathlib.Tactic

/-! # Natural grid coordinates for count moments

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3). The physical
window contains precisely the numbered sites in natural coordinates.
-/

open Real Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {l r T Λ x R : ℝ} {t : Fin (k+1) → Icc l r}

theorem WindowGrid.coord (h : WindowGrid T Λ x R t) (i : Fin (k+1)) :
    T*((t i).val-l) = i.val/Λ := by
  induction i using Fin.induction with
  | zero => simp [h.start]
  | succ j ih =>
    rw [Fin.val_castSucc] at ih
    rw [Fin.val_succ,Nat.cast_add,Nat.cast_one,add_div]
    linarith only [ih,h.step j]

theorem WindowGrid.width (h : WindowGrid T Λ x R t) : T*(r-l) = (k:ℝ)/Λ := by
  simpa only [h.stop,Fin.val_last] using h.coord (Fin.last k)

theorem WindowGrid.surj (h : WindowGrid T Λ x R t) {u : ℝ}
    (hu : u ∈ latticeSites 0 (1/Λ)) (hb : u ∈ Icc 0 (T*(r-l))) :
    ∃ i, T*((t i).val-l) = u := by
  obtain ⟨j,rfl⟩ := hu
  dsimp only at hb ⊢
  rw [h.width,zero_add,one_div,inv_mul_eq_div] at hb
  have h₁ : 0 ≤ (j:ℝ) := by simpa using (le_div_iff₀ h.mesh).mp hb.1
  have h₂ : (j:ℝ) ≤ k := (div_le_div_iff_of_pos_right h.mesh).mp hb.2
  have hj : 0 ≤ j := by exact_mod_cast h₁
  have hk : j ≤ (k:ℤ) := by exact_mod_cast h₂
  refine ⟨⟨j.toNat,by omega⟩,?_⟩
  rw [h.coord,zero_add,one_div,inv_mul_eq_div]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg hj

end OracleCount.GridCone
