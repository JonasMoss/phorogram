module
public import GridCounts.ConeLattice
import Mathlib.Tactic

/-! # Cuts inside a long bin on a translated grid

For oracle/notes/ratio-one-general.md, §2, long bins. A bin contained in
a steep interval can be cut near its midpoint. A bin crossing out of the
interval still contains three well separated grid points in the steep part.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem long_grid_right (a t : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ y ∈ latticeSites a h, t ≤ y ∧ y ≤ t+h := by
  let i := ⌈(t-a)/h⌉
  have hlo := (div_le_iff₀ hh).mp (Int.le_ceil ((t-a)/h))
  have hhi := (lt_div_iff₀ hh).mp (show (i:ℝ) - 1 < (t-a)/h by
    unfold i
    linarith [Int.ceil_lt_add_one ((t-a)/h)])
  refine ⟨a+h*i,⟨i,rfl⟩,?_,?_⟩
  · unfold i
    linarith
  · linarith

theorem long_grid_middle {a u v d h : ℝ} (hh : 0 < h) (hhd : h ≤ d) (hw : 4*d ≤ v-u) :
    ∃ y ∈ latticeSites a h, u+d ≤ y ∧ y+d ≤ v := by
  obtain ⟨y,hy,hl,hr⟩ := long_grid_right a ((u+v)/2) hh
  exact ⟨y,hy,by linarith,by linarith⟩

theorem long_grid_cuts {a l r u v d h : ℝ} (hh : 0 < h) (hhd : h ≤ d)
    (hul : u ≤ l) (hrv : r ≤ v) (hw : 8*d ≤ r-l) :
    ∃ x ∈ latticeSites a h, ∃ y ∈ latticeSites a h, ∃ z ∈ latticeSites a h,
      u+d ≤ x ∧ x+d ≤ y ∧ y+d ≤ z ∧ z+d ≤ v ∧ l ≤ x ∧ z ≤ r := by
  obtain ⟨x,hx,hxl,hxr⟩ := long_grid_right a (l+d) hh
  obtain ⟨y,hy,hyl,hyr⟩ := long_grid_right a (l+3*d) hh
  obtain ⟨z,hz,hzl,hzr⟩ := long_grid_right a (l+5*d) hh
  refine ⟨x,hx,y,hy,z,hz,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem long_grid_overlap {A B t u v ζ : ℝ} (hζ : 0 ≤ ζ)
    (ht : t ∈ Icc (A+ζ) (B-ζ)) (ht' : t ∈ Icc u v)
    (h : ¬ (A+ζ/2 ≤ u ∧ v ≤ B-ζ/2)) :
    ζ/2 ≤ min B v - max A u := by
  obtain ⟨hl,hr⟩ := ht
  obtain ⟨hu,hv⟩ := ht'
  rw [le_sub_iff_add_le',le_min_iff,← le_sub_iff_add_le,max_le_iff,← le_sub_iff_add_le,max_le_iff]
  rcases not_and_or.mp h with h|h <;> constructor <;> constructor <;> linarith

end OracleCount.GridCone
