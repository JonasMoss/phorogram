module
public import HaarRisk.ShiftClass
import Mathlib.Tactic

/-! Cells of a shifted dyadic grid are nested or disjoint. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

/-- The cell [θ+k/2^j, θ+(k+1)/2^j) of the dyadic grid with origin θ. -/
def gridCell (θ : ℝ) (c : ℕ × ℤ) : Set ℝ := Ico (θ + c.2/2^c.1) (θ + (c.2+1)/2^c.1)

variable {θ x : ℝ} {j j' : ℕ} {k k' : ℤ}

theorem mem_gridCell : x ∈ gridCell θ (j,k) ↔ k ≤ (x-θ)*2^j ∧ (x-θ)*2^j < k+1 := by
  have h : (0:ℝ) < 2^j := by positivity
  unfold gridCell
  simp only [mem_Ico]
  rw [← le_sub_iff_add_le', ← sub_lt_iff_lt_add', div_le_iff₀ h, lt_div_iff₀ h]

theorem cell_dich (hj : j ≤ j') :
    gridCell θ (j',k') ⊆ gridCell θ (j,k) ∨ Disjoint (gridCell θ (j',k')) (gridCell θ (j,k)) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hj
  have hp : (0:ℤ) < 2^e := by positivity
  have hp' : (0:ℝ) < 2^e := by positivity
  by_cases h : k*2^e ≤ k' ∧ k' < (k+1)*2^e
  · left
    intro x hx
    rw [mem_gridCell, pow_add] at hx
    rw [mem_gridCell]
    have h1 : (k:ℝ)*2^e ≤ k' := by exact_mod_cast h.1
    have h2 : (k':ℝ)+1 ≤ (k+1)*2^e := by exact_mod_cast h.2
    constructor
    · refine le_of_mul_le_mul_right ?_ hp'; linarith
    · refine lt_of_mul_lt_mul_right ?_ hp'.le; linarith
  · right
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [mem_gridCell, pow_add] at hx
    rw [mem_gridCell] at hx'
    apply h
    have h1 := mul_le_mul_of_nonneg_right hx'.1 hp'.le
    have h2 := mul_lt_mul_of_pos_right hx'.2 hp'
    have h3 : (k:ℝ)*2^e < k'+1 := by linarith
    have h4 : (k':ℝ) < (k+1)*2^e := by linarith
    have h3' : k*2^e < k'+1 := by exact_mod_cast h3
    exact ⟨by omega, by exact_mod_cast h4⟩

/-- The two halves of a cell. -/
theorem cell_halves (θ : ℝ) (j : ℕ) (k : ℤ) :
    gridCell θ (j,k) = gridCell θ (j+1,2*k) ∪ gridCell θ (j+1,2*k+1) := by
  ext x
  simp only [mem_union, mem_gridCell, pow_succ]
  push_cast
  constructor
  · rintro ⟨h1,h2⟩
    rcases lt_or_ge ((x-θ)*(2^j*2)) (2*k+1) with h | h
    · exact .inl ⟨by linarith, h⟩
    · exact .inr ⟨h, by linarith⟩
  · rintro (⟨h1,h2⟩|⟨h1,h2⟩) <;> constructor <;> linarith

/-- A finer cell lies in one half of a coarser one, or misses it. -/
theorem cell_nest (hj : j' < j) : gridCell θ (j,k) ⊆ gridCell θ (j'+1,2*k') ∨
    gridCell θ (j,k) ⊆ gridCell θ (j'+1,2*k'+1) ∨
    Disjoint (gridCell θ (j,k)) (gridCell θ (j',k')) := by
  rcases cell_dich (θ := θ) (k' := k) (k := 2*k') (by omega : j'+1 ≤ j) with h | h
  · exact .inl h
  rcases cell_dich (θ := θ) (k' := k) (k := 2*k'+1) (by omega : j'+1 ≤ j) with h' | h'
  · exact .inr (.inl h')
  · right; right
    rw [cell_halves θ j' k', disjoint_union_right]
    exact ⟨h,h'⟩

/-- Every cell in the definition of `KeepOrDrop` is one of these, with these halves. -/
theorem ShiftCell.eq {l r : ℝ} (h : ShiftCell θ l r) : ∃ (j : ℕ) (k : ℤ),
    Ico l r = gridCell θ (j,k) ∧ Ico l ((l+r)/2) = gridCell θ (j+1,2*k) ∧
      Ico ((l+r)/2) r = gridCell θ (j+1,2*k+1) := by
  obtain ⟨j,k,rfl,rfl⟩ := h
  refine ⟨j,k,rfl,?_,?_⟩ <;> unfold gridCell <;> congr 1 <;> push_cast <;> field_simp <;> ring

theorem cell_shift (i : ℤ) : x + i ∈ gridCell θ (j,k) ↔ x ∈ gridCell θ (j,k-i*2^j) := by
  rw [mem_gridCell, mem_gridCell]
  push_cast
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem cell_nonempty (θ : ℝ) (c : ℕ × ℤ) : (gridCell θ c).Nonempty := by
  unfold gridCell
  rw [nonempty_Ico]
  gcongr
  linarith

end OracleCount.HaarRisk
