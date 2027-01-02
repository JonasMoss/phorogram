module

public import PseudoRegular.TimeGrid
import Mathlib.Tactic

open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval

def gridQuarter (j : Fin 4) : C(I, I) :=
  ⟨fun x => ⟨((j.val:ℝ) + x.val)/4, by
    have hj : (j.val:ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    exact ⟨by linarith [x.property.1, Nat.cast_nonneg (α := ℝ) j.val],
      by linarith [x.property.2]⟩⟩, by fun_prop⟩

theorem gridQuarter_cover (x : I) : ∃ j y, gridQuarter j y = x := by
  suffices ∃ j : Fin 4, 4*x.val - j.val ∈ I by
    obtain ⟨j,h⟩ := this
    refine ⟨j,⟨_,h⟩,Subtype.ext ?_⟩
    change ((j.val:ℝ) + (4*x.val - j.val))/4 = _
    ring
  rcases le_total (4*x.val) 1 with h1 | h1
  · refine ⟨0,?_⟩
    norm_num [unitInterval]
    constructor <;> linarith [x.property.1]
  rcases le_total (4*x.val) 2 with h2 | h2
  · refine ⟨1,?_⟩
    norm_num [unitInterval]
    constructor <;> linarith
  rcases le_total (4*x.val) 3 with h3 | h3
  · refine ⟨2,?_⟩
    norm_num [unitInterval]
    constructor <;> linarith
  refine ⟨3,?_⟩
  norm_num [unitInterval]
  constructor <;> linarith [x.property.2]

/-- Parameter intervals for the two times d and 2d, using normalized coordinates. -/
def twoGrid : TimeGrid I (Fin 4) 2 where
  q _ := ContinuousMap.id _
  child := gridQuarter
  cover := gridQuarter_cover
  offset j _ := (j.val:ℝ)/4
  proj j _ x := by
    change ((j.val:ℝ) + x.val)/4 = _
    exact add_div _ _ _
  bounds j _ := by
    have hj : (j.val:ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    exact ⟨by positivity, by linarith⟩
  lo := 0
  hi := 3
  ne := by decide
  left _ := by norm_num
  right _ := by norm_num
  card := by simp

theorem twoGrid_q (i : Fin 2) (u : I) : (twoGrid.q i u).val = u.val := rfl

def gridTimePair (i : Fin 4) : C(I × I, I) :=
  ⟨fun x => ⟨(x.1.val + i.val * x.2.val)/(1+i.val : ℝ), by
    have h0 := x.1.property.1
    have h1 := x.2.property.1
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    nlinarith [x.1.property.2, x.2.property.2, Nat.cast_nonneg (α := ℝ) i.val]⟩,
    by fun_prop⟩

/-- Parameter squares for the four times a + i d. Each coordinate uses
its own normalized time projection. -/
def fourGrid : TimeGrid (I × I) (Fin 4 × Fin 4) 4 where
  q := gridTimePair
  child j := ⟨fun x => (gridQuarter j.1 x.1, gridQuarter j.2 x.2), by fun_prop⟩
  cover x := by
    obtain ⟨j,u,h⟩ := gridQuarter_cover x.1
    obtain ⟨k,v,h'⟩ := gridQuarter_cover x.2
    exact ⟨(j,k),(u,v),Prod.ext h h'⟩
  offset j i := ((j.1.val:ℝ) + i.val * j.2.val)/(1+i.val : ℝ)/4
  proj j i x := by
    change (((j.1.val:ℝ) + x.1.val)/4 + i.val * (((j.2.val:ℝ) + x.2.val)/4)) /
      (1+i.val : ℝ) = _ + (x.1.val + i.val * x.2.val)/(1+i.val : ℝ)/4
    ring
  bounds j i := by
    have hj : (j.1.val:ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ j.1.isLt
    have hk : (j.2.val:ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ j.2.isLt
    refine ⟨by positivity,(div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 4)).mpr ?_⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) i.val]
  lo := (0,0)
  hi := (3,3)
  ne := by decide
  left _ := by simp
  right i := by
    norm_num
    field_simp
  card := by norm_num

theorem fourGrid_q (i : Fin 4) (u : I × I) :
    (fourGrid.q i u).val = (u.1.val + i.val * u.2.val) / (1+i.val : ℝ) := rfl

end OracleCount.PseudoRegular
