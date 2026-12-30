module
public import GridCounts.StableCellCount
import Mathlib.Tactic

/-! # Optimal starts near a large local excess of rival starts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Take one witness in each occupied cell having an excess. Its doubled
neighbourhood covers all starts needing payment in that cell, and each
rival start can pay in at most five consecutive cells.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def visitMultiplicity (Z z : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  (((range j).filter fun i => |x i-z| ≤ Z).card:ℝ)

def excessVisits (Z C : ℝ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range m).filter fun i => C*visitMultiplicity (2*Z) (y i) x j < visitMultiplicity (2*Z) (y i) y m

variable {S : Set ℝ} {L Z C : ℝ} {y : ℕ → ℝ} {m : ℕ}

private theorem visit_adjacent {z z' : ℝ} (hZ : 0 < Z) (hz : 0 ≤ z) (h : z-z' ≤ 2*Z) :
    ⌊z/Z⌋₊ ≤ ⌊z'/Z⌋₊+2 := by
  have h₁ := (le_div_iff₀ hZ).mp (Nat.floor_le (div_nonneg hz hZ.le))
  have h₂ := (div_lt_iff₀ hZ).mp (Nat.lt_floor_add_one (z'/Z))
  by_contra! hc
  have ha : (⌊z'/Z⌋₊:ℝ)+2+1 ≤ ⌊z/Z⌋₊ := by exact_mod_cast hc
  linarith only [h,h₁,h₂,mul_le_mul_of_nonneg_right ha hZ.le]

private theorem Route.visit_overlap {x : ℕ → ℝ} {j : ℕ}
    (hy : Route S 0 L y m) (hx : Route S 0 L x j) (hZ : 0 < Z)
    {I : Finset ℕ} {v : ℕ → ℕ} (hv : ∀ a ∈ I, v a < m)
    (he : ∀ a ∈ I, ⌊y (v a)/Z⌋₊ = a) :
    ∑ a ∈ I, visitMultiplicity (2*Z) (y (v a)) x j ≤ 5*(j:ℝ) := by
  have h (a : ℕ) : visitMultiplicity (2*Z) (y (v a)) x j =
      ∑ i ∈ range j, if |x i-y (v a)| ≤ 2*Z then (1:ℝ) else 0 := by
    simp only [visitMultiplicity,sum_boole]
  simp_rw [h]
  rw [sum_comm,show 5*(j:ℝ) = ∑ _i ∈ range j, (5:ℝ) by simp [mul_comm]]
  refine sum_le_sum fun i hi => ?_
  rw [sum_boole]
  let k := ⌊x i/Z⌋₊
  have hsub : (I.filter fun a => |x i-y (v a)| ≤ 2*Z) ⊆ Ico (k-2) (k+3) := by
    intro a ha
    obtain ⟨ha,hz⟩ := mem_filter.mp ha
    have h₁ := visit_adjacent hZ (hx.site (mem_range.mp hi).le).2.1 (abs_le.mp hz).2
    have h₂ := visit_adjacent hZ (hy.site (hv a ha).le).2.1 (show y (v a)-x i ≤ 2*Z by
      linarith only [(abs_le.mp hz).1])
    rw [he a ha] at h₁ h₂
    exact mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr h₁, Nat.lt_succ_of_le h₂⟩
  have hc : (Ico (k-2) (k+3)).card ≤ 5 := by rw [Nat.card_Ico]; omega
  exact_mod_cast (card_le_card hsub).trans hc

private theorem Route.visit_cell (hy : Route S 0 L y m) (hZ : 0 < Z) {a : ℕ}
    (k : ℕ) (hk : k < m) (heq : ⌊y k/Z⌋₊ = a) :
    (a:ℝ)*Z ≤ y k ∧ y k < ((a:ℝ)+1)*Z := by
  rw [← heq]
  exact ⟨(le_div_iff₀ hZ).mp (Nat.floor_le (div_nonneg (hy.site hk.le).2.1 hZ.le)),
    (div_lt_iff₀ hZ).mp (Nat.lt_floor_add_one _)⟩

theorem Route.visit_ratio (hy : Route S 0 L y m) (x : ℕ → ℝ) (j : ℕ)
    (hZ : 0 < Z) (hC : 0 < C) :
    ∃ U : Finset ℕ, (∀ i ∈ excessVisits Z C x j y m, ∀ s ≤ j, |y i-x s| ≤ Z → s ∈ U) ∧
      C*(U.card:ℝ) ≤ 5*(m:ℝ) + C := by
  let T := excessVisits Z C x j y m
  let I := T.image fun i => ⌊y i/Z⌋₊
  choose! v hv he using fun a (ha : a ∈ I) => mem_image.mp ha
  have hm (a : ℕ) (ha : a ∈ I) : v a < m := mem_range.mp (mem_filter.mp (hv a ha)).1
  let V (a : ℕ) := (range j).filter fun s => |x s-y (v a)| ≤ 2*Z
  refine ⟨insert j (I.biUnion V),?_,?_⟩
  · intro i hi s hs hsi
    rcases hs.eq_or_lt with rfl|hs
    · exact mem_insert_self _ _
    let a := ⌊y i/Z⌋₊
    have ha : a ∈ I := mem_image_of_mem _ hi
    obtain ⟨h₁,h₂⟩ := hy.visit_cell hZ (a:=a) i (mem_range.mp (mem_filter.mp hi).1) rfl
    obtain ⟨h₃,h₄⟩ := hy.visit_cell hZ (a:=a) (v a) (hm a ha) (he a ha)
    refine mem_insert_of_mem (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_range.mpr hs,?_⟩⟩)
    rw [abs_le] at hsi ⊢
    constructor <;> linarith
  have hc : ((insert j (I.biUnion V)).card:ℝ) ≤ ∑ a ∈ I, ((V a).card:ℝ) + 1 := by
    exact_mod_cast (card_insert_le j (I.biUnion V)).trans (Nat.add_le_add_right
      (card_biUnion_le (s:=I) (t:=V)) 1)
  refine (mul_le_mul_of_nonneg_left hc hC.le).trans ?_
  rw [mul_add,mul_one,mul_sum]
  refine add_le_add_left ?_ _
  exact (sum_le_sum (fun a ha => (mem_filter.mp (hv a ha)).2.le)).trans
    (hy.visit_overlap hy hZ hm he)

def scarceVisits (Z C : ℝ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range m).filter fun i => C*visitMultiplicity (2*Z) (y i) y m < visitMultiplicity (2*Z) (y i) x j

theorem Route.visit_reverse_ratio {x : ℕ → ℝ} {j : ℕ}
    (hy : Route S 0 L y m) (hx : Route S 0 L x j) (hZ : 0 < Z) (hC : 0 < C) :
    C*((scarceVisits Z C x j y m).card:ℝ) ≤ 5*(j:ℝ) := by
  let T := scarceVisits Z C x j y m
  let I := T.image fun i => ⌊y i/Z⌋₊
  choose! v hv he using fun a (ha : a ∈ I) => mem_image.mp ha
  have hm (a : ℕ) (ha : a ∈ I) : v a < m := mem_range.mp (mem_filter.mp (hv a ha)).1
  let V (a : ℕ) := (range m).filter fun s => |y s-y (v a)| ≤ 2*Z
  have hsub : T ⊆ I.biUnion V := by
    intro i hi
    let a := ⌊y i/Z⌋₊
    have ha : a ∈ I := mem_image_of_mem _ hi
    obtain ⟨h₁,h₂⟩ := hy.visit_cell hZ (a:=a) i (mem_range.mp (mem_filter.mp hi).1) rfl
    obtain ⟨h₃,h₄⟩ := hy.visit_cell hZ (a:=a) (v a) (hm a ha) (he a ha)
    refine mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨(mem_filter.mp hi).1,abs_le.mpr ?_⟩⟩
    constructor <;> linarith
  have hc : (T.card:ℝ) ≤ ∑ a ∈ I, ((V a).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_biUnion_le (s:=I) (t:=V))
  refine (mul_le_mul_of_nonneg_left hc hC.le).trans ?_
  rw [mul_sum]
  exact (sum_le_sum (fun a ha => (mem_filter.mp (hv a ha)).2.le)).trans
    (hy.visit_overlap hx hZ hm he)

end OracleCount.GridCone
