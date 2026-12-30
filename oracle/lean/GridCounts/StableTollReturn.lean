module
public import GridCounts.StableTollCriterion
import Mathlib.Tactic

/-! # Identifying the remaining obstruction on a signed prefix

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The least toll is the exact excess for forcing any one return, including
the original split site. A positive lower bound excludes all prefixes
within that tolerance, even in a tie.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r z b a H : ℝ} {P : Finset ℝ} {x y : ℕ → ℝ} {j k : ℕ}
  {F : ℝ → ℝ → ℝ}

theorem Route.pinToll_min (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (ha : UsesSite x j a) (hb : UsesSite x j b) (hab : a ≤ b) (F : ℝ → ℝ → ℝ) :
    IsLeast (routeCosts S l b (fun y k => UsesSite y k a) F)
      (segmentValue S l b F + pinToll S l a b F) := by
  obtain ⟨i,hi,rfl⟩ := ha
  obtain ⟨m,hm,rfl⟩ := hb
  have hl : l ∈ S := hx.left ▸ hx.mem _ (Nat.zero_le _)
  have hf := hs.subset (Set.inter_subset_inter_right _
    (Set.Icc_subset_Icc le_rfl (hx.site hm).2.2))
  have hs' : ∀ p ∈ ({x i} : Finset ℝ), p ∈ S ∩ Icc l (x m) := by
    intro p hp
    rw [mem_singleton.mp hp]
    exact ⟨hx.mem i hi,(hx.site hi).2.1,hab⟩
  have hp : viaSites {x i} = fun y k => UsesSite y k (x i) := by funext y k; simp [viaSites]
  have hn : pinNext {x i} (x m) (x i) = x m :=
    pinNext_last (A:=∅) (by simp) _
  simpa only [hp,sum_singleton,hn] using
    viaSites_min hl (hx.mem m hm) (hx.site hm).2.1 hf hs' F

def tollReturn (P : Finset ℝ) (x : ℕ → ℝ) (j : ℕ) (z b : ℝ) (y : ℕ → ℝ) (k : ℕ) :=
  UsesSite y k z ∨ ∃ a, UsesSite x j a ∧ a ≤ z ∧
    (∀ p ∈ P, p ≤ a ∨ b ≤ p) ∧ UsesSite y k a

theorem Route.tollFloor_min (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hz : UsesSite x j z) (hb : UsesSite x j b) (hzb : z ≤ b)
    (P : Finset ℝ) (F : ℝ → ℝ → ℝ) :
    IsLeast (routeCosts S l b (tollReturn P x j z b) F)
      (segmentValue S l b F + tollFloor S l P x j F z b) := by
  constructor
  · rcases (tollFloor_le (S:=S) (l:=l) (P:=P) (x:=x) (j:=j) (F:=F) (z:=z) (b:=b)).eq_or_lt
      with he|h
    · obtain ⟨y,k,hy,hp,hm⟩ := mem_routeCosts.mp (hx.pinToll_min hs hz hb hzb F).1
      rw [he]
      exact mem_routeCosts.mpr ⟨y,k,hy,.inl hp,hm⟩
    obtain ⟨a,ha,haz,hg,he⟩ := tollFloor_witness h
    obtain ⟨y,k,hy,hp,hm⟩ := mem_routeCosts.mp (hx.pinToll_min hs ha hb (haz.trans hzb) F).1
    rw [← he]
    exact mem_routeCosts.mpr ⟨y,k,hy,.inr ⟨a,ha,haz,hg,hp⟩,hm⟩
  · intro v hv
    obtain ⟨y,k,hy,hp,hm⟩ := mem_routeCosts.mp hv
    rcases hp with h|⟨a,ha,haz,hg,h⟩
    · exact (add_le_add le_rfl tollFloor_le).trans ((hx.pinToll_min hs hz hb hzb F).2
        (mem_routeCosts.mpr ⟨y,k,hy,h,hm⟩))
    exact (add_le_add le_rfl (tollFloor_le_return ha haz hg)).trans
      ((hx.pinToll_min hs ha hb (haz.trans hzb) F).2 (mem_routeCosts.mpr ⟨y,k,hy,h,hm⟩))

theorem Route.tollFloor_gt_iff (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hz : UsesSite x j z) (hb : UsesSite x j b) (hzb : z ≤ b) :
    H < tollFloor S l P x j F z b ↔
      ∀ y k, Route S l b y k → pathCost F y 0 k ≤ segmentValue S l b F + H →
        ¬ tollReturn P x j z b y k := by
  have hmin := hx.tollFloor_min hs hz hb hzb P F
  constructor
  · intro h y k hy he hp
    exact (not_le.mpr (add_lt_add_right h _))
      ((hmin.2 (mem_routeCosts.mpr ⟨y,k,hy,hp,rfl⟩)).trans he)
  · intro h
    obtain ⟨y,k,hy,hp,hm⟩ := mem_routeCosts.mp hmin.1
    exact lt_of_not_ge fun hle => h y k hy (hm.trans_le (add_le_add le_rfl hle)) hp

end OracleCount.GridCone
