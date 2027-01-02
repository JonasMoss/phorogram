module
public import GridCounts.StableTollCover
public import GridCounts.StableTollPrefix
import Mathlib.Tactic

/-! # The cheapest earlier return before a prescribed site

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
For each toll, try every earlier reference vertex up to the preceding
coarse constraint. Keep the original toll as a fallback, even if there
is a coarse constraint strictly inside the toll interval.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def tollChoices (P : Finset ℝ) (x : ℕ → ℝ) (j : ℕ) (z b : ℝ) :=
  ((range (j+1)).image x).filter fun a => a ≤ z ∧ ∀ p ∈ P, p ≤ a ∨ b ≤ p

def tollFloor (S : Set ℝ) (l : ℝ) (P : Finset ℝ) (x : ℕ → ℝ) (j : ℕ)
    (F : ℝ → ℝ → ℝ) (z b : ℝ) :=
  (insert (pinToll S l z b F)
    ((tollChoices P x j z b).image (fun a => pinToll S l a b F))).min' (insert_nonempty _ _)

variable {S : Set ℝ} {l r a z b : ℝ} {P : Finset ℝ} {x : ℕ → ℝ} {j : ℕ}
  {F : ℝ → ℝ → ℝ}

theorem tollFloor_le : tollFloor S l P x j F z b ≤ pinToll S l z b F :=
  min'_le _ _ (mem_insert_self _ _)

theorem tollFloor_le_return (ha : UsesSite x j a) (haz : a ≤ z)
    (hg : ∀ p ∈ P, p ≤ a ∨ b ≤ p) :
    tollFloor S l P x j F z b ≤ pinToll S l a b F := by
  obtain ⟨i,hi,rfl⟩ := ha
  have hm : x i ∈ tollChoices P x j z b := mem_filter.mpr
    ⟨mem_image_of_mem x (mem_range.mpr (Nat.lt_succ_of_le hi)),haz,hg⟩
  exact min'_le _ _ (mem_insert_of_mem (mem_image_of_mem (fun s => pinToll S l s b F) hm))

theorem tollFloor_witness (h : tollFloor S l P x j F z b < pinToll S l z b F) :
    ∃ a, UsesSite x j a ∧ a ≤ z ∧ (∀ p ∈ P, p ≤ a ∨ b ≤ p) ∧
      pinToll S l a b F = tollFloor S l P x j F z b := by
  have hm : tollFloor S l P x j F z b ∈ insert (pinToll S l z b F)
      ((tollChoices P x j z b).image (fun a => pinToll S l a b F)) := min'_mem _ _
  obtain ⟨a,ha,he⟩ := mem_image.mp ((mem_insert.mp hm).resolve_left h.ne)
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h₁
  exact ⟨_,⟨i,Nat.le_of_lt_succ (mem_range.mp hi),rfl⟩,h₂,h₃,he⟩

def tollSaving (S : Set ℝ) (l : ℝ) (P : Finset ℝ) (x : ℕ → ℝ) (j : ℕ)
    (F : ℝ → ℝ → ℝ) (z : ℝ) :=
  pathCost F x 0 (Function.invFunOn x (Set.Iic j) z) - tollPrefix S l P F z

theorem Route.tollSaving_at (hx : Route S l r x j) {i : ℕ} (hi : i ≤ j) :
    tollSaving S l P x j F (x i) = pathCost F x 0 i - tollPrefix S l P F (x i) := by
  unfold tollSaving
  rw [hx.mono.injOn.leftInvOn_invFunOn (show i ∈ Set.Iic j from hi)]

theorem Route.tollSaving_mono (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hp : viaSites P x j) (F : ℝ → ℝ → ℝ) :
    MonotoneOn (tollSaving S l P x j F) {z | UsesSite x j z} := by
  rintro _ ⟨i,hi,rfl⟩ _ ⟨k,hk,rfl⟩ h
  rw [hx.tollSaving_at hi,hx.tollSaving_at hk]
  exact hx.tollPrefix_compare hs hp (le_of_not_gt fun hlt => h.not_gt (hx.mono hk hi hlt)) hk F

theorem Route.tollSaving_free (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hz : UsesSite x j z) (hb : UsesSite x j b) (hzb : z ≤ b) (F : ℝ → ℝ → ℝ) :
    pinToll S l z b F ≤ tollSaving S l ∅ x j F b - tollSaving S l ∅ x j F z := by
  obtain ⟨i,hi,rfl⟩ := hz
  obtain ⟨k,hk,rfl⟩ := hb
  have hik := le_of_not_gt fun hlt => hzb.not_gt (hx.mono hk hi hlt)
  have hm := hx.slide_segment_part hs hik hk (fun n _ hn => hx.mem n (hn.trans hk)) F
  rw [hx.tollSaving_at hi,hx.tollSaving_at hk,tollPrefix_empty,tollPrefix_empty]
  unfold pinToll
  linarith only [hm,pathCost_add F x (Nat.zero_le i) hik]

end OracleCount.GridCone
