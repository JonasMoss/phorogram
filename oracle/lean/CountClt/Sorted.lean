module

public import CountClt.Glue
public import AlmostSure.Bins
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-! # Events that depend on counts only

WIP: not checked after the last edits, and not imported by `CountClt`.

A Borel function of the configuration that has the same value for any two configurations with the
same counts in A is measurable for the field of these counts (`field_of_counts`). The proof uses
the sorted list of the points in A. Its j-th entry is at most t if and only if more than j points
of A are at most t. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open OracleCount.AlmostSure

variable {A S : Set ℝ} {t : ℝ} {w : Batch}

/-- The points in A. -/
def inside (A : Set ℝ) (w : Batch) : Batch := glue (fun _ : Unit => A) fun _ => w

theorem countIn_inside (A S : Set ℝ) (w : Batch) : countIn S (inside A w) = countIn (S ∩ A) w := by
  rw [inside, countIn_glue]; simp

theorem inside_size (A : Set ℝ) (w : Batch) : (inside A w).1 = countIn A w := by
  classical
  have h := countIn_inside A univ w
  rw [univ_inter, countIn_eq] at h
  simpa using h

/-- The points in A in increasing order. -/
def sorted (A : Set ℝ) (w : Batch) : Batch :=
  ⟨(inside A w).1, (inside A w).2 ∘ Tuple.sort (inside A w).2⟩

theorem countIn_sorted (A S : Set ℝ) (w : Batch) :
    countIn S (sorted A w) = countIn (S ∩ A) w := by
  classical
  rw [← countIn_inside]
  exact Equiv.sum_comp (Tuple.sort (inside A w).2)
    fun i => if (inside A w).2 i ∈ S then (1:ℕ) else 0

/-- The j-th point in A, or 0. -/
def nth (A : Set ℝ) (j : ℕ) (w : Batch) : ℝ :=
  if h : j < (sorted A w).1 then (sorted A w).2 ⟨j, h⟩ else 0

theorem nth_le {j : ℕ} (h : j < countIn A w) :
    nth A j w ≤ t ↔ j < countIn (Iic t ∩ A) w := by
  classical
  have hs : j < (sorted A w).1 := by rw [← inside_size] at h; exact h
  have h1 := Tuple.lt_card_le_iff_apply_le_of_monotone (f := (sorted A w).2) (a := t)
    (j := ⟨j, hs⟩) (Tuple.monotone_sort (inside A w).2)
  rw [nth, dite_eq_left hs, ← h1, ← countIn_sorted, countIn_eq]
  simp only [mem_Iic]

/-- The sorted list is a function of the counts. -/
theorem measurable_sorted (hA : MeasurableSet A) :
    @Measurable _ _ (countField A) _ (sorted A) := by
  let _ : MeasurableSpace Batch := countField A
  have hc : Measurable (countIn A) := countIn_field hA subset_rfl
  have h1 (j : ℕ) : Measurable (nth A j) := by
    refine measurable_of_Iic fun t => ?_
    have h : nth A j ⁻¹' Iic t = ({w | j < countIn A w} ∩ {w | j < countIn (Iic t ∩ A) w}) ∪
        ({w | j < countIn A w}ᶜ ∩ {_w | 0 ≤ t}) := by
      ext w
      simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
      by_cases h : j < countIn A w
      · simp [h, nth_le h]
      · have h2 : nth A j w = 0 := dite_eq_right (by
          change ¬ j < (inside A w).1; rwa [inside_size])
        simp [h, h2]
    rw [h]
    exact ((hc measurableSet_Ioi).inter (countIn_field (measurableSet_Iic.inter hA)
      inter_subset_right measurableSet_Ioi)).union
      ((hc measurableSet_Ioi).compl.inter (.const _))
  intro E hE
  have h : sorted A ⁻¹' E = ⋃ N : ℕ, {w | countIn A w = N} ∩
      (fun w => fun j : Fin N => nth A j w) ⁻¹' (draw N ⁻¹' E) := by
    ext w
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_eq_left']
    have h2 : sorted A w = draw (countIn A w) fun j => nth A j w := by
      have h3 : sorted A w = draw (sorted A w).1 fun j => nth A j w := by
        refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
        change _ = nth A j w
        rw [nth, dite_eq_left j.2]
      have h4 : (sorted A w).1 = countIn A w := inside_size A w
      rwa [h4] at h3
    rw [← h2]
  rw [h]
  exact .iUnion fun N => (hc (measurableSet_singleton N)).inter
    ((Measurable.of_eval fun j : Fin N => h1 j) ((measurable_draw N) hE))

/-- **A Borel function that depends on the counts in A only is measurable for their field.** -/
theorem field_of_counts {α : Type*} [MeasurableSpace α] (hA : MeasurableSet A) {Φ : Batch → α}
    (hΦ : Measurable Φ) (h : ∀ w w' : Batch,
      (∀ S, MeasurableSet S → S ⊆ A → countIn S w' = countIn S w) → Φ w' = Φ w) :
    Measurable[countField A] Φ := by
  have e : Φ = Φ ∘ sorted A := funext fun w => (h w (sorted A w) fun S _ hS => by
    rw [countIn_sorted, inter_eq_self_of_subset_left hS]).symm
  rw [e]
  exact @Measurable.comp _ _ _ (countField A) _ _ _ _ hΦ (measurable_sorted hA)

end OracleCount.CLT
