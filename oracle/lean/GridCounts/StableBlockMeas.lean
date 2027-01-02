module
public import GridCounts.StableEraseCover
import Mathlib.Tactic

/-! # Tests on optimal routes

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
On a finite window it suffices to index a path by its length and
the finite list of sites it uses. Tests may depend on the whole
observation but must ignore the unused tail of the path.
-/

open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r : ℝ} {x y : ℕ → ℝ} {j m : ℕ} {F : ℝ → ℝ → ℝ}

theorem uniqueFirst.route_eq (hf : uniqueFirst S F) (hx : Route S l r x j)
    (hy : Route S l r y m) (hbx : BestPath S F x j) (hby : BestPath S F y m) :
    j = m ∧ ∀ i ≤ j, x i = y i := by
  have he := hx.right.trans hy.right.symm
  have eq (i : ℕ) (hi : i ≤ j) : i ≤ m ∧ x i = y i := by
    induction i with
    | zero => exact ⟨Nat.zero_le _,hx.left.trans hy.left.symm⟩
    | succ i ih =>
      obtain ⟨him,hxy⟩ := ih (by omega)
      have him' : i < m := lt_of_le_of_ne him (by
        rintro rfl
        exact (hbx.mono hi le_rfl).ne (hxy.trans he.symm))
      refine ⟨him',?_⟩
      exact hf (hbx.restrict (show i ≤ j by omega) le_rfl) (hby.restrict him le_rfl)
        (by omega) (by omega) hxy (by
          simpa only [Nat.add_sub_of_le him, Nat.add_sub_of_le (show i ≤ j by omega)] using he)
  obtain ⟨hjm,h⟩ := eq j le_rfl
  exact ⟨hy.mono.injOn hjm (le_refl m) (h.symm.trans he),fun i hi => (eq i hi).2⟩

variable {Ω : Type*} [MeasurableSpace Ω] {W : Ω → ℝ → ℝ}

theorem measurableSet_optimal_route (hs : (S ∩ Icc l r).Finite)
    (hw : ∀ a ∈ S ∩ Icc l r, Measurable (fun ω => W ω a))
    (Q : Ω → (ℕ → ℝ) → ℕ → Prop)
    (hq : ∀ x j, Route S l r x j → MeasurableSet {ω | Q ω x j})
    (hcongr : ∀ x y j, Route S l r x j → Route S l r y j → (∀ i ≤ j, x i = y i) →
      ∀ ω, Q ω x j → Q ω y j) :
    MeasurableSet {ω | ∃ x j, Route S l r x j ∧ BestPath S (fee (W ω) id 0) x j ∧
      Q ω x j} := by
  have := hs.to_subtype
  let P (j : ℕ) (v : Fin (j+1) → ↥(S ∩ Icc l r)) (x : ℕ → ℝ) (m : ℕ) :=
    m = j ∧ ∀ i : Fin (j+1), x i = v i
  have he (ω : Ω) : (∃ x j, Route S l r x j ∧ BestPath S (fee (W ω) id 0) x j ∧
      Q ω x j) ↔ ∃ j v x, Route S l r x j ∧ P j v x j ∧
        BestPath S (fee (W ω) id 0) x j ∧ Q ω x j := by
    constructor
    · rintro ⟨x,j,hx,hb,h⟩
      exact ⟨j,fun i => ⟨x i,hx.site (Nat.le_of_lt_succ i.isLt)⟩,x,hx,
        ⟨rfl,fun _ => rfl⟩,hb,h⟩
    · rintro ⟨j,_,x,hx,_,hb,h⟩
      exact ⟨x,j,hx,hb,h⟩
  simp_rw [he]
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun j => ?_
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun v => ?_
  by_cases h : ∃ x, Route S l r x j ∧ P j v x j
  · obtain ⟨x,hx,hpx⟩ := h
    have hp (y) (hy : P j v y j) (i) (hi : i ≤ j) : x i = y i :=
      (hpx.2 ⟨i,Nat.lt_succ_of_le hi⟩).trans (hy.2 ⟨i,Nat.lt_succ_of_le hi⟩).symm
    have hm := measurable_optimal_edges hs hw (P j v) (Q := fun ω _ => ¬ Q ω x j)
      (fun _ _ => (hq x j hx).compl)
    refine hm.compl.congr ?_
    ext ω
    simp only [mem_compl_iff,mem_ofPred_eq]
    constructor
    · intro hn
      by_contra h
      apply hn
      intro y m hy hpy hb
      obtain rfl : m = j := hpy.1
      exact fun ht => h ⟨y,hy,hpy,hb,hcongr x y _ hx hy (hp y hpy) ω ht⟩
    · rintro ⟨y,hy,hpy,hb,ht⟩ hn
      exact hn hy hpy hb (hcongr y x _ hy hx (fun i hi => (hp y hpy i hi).symm) ω ht)
  · refine MeasurableSet.empty.congr ?_
    ext ω
    exact iff_of_false (notMem_empty _) (fun ⟨x,hx,hpx,_⟩ => h ⟨x,hx,hpx⟩)

end OracleCount.GridCone
