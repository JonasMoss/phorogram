module
public import Patterns.TemplateProfile
public import Patterns.Third
import Mathlib.Tactic

/-! # Adding halving to two and three midpoint templates

Concrete instances of Proposition 11 in oracle/notes/split-patterns.md,
§8. The two decisions are evaluated in the Lean kernel.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Template.Example
open OracleCount.Patterns.Template.Tree Set

theorem two_fail : complete two = false := by decide +kernel
theorem three_pass : complete three = true := by decide +kernel

theorem missing_four : ¬ Occurs two both := by
  have ht : ∀ i, two i ≠ leaf := by decide +kernel
  rw [← state_nonempty ht,← Finset.ne_empty_iff_nonempty]
  exact not_not.mpr (by decide +kernel)

def mid := Third.half ()

def pair (i : Bool) : Pattern where
  k := 3
  p := if i then ![1/4,1/4,1/2] else ![1/2,1/4,1/4]
  two := by decide
  pos j := by cases i <;> fin_cases j <;> norm_num
  sum := by cases i <;> norm_num [Fin.sum_univ_succ]

def triple : Option Bool → Pattern
  | some i => pair i
  | none => ⟨4,fun _ => 1/4,by decide,by intro; norm_num,by norm_num⟩

@[instance_reducible] private def slots {k : ℕ} : (t : Tree k) → Fintype t.Slot
  | leaf => inferInstanceAs (Fintype Unit)
  | node c =>
    letI (j : Fin k) : Fintype (c j).Slot := slots (c j)
    inferInstanceAs (Fintype (Σ j, (c j).Slot))

@[instance_reducible] private def slotEq {k : ℕ} : (t : Tree k) → DecidableEq t.Slot
  | leaf => inferInstanceAs (DecidableEq Unit)
  | node c =>
    letI (j : Fin k) : DecidableEq (c j).Slot := slotEq (c j)
    inferInstanceAs (DecidableEq (Σ j, (c j).Slot))

attribute [local instance] slots slotEq

private theorem by_index {t : Tree 2} {Q : Pattern} (v : Fin Q.k → t.Slot)
    (inj : ∀ i j, v i = v j → i = j) (sur : ∀ i, ∃ j, v j = i)
    (he : ∀ j, slot mid t 0 1 (v j) = cell Q 0 1 j) :
    Represents mid t Q := by
  let e := Equiv.ofBijective v ⟨fun {_ _} h => inj _ _ h,sur⟩
  refine ⟨e.symm,fun i => ?_⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  exact (he j).trans (congrArg (cell Q 0 1) (e.symm_apply_apply j).symm)

private def left : Fin (pair true).k → (two true).Slot :=
  ![⟨0,⟨0,()⟩⟩,⟨0,⟨1,()⟩⟩,⟨1,()⟩]

private def right : Fin (pair false).k → (two false).Slot :=
  ![⟨0,()⟩,⟨1,⟨0,()⟩⟩,⟨1,⟨1,()⟩⟩]

private def quarters : Fin (triple none).k → both.Slot :=
  ![⟨0,⟨0,()⟩⟩,⟨0,⟨1,()⟩⟩,⟨1,⟨0,()⟩⟩,⟨1,⟨1,()⟩⟩]

private theorem pair_repr (i : Bool) : Represents mid (two i) (pair i) := by
  cases i
  · apply by_index right
    · decide +kernel
    · decide +kernel
    · change ∀ j : Fin 3, _
      intro j
      fin_cases j <;> dsimp [right,two,fork,half,slot,mid,Third.half,cell,pair,
        Pattern.knot,Pattern.cut] <;>
        simp only [Finset.sum_filter,Fin.sum_univ_succ,Fin.sum_univ_zero] <;> norm_num
  · apply by_index left
    · decide +kernel
    · decide +kernel
    · change ∀ j : Fin 3, _
      intro j
      fin_cases j <;> dsimp [left,two,fork,half,slot,mid,Third.half,cell,pair,
        Pattern.knot,Pattern.cut] <;>
        simp only [Finset.sum_filter,Fin.sum_univ_succ,Fin.sum_univ_zero] <;> norm_num

private theorem triple_repr (i : Option Bool) : Represents mid (three i) (triple i) := by
  cases i with
  | some j => exact pair_repr j
  | none =>
    apply by_index quarters
    · decide +kernel
    · decide +kernel
    · change ∀ j : Fin 4, _
      intro j
      fin_cases j <;> dsimp [quarters,both,fork,half,slot,mid,Third.half,cell,triple,
        Pattern.knot,Pattern.cut] <;>
        simp only [Finset.sum_filter,Fin.sum_univ_succ,Fin.sum_univ_zero] <;> norm_num

def withMid {ι : Type} (S : ι → Pattern) : Option ι → Pattern
  | none => mid
  | some i => S i

private theorem add_mid {ι : Type} (S : ι → Pattern) :
    range (withMid S) = insert mid (range S) := by
  ext x
  constructor
  · rintro ⟨_|i,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i,rfl⟩
  · rintro (rfl|⟨i,rfl⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some i,rfl⟩

theorem pair_gain :
    ∃ P Q, Profile pair P ∧ Profile (withMid pair) Q ∧
      ∃ d > (0:ℝ), ∀ t, Q t ≤ P t - d := by
  obtain ⟨P,Q,hP,hQ,_,gain⟩ := decision pair_repr (add_mid pair)
  exact ⟨P,Q,hP,hQ,gain.mp two_fail⟩

theorem triple_equal : ∃ P, Profile triple P ∧ Profile (withMid triple) P := by
  obtain ⟨P,Q,hP,hQ,eq,_⟩ := decision triple_repr (add_mid triple)
  rw [← eq.mp three_pass] at hQ
  exact ⟨P,hP,hQ⟩

#print axioms missing_four
#print axioms pair_gain
#print axioms triple_equal

end OracleCount.Patterns.Template.Example
