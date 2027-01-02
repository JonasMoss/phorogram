module
public import Penalised.FastFlankTest
import Mathlib.Tactic

/-! Route each original coordinate once, with three groups per block and a discard group per coordinate. See oracle/notes/response-tubes.md, Dyadic rotation. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankRoute
open Real Set MeasureTheory RefreshPlan RefreshPilot RefreshBlind
open scoped Classical

variable {m : ℕ} {κ : Type}

abbrev Group (κ : Type) (m : ℕ) := (κ × Fin 3) ⊕ Fin m

structure Routing (m : ℕ) (κ : Type) where
  owner : Fin m → κ
  coarse : Set (Fin m)
  keep : Fin m → Set (Draw m)
  meas : ∀ i, MeasurableSet (keep i)
  later : ∀ i j, i ≤ j → Ignores (j,0) (keep i)
  original : ∀ i x y, (∀ j, j ≠ i → x (j,0) = y (j,0)) → (x ∈ keep i ↔ y ∈ keep i)
  outside : κ → Pilot m
  detail : ∀ i k, i ∈ (outside k).allowed ↔ owner i = k ∧ i ∉ coarse

variable (A : Routing m κ)

def allOf (U : Set (Fin m)) : Pilot m where
  allowed := U
  chosen _ := U
  sub _ := Subset.rfl
  meas _ := MeasurableSet.const _
  external _ _ _ := rfl

def reject (i : Fin m) : Pilot m where
  allowed := {i}
  chosen x := {j | j = i ∧ x ∉ A.keep i}
  sub _ _ h := h.1
  meas _ := (MeasurableSet.const _).inter (A.meas i).compl
  external x y h := by
    have he := A.original i x y fun j hj => h j 0 (Or.inl hj)
    ext
    exact and_congr_right fun _ => not_congr he

def pilot : Group κ m → Pilot m
  | .inl (k,a) => if a = 0 then allOf {i | A.owner i = k ∧ i ∈ A.coarse}
      else if a = 1 then allOf (A.outside k).allowed else A.outside k
  | .inr i => reject A i

def tag (x : Draw m) (i : Fin m) : Group κ m :=
  if i ∈ A.coarse then .inl (A.owner i,0)
  else if x ∈ A.keep i then
    if i ∈ (A.outside (A.owner i)).chosen x then .inl (A.owner i,2)
    else .inl (A.owner i,1)
  else .inr i


theorem measurable_tag (k : Group κ m) (i : Fin m) : MeasurableSet {x | tag A x i = k} := by
  let _ : MeasurableSpace (Group κ m) := ⊤
  have ht : Measurable fun x => tag A x i := by
    exact Measurable.ite (MeasurableSet.const _) measurable_const
      (Measurable.ite (A.meas i) (Measurable.ite ((A.outside (A.owner i)).meas i)
        measurable_const measurable_const) measurable_const)
  exact ht (t := {k}) (by trivial)

theorem covered (i : Fin m) (x : Draw m) : i ∈ (pilot A (tag A x i)).chosen x := by
  unfold tag
  split
  next h => exact ⟨rfl,h⟩
  next hn =>
    split
    · split
      next h => exact h
      next => exact (A.detail _ _).mpr ⟨rfl,hn⟩
    next h => exact ⟨rfl,h⟩

theorem before (k : Group κ m) (i : Fin m) (hi : i ∈ (pilot A k).allowed)
    (j : Fin m) (hj : j ∈ (pilot A k).allowed) (hij : i ≤ j) :
    Ignores (j,0) {x | tag A x i = k} := by
  intro x y h
  have he := A.later i j hij x y h
  rcases k with ⟨k,a⟩|k
  · by_cases ha : a = 0
    · subst a
      have hc : i ∈ A.coarse := hi.2
      simp [tag,hc]
    have eq : (pilot A (.inl (k,a))).allowed = (A.outside k).allowed := by
      simp only [pilot,ha,ite_false]
      split <;> rfl
    rw [eq] at hi hj
    have ho := ((A.detail _ _).mp hi).1
    have hv := (A.outside k).external x y (by
      intro u b hu
      apply h
      rintro h'
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
      exact (by decide : (0:Fin 3) ≠ 2) (hu.resolve_left (not_not.mpr hj)))
    simp only [mem_ofPred_eq,tag,ho,hv,he]
  simp only [mem_ofPred_eq,tag,he]
  split_ifs <;> simp

def plan : Plan m (Group κ m) where
  pilot := pilot A
  tag := tag A
  meas := measurable_tag A
  covers _ i x h := h ▸ covered A i x
  before := before A

end OracleCount.Penalised.Extreme.Fast.FlankRoute
