module
public import GridCounts.StableVisitProtect
public import GridCounts.StableVisitColorIdle
import Mathlib.Tactic

/-! # Restricting labels independently at one coloring

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A witness without a partner remains without a partner for every
coloring that protects its code and includes all its active marks.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {α : Type*} {k j m : ℕ} {D K J H κ u t ε b C : ℝ}
    {A : VisitChoice k j m α → (Fin k → ℝ) → Finset (Fin k) → Prop}
    {T : VisitChoice k j m α → VisitScheme k}

def visitGuard (u : ℝ) (a : VisitChoice k j m α) :=
  visitProtect u a.1 ∪ visitProtect u a.2.1

def visitActive (S : VisitScheme k) (P : Finset (Fin k)) := P.filter fun i => i ∈ S.sites

def visitColored (u : ℝ) (T : VisitChoice k j m α → VisitScheme k)
    (A : VisitChoice k j m α → (Fin k → ℝ) → Finset (Fin k) → Prop)
    (U : Set (Fin k)) (a : VisitChoice k j m α) (z : Fin k → ℝ) (P : Finset (Fin k)) :=
  A a z P ∧ (∀ i ∈ visitGuard u a, i ∉ U) ∧ (∀ i ∈ visitActive (T a) P, i ∈ U)

theorem visitGuard_card (hu : 0 < u) (a : VisitChoice k j m α) :
    (visitGuard u a).card ≤ j+m :=
  (card_union_le _ _).trans (Nat.add_le_add (visitProtect_card hu _) (visitProtect_card hu _))

theorem visitColored_measurable (T : VisitChoice k j m α → VisitScheme k)
    (h : ∀ a P, MeasurableSet {z | A a z P}) (u : ℝ) (U : Set (Fin k))
    (a : VisitChoice k j m α) (P : Finset (Fin k)) :
    MeasurableSet {z | visitColored u T A U a z P} :=
  (h a P).inter (MeasurableSet.const _)

theorem visitColored_unpaired {U : Set (Fin k)} {a : VisitChoice k j m α}
    {z : Fin k → ℝ} {P : Finset (Fin k)} (h : visitColored u T A U a z P)
    (hn : ∀ f R, A a ((T a).flipAt D f z) R → b ≤ ((visitMiss P R f).card:ℝ)) :
    z ∈ ((T a).restrict U).unpaired D b (visitColored u T A U a) := by
  refine ⟨P,h,?_⟩
  intro f R hr
  by_contra! hc
  have hh : ((T a).restrict U).partners D b z (((T a).restrict U).flipAt D f z) P R :=
    ⟨f,rfl,hc⟩
  obtain ⟨g,he,hg⟩ := hh.of_active (fun i hi hs => h.2.2 i (mem_filter.mpr ⟨hi,hs⟩))
    (fun i hi hs => hr.2.2 i (mem_filter.mpr ⟨hi,hs⟩))
  exact hg.not_ge (hn _ _ (he.symm ▸ hr.1))

end OracleCount.GridCone
