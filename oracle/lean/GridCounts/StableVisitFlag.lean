module
public import GridCounts.StableVisitRealizedWindow
import Mathlib.Tactic

/-! # The layout needs flags on only one path

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Read the selected blocks from the first list. Both codes protect all
their knots, including any auxiliary knots used to control the skips.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k l r j m P i : ℕ} {u D K L : ℝ} {x y : ℕ → ℝ} {I : Finset ℕ}
    {f : Fin l → Fin k} {g : Fin r → Fin k}

/-- Only the first code needs to say which blocks to use. -/
abbrev VisitFlag (k l r : ℕ) := VisitChoice k l r (Finset (Fin l))

def visitFlagBlock (u D : ℝ) (f : Fin l → Fin k) (n : Fin l) :=
  visitBlock D 1 0 (decodeWidth u f (n.val+1))

def visitFlagSet (u D : ℝ) (a : VisitFlag k l r) :=
  a.2.2.image (visitFlagBlock u D a.1)

def visitFlagGuards (u D : ℝ) (f : Fin l → Fin k) (i : ℕ) :=
  visitBlockGuard u D 1 0 (visitProtect u f) i

theorem visit_flag_set (g : Fin r → Fin k)
    (hf : ∀ i ∈ I, (visitFlagGuards u D f i).Nonempty) :
    ∃ F : Finset (Fin l), visitFlagSet u D (f,g,F) = I := by
  refine ⟨univ.filter fun n => visitFlagBlock u D f n ∈ I,?_⟩
  change (univ.filter _).image (visitFlagBlock u D f) = I
  ext i
  constructor
  · intro hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hn).2
  intro hi
  obtain ⟨w,hw⟩ := hf i hi
  obtain ⟨hh,he⟩ := mem_filter.mp hw
  obtain ⟨n,hn,h⟩ := (mem_filter.mp hh).2
  have hn' : visitFlagBlock u D f ⟨n,hn⟩ = i := by
    change visitBlock D 1 0 (decodeWidth u f (n+1)) = i
    rw [h]
    exact he
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hn'.symm ▸ hi⟩,hn'⟩

def visitFlagValid (u D : ℝ) (a : VisitFlag k l r) : Prop :=
  (∀ i ∈ visitFlagSet u D a, (visitFlagGuards u D a.1 i).Nonempty) ∧
  (∀ i ∈ visitFlagSet u D a, (visitFlagGuards u D a.2.1 i).Nonempty)

variable [NeZero k] {a : VisitFlag k l r}

def visitFlagLayout (u D : ℝ) (a : VisitFlag k l r) : VisitLayout k :=
  if h : visitFlagValid u D a then
    VisitLayout.of_guards u D 1 0 (visitFlagSet u D a) (visitProtect u a.1)
      (visitProtect u a.2.1) h.1 h.2
  else VisitLayout.of_guards u D 1 0 ∅ (visitProtect u a.1) (visitProtect u a.2.1)
    (by simp) (by simp)

theorem visit_flag_layout (hI : visitFlagSet u D a = I)
    (hx : ∀ i ∈ I, (visitFlagGuards u D a.1 i).Nonempty)
    (hy : ∀ i ∈ I, (visitFlagGuards u D a.2.1 i).Nonempty) :
    visitFlagLayout u D a = VisitLayout.of_guards u D 1 0 I
      (visitProtect u a.1) (visitProtect u a.2.1) hx hy := by
  subst I
  unfold visitFlagLayout
  rw [dite_eq_left (show visitFlagValid u D a from ⟨hx,hy⟩)]

theorem visit_flag_protected (u D : ℝ) (a : VisitFlag k l r) :
    ∀ i ∈ visitGuard u a, i ∉ ((visitFlagLayout u D a).scheme u).sites := by
  have he : (visitFlagLayout u D a).guard = visitGuard u a := by
    unfold visitFlagLayout
    split <;> rfl
  intro i hi hs
  exact hs.2.1 (he.symm ▸ hi)

end OracleCount.GridCone
