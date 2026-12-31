module
public import GridCounts.StableVisitAnchorLinear
public import GridCounts.StableVisitAnchorHit
public import GridCounts.StableVisitComponents
import Mathlib.Tactic

/-! # One exchange on a family of shifted blocks

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Exclude the protected knots and exchange on the open overlap of the
two chords in each chosen block. The block index determines both
centers, so groups require no additional labels.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

/-- Anchor indices for a collection of blocks. Values off the chosen
blocks are never used. -/
structure VisitLayout (k : ℕ) where
  b : ℝ
  N : ℕ
  r : ℕ
  blocks : Finset ℕ
  guard : Finset (Fin k)
  a : ℕ → Fin k
  c : ℕ → Fin k
  d : ℕ → Fin k
  e : ℕ → Fin k
  anchors : ∀ i ∈ blocks, a i ∈ guard ∧ c i ∈ guard ∧ d i ∈ guard ∧ e i ∈ guard

variable {k : ℕ} {u : ℝ} {A : VisitLayout k}

def visitTime (u : ℝ) (n : Fin k) := u*(n.val+1:ℕ)

def VisitLayout.index (A : VisitLayout k) (u : ℝ) (n : Fin k) :=
  visitBlock A.b A.N A.r (visitTime u n)

def VisitLayout.overlap (A : VisitLayout k) (u : ℝ) (i : ℕ) :=
  Set.Ioo (visitTime u (A.a i)) (visitTime u (A.c i)) ∩
  Set.Ioo (visitTime u (A.d i)) (visitTime u (A.e i))

def VisitLayout.sites (A : VisitLayout k) (u : ℝ) : Set (Fin k) :=
  {n | A.index u n ∈ A.blocks ∧ n ∉ A.guard ∧ visitTime u n ∈ A.overlap u (A.index u n)}

def VisitLayout.group (A : VisitLayout k) (u : ℝ) (i : ↥A.blocks) : Set (Fin k) :=
  {n ∈ A.sites u | A.index u n = i.val}

def VisitLayout.center (A : VisitLayout k) (u : ℝ) (a c : ℕ → Fin k)
    (v : Fin k → ℝ) (n : Fin k) : ℝ :=
  if n ∈ A.sites u then visitAnchorChord u (a (A.index u n)) (c (A.index u n)) v n else 0

theorem VisitLayout.center_fixed (v w : Fin k → ℝ) (he : ∀ i ∉ A.sites u, v i = w i)
    {a c : ℕ → Fin k} (h : ∀ i ∈ A.blocks, a i ∈ A.guard ∧ c i ∈ A.guard) :
    A.center u a c v = A.center u a c w := by
  funext n
  by_cases hn : n ∈ A.sites u
  · obtain ⟨ha,hc⟩ := h _ hn.1
    simp only [center,hn,ite_true,visitAnchorChord,he _ (fun hh => hh.2.1 ha),
      he _ (fun hh => hh.2.1 hc)]
  simp [center,hn]

def VisitLayout.scheme (A : VisitLayout k) (u : ℝ) : VisitScheme k where
  sites := A.sites u
  left := A.center u A.a A.c
  right := A.center u A.d A.e
  left_m := by unfold center visitAnchorChord; fun_prop
  right_m := by unfold center visitAnchorChord; fun_prop
  fixed := by
    intro v w he
    exact ⟨center_fixed v w he (fun i hi => ⟨(A.anchors i hi).1,(A.anchors i hi).2.1⟩),
      center_fixed v w he (fun i hi => (A.anchors i hi).2.2)⟩

theorem VisitLayout.center_group {n : Fin k} {i : ↥A.blocks} (hn : n ∈ A.group u i)
    (a c : ℕ → Fin k) (v : Fin k → ℝ) :
    A.center u a c v n = visitAnchorChord u (a i) (c i) v n := by
  rw [center,ite_eq_left hn.1,hn.2]

theorem VisitLayout.affine (A : VisitLayout k) (u : ℝ) (v : Fin k → ℝ) (i : ↥A.blocks) :
    A.group u i ⊆ (A.scheme u).sites ∧ ∃ e f : ℝ, ∀ n ∈ A.group u i,
    (A.scheme u).left v n - (A.scheme u).right v n = e + f*(u*(n.val+1:ℕ)) := by
  obtain ⟨e,f,h⟩ := visitAnchorChord_linear u (A.a i) (A.c i) (A.d i) (A.e i) v
  refine ⟨fun _ hn => hn.1,e,f,?_⟩
  intro n hn
  simp only [scheme,center_group hn,h n]

end OracleCount.GridCone
