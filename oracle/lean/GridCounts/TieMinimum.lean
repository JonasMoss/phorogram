module
public import GridCounts.TieSite
import Mathlib.Tactic

/-! # The two minimum costs at a grid site

For oracle/notes/ratio-one-general.md, §5, Step 3a(b,c).
Represent the candidates by finite sets of edges. This makes the
index set of the minimum finite and independent of the observed heights.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

structure Route (S : Set ℝ) (l r : ℝ) (x : ℕ → ℝ) (j : ℕ) : Prop where
  left : x 0 = l
  right : x j = r
  mem : ∀ i ≤ j, x i ∈ S
  inc : ∀ i < j, x i < x (i+1)

variable {S : Set ℝ} {l r p d : ℝ} {x : ℕ → ℝ} {j : ℕ}
  {F : ℝ → ℝ → ℝ} {P : (ℕ → ℝ) → ℕ → Prop}

theorem BestPath.route (hx : BestPath S F x j) (hl : x 0 = l) (hr : x j = r) :
    Route S l r x j := ⟨hl,hr,hx.mem,hx.inc⟩

theorem Route.mono (hx : Route S l r x j) : StrictMonoOn x (Iic j) :=
  strictMonoOn_of_lt_add_one ordConnected_Iic fun i _ _ hi => hx.inc i hi

theorem Route.site (hx : Route S l r x j) {i : ℕ} (hi : i ≤ j) : x i ∈ S ∩ Icc l r := by
  rw [← hx.left,← hx.right]
  exact ⟨hx.mem _ hi,hx.mono.monotoneOn (Nat.zero_le j) hi (Nat.zero_le i),
    hx.mono.monotoneOn hi (le_refl j) hi⟩

theorem Route.interior (hx : Route S l r x j) (h : ShortAt x j p d) :
    p ∈ S ∩ Ioo l r := by
  obtain ⟨i,hi,rfl,_,_⟩ := h
  rw [← hx.left,← hx.right]
  exact ⟨hx.mem _ (by omega),hx.mono (Nat.zero_le j) (show i+1 ≤ j by omega) (by omega),
    hx.mono (show i+1 ≤ j by omega) (le_refl j) hi⟩

def routeEdges (x : ℕ → ℝ) (j : ℕ) : Finset (ℝ × ℝ) :=
  (Finset.Ico 0 j).image fun i => (x i,x (i+1))

def edgeFamily (S : Set ℝ) (l r : ℝ) (P : (ℕ → ℝ) → ℕ → Prop) :=
  {e | ∃ x j, Route S l r x j ∧ P x j ∧ routeEdges x j = e}

theorem edgeFamily_finite (hs : (S ∩ Icc l r).Finite) (P : (ℕ → ℝ) → ℕ → Prop) :
    (edgeFamily S l r P).Finite := by
  refine (hs.prod hs).toFinset.powerset.finite_toSet.subset ?_
  rintro _ ⟨x,j,hx,_,rfl⟩
  apply Finset.mem_powerset.mpr
  intro e he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  have hij := (Finset.mem_Ico.mp hi).2
  exact (hs.prod hs).mem_toFinset.mpr ⟨hx.site hij.le,hx.site hij⟩

theorem Route.sum_edges (hx : Route S l r x j) (F : ℝ → ℝ → ℝ) :
    (∑ e ∈ routeEdges x j, F e.1 e.2) = pathCost F x 0 j := by
  refine Finset.sum_image ?_
  intro i hi k hk he
  exact hx.mono.injOn (Finset.mem_Ico.mp hi).2.le (Finset.mem_Ico.mp hk).2.le
    (congrArg Prod.fst he)

def routeCosts (S : Set ℝ) (l r : ℝ) (P : (ℕ → ℝ) → ℕ → Prop) (F : ℝ → ℝ → ℝ) :=
  (fun E => ∑ e ∈ E, F e.1 e.2) '' edgeFamily S l r P

theorem mem_routeCosts {v : ℝ} :
    v ∈ routeCosts S l r P F ↔ ∃ x j, Route S l r x j ∧ P x j ∧ pathCost F x 0 j = v := by
  constructor
  · rintro ⟨_,⟨x,j,hx,hp,rfl⟩,rfl⟩
    exact ⟨x,j,hx,hp,(hx.sum_edges F).symm⟩
  · rintro ⟨x,j,hx,hp,rfl⟩
    exact ⟨_,⟨x,j,hx,hp,rfl⟩,hx.sum_edges F⟩

theorem routeCosts_finite (hs : (S ∩ Icc l r).Finite) :
    (routeCosts S l r P F).Finite := (edgeFamily_finite hs P).image _

theorem Route.minimum (hx : Route S l r x j) (hp : P x j) (hs : (S ∩ Icc l r).Finite)
    (F : ℝ → ℝ → ℝ) :
    IsLeast (routeCosts S l r P F) (sInf (routeCosts S l r P F)) := by
  have hf := routeCosts_finite (P := P) (F := F) hs
  exact ⟨hf.isClosed.csInf_mem ⟨_,mem_routeCosts.mpr ⟨x,j,hx,hp,rfl⟩⟩ hf.bddBelow,
    fun _ hv => csInf_le hf.bddBelow hv⟩

def through (p d : ℝ) (x : ℕ → ℝ) (j : ℕ) := ShortAt x j p d
def avoiding (p : ℝ) (x : ℕ → ℝ) (j : ℕ) := ¬ UsesSite x j p

/-- A site with no admissible short route cannot contribute a near tie. -/
def SiteTie (S : Set ℝ) (l r p d ε : ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  (edgeFamily S l r (through p d)).Nonempty ∧
  (edgeFamily S l r (avoiding p)).Nonempty ∧
  |sInf (routeCosts S l r (through p d) F) -
    sInf (routeCosts S l r (avoiding p) F)| ≤ 2*ε

end OracleCount.GridCone
