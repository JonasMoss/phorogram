module

public import LinearZero.RampExpectedPath

/-!
# Executable ramp proposals

Each run has one fixed right end. At a source of count zero, try both
ends of the initial count interval and the stationary free start. The
grid path filter checks every placement before any comparison of costs.
Coverage for these proposals is proved in LinearZero.RampCoverage.
-/

@[expose] public section
namespace LinearZero.GridPath
open Adaptive Scan.Q
open Scan.Q.Bits (common common_pos)

variable {n : ℕ} {Y : Fin n → ℚ}

def keyOrder (k : Key) : ℚ ×ₗ ℕ ×ₗ ℚ ×ₗ ℕ ×ₗ List ℕ :=
  toLex (k.1.1,toLex (k.1.2,toLex (k.2.1.1,toLex (k.2.1.2,k.2.2))))

theorem keyOrder_inj : Function.Injective keyOrder := by
  rintro ⟨⟨x,i⟩,⟨y,j⟩,l⟩ ⟨⟨u,k⟩,⟨v,m⟩,r⟩
  simp [keyOrder]; grind

@[instance_reducible] def edgeOrder (Y : Fin n → ℚ) : LinearOrder ↥(edges Y) :=
  LinearOrder.lift' (fun e => keyOrder e.val) (keyOrder_inj.comp Subtype.val_injective)

def edgeList (Y : Fin n → ℚ) :=
  letI := edgeOrder Y
  (edges Y).attach.sort (@LE.le _ (edgeOrder Y).toLE)

theorem edgeList_length (Y : Fin n → ℚ) : (edgeList Y).length = (edges Y).card := by
  simp [edgeList]

theorem edgeList_mem (e : ↥(edges Y)) : e ∈ edgeList Y := by
  simp [edgeList]

/-- The first observation is an alternative anchor for a run leaving
the origin. Skip an unusable anchor if it lies outside the run. -/
def first (hn : 0 < n) (Y : Fin n → ℚ) : ℚ :=
  (Finset.univ.image Y).min' ⟨Y ⟨0,hn⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

theorem first_mem (hn : 0 < n) (Y : Fin n → ℚ) : ∃ i, Y i = first hn Y := by
  have h : first hn Y ∈ Finset.univ.image Y := Finset.min'_mem _ _
  simpa using h

def secondJobs (hn : 0 < n) : Jobs n := fun Y e =>
  let j := runJobs hn Y e
  let x := first hn Y
  let y := e.val.2.1.1
  if h : 0 ≤ x ∧ x < y ∧ y ≤ 1 then
    { j with
      len := y-x
      pos := sub_nonneg.mpr h.2.1.le
      lengthBits := by
        have p : e.val.2.1 ∈ vertices Y := (Finset.mem_filter.mp e.property).2.2.1
        have dx : x.den ∣ common Y := by
          obtain ⟨i,hi⟩ := first_mem hn Y
          unfold x
          rw [← hi]
          exact Finset.dvd_lcm (Finset.mem_univ _)
        exact length_size (common_pos Y)
          ⟨sub_nonneg.mpr h.2.1.le,(sub_le_self _ h.1).trans h.2.2⟩
          ((Rat.sub_den_dvd_lcm _ _).trans (Nat.lcm_dvd (vertex_grid p) dx)) }
  else j

def tick (D : ℕ) (x : ℚ) := ⌊x*D⌋₊

/-- Project the estimate onto the count interval, then round down on
a grid containing all the observations and both domain ends. -/
def project (Y : Fin n → ℚ) (D : ℕ) (a z : Mark) (k : ℕ) (x : ℚ) :=
  let p := bounds Y a z k
  tick D (max p.1 (min p.2 x))

def place (b : ℕ) (Y : Fin n → ℚ) (key : Key) (left : Option ℚ)
    (w : Fin n → ℚ) : Arc :=
  let a := key.1
  let z := key.2.1
  let D := scale b Y
  let widths := List.ofFn w
  let cut := fun i k => project Y D a z k (z.1 - (widths.drop i).sum)
  let mid := key.2.2.mapIdx (fun i k => (cut (i+1) k,k))
  -- Keep a positive free start distinct from the anchored proposal at zero.
  let u := match left with
    | some x => tick D x
    | none => max 1 (cut 0 0)
  let extra := if a.2 = 0 ∧ 0 < u then [(u,0)] else []
  ⟨(tick D a.1,a.2),extra ++ mid,(tick D z.1,z.2)⟩

def proposals (hn : 0 < n) (b : ℕ) (Y : Fin n → ℚ) (e : ↥(edges Y)) : List Arc :=
  let j := runJobs hn Y e
  let a := e.val.1
  let anchored := place b Y e.val (some a.1) (j.data.widths b j.len)
  if a.2 = 0 then
    let alt := secondJobs hn Y e
    let x := first hn Y
    let pinned := place b Y e.val (some x) (alt.data.widths b alt.len)
    let free := place b Y e.val none (j.data.width b (2*j.data.p ⟨0,hn⟩))
    if 0 < x ∧ x < e.val.2.1.1 then [anchored,pinned,free] else [anchored,free]
  else [anchored]

def generate (hn : 0 < n) : Builder n := fun b Y =>
  (edgeList Y).flatMap (proposals hn b Y)

theorem sparse (hn : 0 < n) : Sparse (generate hn) := by
  intro b Y D _
  have bound (l : List ↥(edges Y)) :
      (l.flatMap (proposals hn b Y)).length ≤ 3*l.length := by
    induction l with
    | nil => simp
    | cons e l ih =>
      have h : (proposals hn b Y e).length ≤ 3 := by
        unfold proposals
        dsimp only
        split_ifs <;> simp
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  exact (bound (edgeList Y)).trans_eq (by rw [edgeList_length])

/-- The complete finite-precision search and integer stopping test. -/
def round (hn : 0 < n) := LossBits.checkInt (solver (generate hn))

end LinearZero.GridPath
