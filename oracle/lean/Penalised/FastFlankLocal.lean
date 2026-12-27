module
public import Penalised.FastRigidityWinner
public import Penalised.FastRigidityShift
import Mathlib.Tactic

/-! A least-count optimizer restricts to a least-count optimizer on any span between cuts. See oracle/notes/response-tubes.md, Total count comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankLocal
open Real Set PressureGrid PressureGaussian SurvivalMenu SurvivalWindow SurvivalConfidence LongResponse.Interlace RigidityHeight RigidityWinner
open scoped Classical

variable {m : ℕ} {G : Grid m} {z : Vec m} {Y W : ℝ → ℝ} {D E : Bins} {l c r : ℝ}

def value (Y : ℝ → ℝ) (D : Bins) := ∑ e ∈ D, edge Y e.1 e.2

def Same (Y W : ℝ → ℝ) (l r : ℝ) : Prop :=
  ∀ a b, l ≤ a → a < b → b ≤ r → edge Y a b = edge W a b

theorem Same.symm (h : Same Y W l r) : Same W Y l r :=
  fun a b ha hab hb => (h a b ha hab hb).symm

theorem Same.restrict {a b : ℝ} (h : Same Y W l r) (ha : l ≤ a) (hb : b ≤ r) :
    Same Y W a b := fun u v hu huv hv => h u v (ha.trans hu) huv (hv.trans hb)

theorem Same.value_eq (h : Same Y W l r) (hd : piece G l r D) : value Y D = value W D := by
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨ha,hb,hc⟩ := hd.1.proper _ he
  exact h _ _ ha hb hc

structure Optimal (G : Grid m) (Y : ℝ → ℝ) (l r : ℝ) (D : Bins) : Prop where
  valid : piece G l r D
  best : ∀ E, piece G l r E → value Y E ≤ value Y D
  least : ∀ E, piece G l r E → value Y E = value Y D → D.card ≤ E.card

theorem Optimal.transfer (h : Optimal G Y l r D) (hs : Same Y W l r) :
    Optimal G W l r D := by
  refine ⟨h.valid,fun E he => ?_,fun E he hh => h.least E he ?_⟩
  · rw [← hs.value_eq he,← hs.value_eq h.valid]
    exact h.best _ he
  rw [hs.value_eq he,hs.value_eq h.valid,hh]

theorem Optimal.count (h : Optimal G Y l r D) (h' : Optimal G Y l r E) :
    D.card = E.card := by
  have he := (h.best E h'.valid).antisymm (h'.best D h.valid)
  exact (h.least E h'.valid he).antisymm (h'.least D h.valid he.symm)

theorem valid (hg : Full G) (z : Vec m) : legal G (select G z) :=
  (hg _).mp ((winner G).mem _)

theorem part (hg : Full G) (hl : 0 ≤ l) (hr : r ≤ m*G.step)
    (hd : piece G l r D) (hs : D ⊆ select G z) : Optimal G (path G z) l r D := by
  refine ⟨hd,fun _ he => local_optimum hg hd he hs hl hr,?_⟩
  intro E he heq
  obtain ⟨hv,hn⟩ := swap (valid hg z) hd he hs hl hr
  have ht := least G z _ ((hg _).mpr hv) (by
    change value (path G z) _ = value (path G z) _
    have hsum : value (path G z) (select G z \ D) + value (path G z) D =
        value (path G z) (select G z) := Finset.sum_sdiff hs
    rw [← hsum,← heq]
    exact Finset.sum_union hn)
  rw [Finset.card_union_of_disjoint hn,Finset.card_sdiff_of_subset hs] at ht
  have := Finset.card_le_card hs
  omega

theorem between (hg : Full G) (hl : 0 ≤ l) (hr : r ≤ m*G.step)
    (ha : IsKnot (select G z) l) (hb : IsKnot (select G z) r) :
    Optimal G (path G z) l r (insideBins (select G z) l r) :=
  part hg hl hr (RigidityPhase.cut_piece (valid hg z) hl hr ha hb) (Finset.filter_subset _ _)

theorem start (hd : legal G D) : IsKnot D 0 :=
  fun _ he h => (h.not_ge (hd.1.proper _ he).1).elim

theorem finish (hd : legal G D) : IsKnot D (m*G.step) :=
  fun _ he _ => (hd.1.proper _ he).2.2

theorem single (hl : vertex G l) (hr : vertex G r) (hw : r-l ∈ Icc (1/2:ℝ) 2) :
    piece G l r {(l,r)} :=
  ⟨Patch.singleton (by linarith [hw.1]) hl hr,by simpa using hw⟩

theorem append (hd : piece G l c D) (he : piece G c r E) (hl : l ≤ c) (hr : c ≤ r) :
    piece G l r (D ∪ E) :=
  ⟨hd.1.append he.1 hl hr,fun _ h => (Finset.mem_union.mp h).elim (hd.2 _) (he.2 _)⟩

theorem add (hd : piece G l c D) (he : piece G c r E) (Y : ℝ → ℝ) :
    value Y (D ∪ E) = value Y D + value Y E :=
  Finset.sum_union (hd.1.disjoint he.1)

end OracleCount.Penalised.Extreme.Fast.FlankLocal
