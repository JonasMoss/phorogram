module

public import LinearZero.RampTestBits

/-!
# Shortest paths through rational placements

An arc supplies all the grid knots of one proposed run, including any
initial empty interval. Each layer keeps at most one row per last arc.
The predecessor scan compares integer losses. Recomputing a path loss
from its knots keeps the same bit bound as for a single partition.
-/

@[expose] public section
namespace LinearZero.GridPath
open FreeCuts LossBits

structure Arc where
  src : Tick
  mid : List Tick
  dst : Tick
deriving Repr

def Arc.knots (a : Arc) := a.src :: (a.mid ++ [a.dst])

structure Row where
  front : List Tick
  last : Tick
deriving Repr

def Row.knots (r : Row) := r.front ++ [r.last]
def start : Row := ⟨[],(0,0)⟩
def push (r : Row) (a : Arc) : Row := ⟨r.knots ++ a.mid,a.dst⟩
def cost (n D : ℕ) (r : Row) := eval n D r.knots

/-- The tail scan is shared. Each list entry requires at most one comparison. -/
def pick (n D : ℕ) (v : Tick) : List Row → Option Row
  | [] => none
  | r :: rs =>
    let p := pick n D v rs
    if r.last = v then
      match p with
      | none => some r
      | some s => if (cost n D r).le (cost n D s) then some r else some s
    else p

def extend (n D : ℕ) (rs : List Row) (a : Arc) : Option Row :=
  (pick n D a.src rs).map (fun r => push r a)

def table (n D : ℕ) (E : List Arc) : ℕ → List Row
  | 0 => [start]
  | k+1 =>
    let rows := table n D E k
    start :: E.filterMap (extend n D rows)

def solve (n D : ℕ) (E : List Arc) := pick n D (D,n) (table n D E n)

inductive Walk (E : List Arc) : Row → Prop
  | root : Walk E start
  | step {r : Row} {a : Arc} : Walk E r → a ∈ E → r.last = a.src → Walk E (push r a)

variable {n D k : ℕ} {X : Fin n → ℝ} {E : List Arc} {r s : Row} {v : Tick} {rs : List Row}

theorem pick_mem (h : pick n D v rs = some r) : r ∈ rs ∧ r.last = v := by
  induction rs with
  | nil => simp [pick] at h
  | cons t ts ih =>
    simp only [pick] at h
    split at h
    · split at h
      · cases h; simp_all
      split at h
      · cases h; simp_all
      cases h
      obtain ⟨ha,hb⟩ := ih (by assumption)
      exact ⟨List.mem_cons_of_mem _ ha,hb⟩
    obtain ⟨ha,hb⟩ := ih h
    exact ⟨List.mem_cons_of_mem _ ha,hb⟩

theorem rows (h : r ∈ table n D E k) : Walk E r := by
  induction k generalizing r with
  | zero => simp only [table,List.mem_singleton] at h; exact h ▸ .root
  | succ k ih =>
    rcases List.mem_cons.mp h with h|h
    · exact h ▸ .root
    obtain ⟨a,ha,h⟩ := List.mem_filterMap.mp h
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hm,he⟩ := pick_mem ht
    exact .step (ih hm) ha he

theorem size (n D : ℕ) (E : List Arc) (k : ℕ) :
    (table n D E k).length ≤ E.length + 1 := by
  cases k with
  | zero => simp [table]
  | succ k => exact Nat.succ_le_succ (List.length_filterMap_le _ _)

/-- Count all predecessor entries read by all calls to `pick`, including
the final search at the destination. -/
def visits (n D : ℕ) (E : List Arc) :=
  (∑ k ∈ Finset.range n, E.length * (table n D E k).length) + (table n D E n).length

theorem visits_le (n D : ℕ) (E : List Arc) :
    visits n D E ≤ (n+1)*(E.length+1)^2 := by
  have h : (∑ k ∈ Finset.range n, E.length * (table n D E k).length) ≤
      n * (E.length * (E.length+1)) := by
    simpa using Finset.sum_le_sum (s := Finset.range n)
      (fun k _ => Nat.mul_le_mul_left E.length (size n D E k))
  exact (Nat.add_le_add h (size n D E n)).trans (by nlinarith [Nat.zero_le (n*E.length)])

def allowed (X : Fin n → ℝ) := {p : Knot | below X p.1 ≤ p.2 ∧ p.2 ≤ upto X p.1}

structure Good (X : Fin n → ℝ) (D : ℕ) (E : List Arc) : Prop where
  hn : 0 < n
  hd : 0 < D
  origin : (0,0) ∈ allowed X
  valid : ∀ a ∈ E, Valid n D a.knots
  legal : ∀ a ∈ E, ∀ t ∈ a.knots, decode D t ∈ allowed X
  progress : ∀ a ∈ E, a.src.2 < a.dst.2
  length : ∀ a ∈ E, a.mid.length + 1 ≤ 2*(a.dst.2-a.src.2)

theorem Walk.valid (h : Walk E r) (g : Good X D E) : Valid n D r.knots ∧
    (∀ t ∈ r.knots, decode D t ∈ allowed X) ∧
    r.knots.head? = some (0,0) ∧ r.front.length ≤ 2*r.last.2 := by
  induction h with
  | root =>
    simp [start,Row.knots,decode,g.origin]
    exact ⟨by simp,by simp⟩
  | @step r a _ ha he ih =>
    obtain ⟨hv,hl,hf,hb⟩ := ih
    have ht := g.valid a ha
    have hh := g.legal a ha
    have eq : (push r a).knots = r.front ++ a.knots := by
      simp [push,Row.knots,Arc.knots,he]
    rw [eq]
    simp only [Row.knots,he] at hv hl hf
    have mem (t) (hm : t ∈ r.front ++ a.knots) :
        t ∈ r.front ++ [a.src] ∨ t ∈ a.knots :=
      (List.mem_append.mp hm).imp_left (fun p => List.mem_append_left _ p)
    refine ⟨⟨fun t hm => (mem t hm).elim (hv.bound t) (ht.bound t), ?_⟩,
      fun t hm => (mem t hm).elim (hl t) (hh t),?_,?_⟩
    · obtain ⟨h₁,_,h₂⟩ := List.isChain_append.mp hv.chain
      exact List.isChain_append.mpr ⟨h₁,ht.chain,by simpa [Arc.knots] using h₂⟩
    · simpa [List.head?_append,Arc.knots] using hf
    · have hlen := g.length a ha
      have := g.progress a ha
      simp only [push,Row.knots,List.length_append,List.length_singleton,he] at hb ⊢
      omega

noncomputable def value (n D : ℕ) (r : Row) := loss ramp n (r.knots.map (decode D))

theorem value_push (n D : ℕ) {a : Arc} (he : r.last = a.src) :
    value n D (push r a) = value n D r + loss ramp n (a.knots.map (decode D)) := by
  simp only [value,push,Row.knots,Arc.knots,he,List.append_assoc,List.singleton_append,
    List.map_append,List.map_cons]
  exact loss_append _ _ _

theorem pick_best (g : Good X D E) (hr : ∀ r ∈ rs, Walk E r)
    (hm : s ∈ rs) (he : s.last = v) :
    ∃ t, pick n D v rs = some t ∧ value n D t ≤ value n D s := by
  induction rs with
  | nil => simp at hm
  | cons r rs ih =>
    have hw : ∀ t ∈ rs, Walk E t := fun t ht => hr _ (List.mem_cons_of_mem _ ht)
    have cmp (t) (ht : pick n D v rs = some t) :
        (cost n D r).le (cost n D t) = true ↔ value n D r ≤ value n D t :=
      eval_le_iff g.hn g.hd g.hd ((hr _ (by simp)).valid g).1
        ((hw _ (pick_mem ht).1).valid g).1
    rw [pick]
    rcases List.mem_cons.mp hm with rfl|hm
    · simp only [he, ite_true]
      cases h : pick n D v rs with
      | none => exact ⟨_,rfl,le_rfl⟩
      | some t =>
        simp only
        split
        · exact ⟨_,rfl,le_rfl⟩
        · exact ⟨_,rfl,le_of_not_ge (mt (cmp t h).mpr (by assumption))⟩
    · obtain ⟨t,ht,le⟩ := ih hw hm
      simp only [ht]
      split
      · split
        · exact ⟨_,rfl,((cmp t ht).mp (by assumption)).trans le⟩
        · exact ⟨_,rfl,le⟩
      exact ⟨_,rfl,le⟩

/-- Every feasible path is dominated by a row at its destination as
soon as the layer index reaches the cumulative count there. -/
theorem dominate (g : Good X D E) (h : Walk E r) (hk : r.last.2 ≤ k) :
    ∃ s ∈ table n D E k, s.last = r.last ∧ value n D s ≤ value n D r := by
  induction h generalizing k with
  | root => exact ⟨start,by cases k <;> simp [table],rfl,le_rfl⟩
  | @step r a _ ha he ih =>
    have lt := g.progress a ha
    change a.dst.2 ≤ k at hk
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨s,hs,es,le⟩ := ih (k := k) (by rw [he]; omega)
      obtain ⟨t,ht,hts⟩ := pick_best g (fun _ h => rows h) hs (es.trans he)
      have et := (pick_mem ht).2
      refine ⟨push t a,List.mem_cons_of_mem _ (List.mem_filterMap.mpr
        ⟨a,ha,by simp [extend,ht]⟩),rfl,?_⟩
      rw [value_push _ _ et,value_push _ _ he]
      exact add_le_add_left (hts.trans le) _

theorem Walk.partition (h : Walk E r) (g : Good X D E) (he : r.last = (D,n)) :
    IsPartition X (r.knots.map (decode D)) := by
  obtain ⟨hv,hl,hf,_⟩ := h.valid g
  have hd : (0:ℝ) < D := by exact_mod_cast g.hd
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [List.isChain_map,decode,div_lt_div_iff_of_pos_right hd,Nat.cast_lt]
      using hv.chain
  · simp [List.head?_map,hf,decode]
  · simp [Row.knots,he,decode,hd.ne']
  · intro p hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    exact hl _ ht

theorem partition (g : Good X D E) (h : solve n D E = some r) :
    IsPartition X (r.knots.map (decode D)) := by
  obtain ⟨hr,he⟩ := pick_mem h
  exact (rows hr).partition g he

theorem shortest (g : Good X D E) (h : Walk E r) (he : r.last = (D,n)) :
    ∃ s, solve n D E = some s ∧ IsPartition X (s.knots.map (decode D)) ∧
      value n D s ≤ value n D r := by
  obtain ⟨t,ht,et,le⟩ := dominate g h (k := n) (by simp [he])
  obtain ⟨s,hs,ls⟩ := pick_best g (fun _ h => rows h) ht (et.trans he)
  exact ⟨s,hs,partition g hs,ls.trans le⟩

theorem row_bits (g : Good X D E) (h : r ∈ table n D E k) (hs : s ∈ table n D E k) :
    r.knots.length ≤ 2*n+1 ∧
    ((cost n D r).cross (cost n D s)).natAbs.size ≤ 2 * budget n D + 1 := by
  obtain ⟨hv,_,_,hl⟩ := (rows h).valid g
  have := (hv.bound r.last (by simp [Row.knots])).2
  refine ⟨by simp only [Row.knots,List.length_append,List.length_singleton]; omega,?_⟩
  rw [two_mul]
  exact cross_bits g.hn g.hd g.hd hv ((rows hs).valid g).1

end LinearZero.GridPath
