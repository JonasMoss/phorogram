module

public import LinearZero.RampMeterGraph

/-! # Storage bounds before filtering

Malformed keys and rejected arcs also occupy space. No assumption
that the counts encode an optimal continuous segment is made here.
-/

@[expose] public section
namespace LinearZero.GridPath.Meter
open Adaptive Scan.Q
open Scan.Q.Bits (common)

variable {n D b k : ℕ} {Y : Fin n → ℚ} {a z : Mark}

theorem decode_length (Y : Fin n → ℚ) (k j : ℕ) (R U : ℚ) :
    (decode Y k j R U).length = k := by
  induction k generalizing j R U with
  | zero => rfl
  | succ k ih => simp [decode,ih]

theorem key_length {e : Key} (h : e ∈ keys Y) : e.2.2.length ≤ n := by
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨⟨v,r⟩,hv,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hv).2
    have hl := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hs).2).2
    simp only [List.length_tail,List.length_reverse,decode_length]
    omega
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
  simp

theorem mid_box (Y : Fin n → ℚ) (a z : Mark) (k : ℕ) :
    (bounds Y a z k).1 ∈ Set.Icc (0:ℚ) 1 ∧ (bounds Y a z k).2 ∈ Set.Icc (0:ℚ) 1 := by
  unfold bounds
  dsimp only
  split
  · rename_i h
    have hl := (Finset.mem_filter.mp ((choices Y a z k).min'_mem h)).2
    have hu := (Finset.mem_filter.mp ((choices Y a z k).max'_mem h)).2
    exact ⟨hl.1,hu.1⟩
  simp

theorem tick_le {x : ℚ} (hx : x ≤ 1) (D : ℕ) : tick D x ≤ D := by
  simpa [GridPath.tick] using Nat.floor_mono
    (show x*(D:ℚ) ≤ D from mul_le_of_le_one_left (by positivity) hx)

theorem project_le (Y : Fin n → ℚ) (a z : Mark) (k D : ℕ) (x : ℚ) :
    project Y D a z k x ≤ D := by
  obtain ⟨hl,hu⟩ := mid_box Y a z k
  exact tick_le (max_le hl.2 ((min_le_left ..).trans hu.2)) _

theorem vertex_le (h : Query Y D) (ha : a ∈ vertices Y) : a.1 ≤ 1 := by
  rcases Finset.mem_insert.mp ha with rfl|ha
  · norm_num
  rcases Finset.mem_insert.mp (Finset.mem_filter.mp ha).1 with rfl|ha
  · exact le_rfl
  rcases Finset.mem_union.mp ha with ha|ha <;>
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha <;> exact (h.inside i).2.le

def Stored (n H : ℕ) (r : Arc) :=
  r.knots.length ≤ n+2 ∧ ∀ t ∈ r.knots, t.1 ≤ H ∧ t.2 ≤ n

theorem place_stored (h : Query Y D) (b : ℕ) (e : ↥(edges Y)) (left : Option ℚ)
    (hl : ∀ x ∈ left, x ≤ 1) (w : Fin n → ℚ) :
    Stored n (scale b Y) (place b Y e.val left w) := by
  obtain ⟨ha,hz,lt,v⟩ := (Finset.mem_filter.mp e.property).2
  obtain ⟨hc,le,_⟩ := valid_counts v
  have hs := count_span hc
  have middle (k) (hk : k ∈ e.val.2.2) : k ≤ n := by
    have H := (List.pairwise_append.mp hc).2.2 k (by simp [hk]) e.val.2.1.2 (by simp)
    omega
  let H := scale b Y
  let A := e.val.1
  let B := e.val.2.1
  let f := fun i k => project Y H A B k (B.1 - ((List.ofFn w).drop i).sum)
  let M := e.val.2.2.mapIdx fun i k => (f (i+1) k,k)
  have hm (t) (ht : t ∈ M) : t.1 ≤ H ∧ t.2 ≤ n := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ht
    simp only [M,List.getElem_mapIdx]
    exact ⟨project_le ..,middle _ (List.getElem_mem _)⟩
  let u := match left with
    | some x => tick H x
    | none => max 1 (f 0 0)
  have hu : u ≤ H := by
    unfold u
    split
    · exact tick_le (hl _ (by simp_all)) _
    exact max_le (scale_pos ..) (project_le ..)
  let L := if A.2 = 0 ∧ 0 < u then [(u,0)] else []
  have len : L.length ≤ 1 := by unfold L; split <;> simp
  have mem (t) (ht : t ∈ L) : t.1 ≤ H ∧ t.2 ≤ n := by
    unfold L at ht
    split at ht
    · simp only [List.mem_singleton] at ht
      subst t
      exact ⟨hu,Nat.zero_le _⟩
    simp at ht
  change Stored n H ⟨(tick H A.1,A.2),L ++ M,(tick H B.1,B.2)⟩
  refine ⟨?_,?_⟩
  · simp only [Arc.knots,List.length_cons,List.length_append,List.length_nil,
      M,List.length_mapIdx]
    omega
  intro t ht
  simp only [Arc.knots,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|(ht|ht)|rfl
  · exact ⟨tick_le (vertex_le h ha) _,lt.le.trans le⟩
  · exact mem _ ht
  · exact hm _ ht
  exact ⟨tick_le (vertex_le h hz) _,le⟩

theorem raw_stored (hn : 0 < n) (h : Query Y D) {r : Arc}
    (hr : r ∈ generate hn b Y) : Stored n (scale b Y) r := by
  obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hr
  have hv := (Finset.mem_filter.mp e.property).2.1
  have hp : first hn Y ≤ 1 := by
    obtain ⟨i,hi⟩ := first_mem hn Y
    rw [← hi]
    exact (h.inside i).2.le
  unfold proposals at he
  dsimp only at he
  split_ifs at he <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  · rcases he with rfl|rfl|rfl
    · exact place_stored h _ e _ (by simpa using vertex_le h hv) _
    · exact place_stored h _ e _ (by simpa using hp) _
    · exact place_stored h _ e _ (by simp) _
  · rcases he with rfl|rfl
    · exact place_stored h _ e _ (by simpa using vertex_le h hv) _
    · exact place_stored h _ e _ (by simp) _
  subst r
  exact place_stored h _ e _ (by simpa using vertex_le h hv) _

end LinearZero.GridPath.Meter
