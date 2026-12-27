module

public import LinearZero.RampCutCoverage

/-! # The path filter preserves every feasible generated path -/

noncomputable section
@[expose] public section
namespace LinearZero.GridPath
open FreeCuts LossBits Adaptive

variable {n b : ℕ} {Y : Fin n → ℚ} {r : Row}

theorem count_span {i j : ℕ} {l : List ℕ}
    (h : ((i :: l) ++ [j]).Pairwise (· < ·)) : i + l.length + 1 ≤ j := by
  induction l generalizing i with
  | nil => simpa using h
  | cons k l ih =>
    have lt := (List.pairwise_cons.mp h).1 k (by simp)
    have := ih (List.pairwise_cons.mp h).2
    simp only [List.length_cons]
    omega

def Short (a : Arc) := a.src.2 < a.dst.2 ∧ a.mid.length + 1 ≤ 2*(a.dst.2-a.src.2)

theorem place_short (e : ↥(Scan.Q.edges Y)) (b : ℕ) (left : Option ℚ) (w : Fin n → ℚ) :
    Short (place b Y e.val left w) := by
  have h := count_span (valid_counts (Finset.mem_filter.mp e.property).2.2.2.2).1
  unfold Short place
  dsimp only
  split_ifs <;> simp only [List.length_append,List.length_mapIdx,List.length_singleton,
    List.length_nil] <;> omega

theorem generated_short (hn : 0 < n) {a : Arc} (ha : a ∈ generate hn b Y) : Short a := by
  obtain ⟨e,_,he⟩ := List.mem_flatMap.mp ha
  unfold proposals at he
  dsimp only at he
  split_ifs at he <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  · rcases he with rfl|rfl|rfl <;> apply place_short e
  · rcases he with rfl|rfl <;> apply place_short e
  · subst a; apply place_short e

theorem legal_of_segment (hn : 0 < n) {a : Arc} (ha : a ∈ generate hn b Y)
    {u v : List Knot}
    (hp : IsPartition (Scan.Q.real Y) (u ++ a.knots.map (decode (scale b Y)) ++ v)) :
    legal Y (scale b Y) a := by
  obtain ⟨lt,hl⟩ := generated_short hn ha
  have hv := valid_of_segment (scale_pos b Y) hp
  refine ⟨lt,hl,hv.chain,?_⟩
  intro t ht
  have hb := hv.bound t ht
  refine ⟨hb.1,hb.2,?_⟩
  have h := hp.count (decode (scale b Y) t)
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ht)))
  have eq : (decode (scale b Y) t).1 = (↑((t.1:ℚ)/scale b Y) : ℝ) := by simp [decode]
  rw [eq,Scan.Q.below_real,Scan.Q.upto_real] at h
  exact h

theorem filter_walk (hn : 0 < n) (hr : Walk (generate hn b Y) r) {v : List Knot}
    (hp : IsPartition (Scan.Q.real Y) (r.knots.map (decode (scale b Y)) ++ v)) :
    Walk (arcs (generate hn) b Y) r := by
  induction hr generalizing v with
  | root => exact .root
  | @step s a hw ha he ih =>
    have hs : (push s a).knots = s.front ++ a.knots := by
      simp [push,Row.knots,Arc.knots,he]
    have hl : legal Y (scale b Y) a := by
      rw [hs,List.map_append] at hp
      exact legal_of_segment hn ha hp
    have hprev : Walk (arcs (generate hn) b Y) s := by
      apply ih (v := (a.mid ++ [a.dst]).map (decode (scale b Y)) ++ v)
      simpa only [push,Row.knots,List.map_append,List.append_assoc] using hp
    exact .step hprev (List.mem_filter.mpr ⟨ha,decide_eq_true hl⟩) he

theorem covers_of_raw (hn : 0 < n)
    (h : ∀ b Y, spaced Y 0 → ∃ r P, Walk (generate hn b Y) r ∧ r.last = (scale b Y,n) ∧
      IsOptimal ramp (Scan.Q.real Y) P ∧ IsPartition (Scan.Q.real Y)
        (r.knots.map (decode (scale b Y))) ∧
      List.Forall₂ (Approx.close (4*n/Approx.mesh n b)) P
        (r.knots.map (decode (scale b Y)))) : Covers (generate hn) := by
  apply covers_of_tracks hn
  intro b Y hy
  obtain ⟨r,P,hr,he,hp,hq,hc⟩ := h b Y hy
  exact ⟨r,P,filter_walk hn hr (v := []) (by simpa),he,hp,hc⟩

end LinearZero.GridPath
