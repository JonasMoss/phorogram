module

public import LinearZero.RampBoxModel

/-!
# The cone represents exactly the occupied placements of a run

The witness in `Valid` has two uses. It proves that all active count
intervals are nonempty and that the model can attain positive widths.
Every other fit decodes to a legitimate placement with the same loss.
-/

noncomputable section
@[expose] public section
namespace LinearZero.Cone.Graph.Run
open FreeCuts Rigid Set

variable {n : ℕ} {X : Fin n → ℝ} {a b t : Knot} {m : List Knot} {cs : List ℕ}

theorem Realizes.counts (h : Realizes X a b cs t m) :
    (t :: (m ++ [b])).map Prod.snd = a.2 :: (cs ++ [b.2]) := by
  simp [h.count,h.2.1]

theorem Valid.inc (h : Valid X a b cs) : (a.2 :: (cs ++ [b.2])).IsChain (· < ·) := by
  obtain ⟨t,m,hm⟩ := h
  rw [← hm.counts,List.isChain_map]
  exact hm.2.2.1

theorem Valid.bound (h : Valid X a b cs) (k : ℕ) (hk : k ∈ a.2 :: (cs ++ [b.2])) : k ≤ n := by
  obtain ⟨t,m,hm⟩ := h
  rw [← hm.counts] at hk
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
  exact hm.bound p hp

theorem Valid.nonempty (h : Valid X a b cs) (k : ℕ) (hk : k ∈ a.2 :: (cs ++ [b.2])) :
    (locus X a b k).Nonempty := by
  obtain ⟨t,m,hm⟩ := h
  rw [← hm.counts] at hk
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
  exact ⟨_,hm.locus p hp⟩

theorem Valid.mark (h : Valid X a b cs) (x : Fin (n+1) → ℝ) (hx : x ∈ box _) :
    (if a.2 = 0 then ((0,0) : Knot) else point X a b x a.2) = a := by
  split
  · rename_i he
    obtain ⟨t,m,hm⟩ := h
    have ht := hm.1
    rwa [ite_eq_left (hm.count.trans he)] at ht
  · rename_i he
    have hp := point_mem hx (h.nonempty a.2 (by simp))
    exact Prod.ext (hp.2.2.2 rfl he) rfl

theorem positive (hn : 0 < n) (h : Valid X a b cs) (i : Fin (n+1)) :
    0 < (model X a b cs).p i :=
  build_positive hn X a b h.inc i

theorem pack_exact (hn : 0 < n) (h : Realizes X a b cs t m) :
    ∃ x, (model X a b cs).Fits x ∧ (model X a b cs).cost x = loss ramp n (t :: (m ++ [b])) := by
  have hv : Valid X a b cs := ⟨t,m,h⟩
  obtain ⟨x,hx,he⟩ := h.coords
  have hd : (a.2 :: (cs ++ [b.2])).map (point X a b x) = t :: (m ++ [b]) := by
    rw [← h.counts,List.map_map]
    exact (List.map_congr_left (g := id) he).trans (List.map_id _)
  have hl : ((a.2 :: (cs ++ [b.2])).map (point X a b x)).IsChain (fun p q => p.1 < q.1) := by
    rw [hd]
    exact h.2.2.2.chain.imp fun _ _ h => h.1
  refine ⟨x,(build_fits hv.inc hv.bound).mpr ⟨hx,hl⟩,?_⟩
  rw [model,build_cost hn hv.inc hv.bound hl (fun j hj => (point_mem hx (hv.nonempty j hj)).1),hd]

theorem pack (hn : 0 < n) (h : Realizes X a b cs t m) :
    ∃ x, (model X a b cs).Fits x ∧ (model X a b cs).cost x ≤ loss ramp n (t :: (m ++ [b])) := by
  obtain ⟨x,hx,he⟩ := pack_exact hn h
  exact ⟨x,hx,he.le⟩

theorem fits (hn : 0 < n) (h : Valid X a b cs) : ∃ x, (model X a b cs).Fits x := by
  obtain ⟨t,m,hm⟩ := h
  obtain ⟨x,hx,_⟩ := pack_exact hn hm
  exact ⟨x,hx⟩

private theorem merge {s : List Knot}
    (ht : s.IsChain (fun p q => p.1 < q.1)) (hc : s.IsChain (fun p q => p.2 < q.2)) :
    s.IsChain (fun p q => p.1 < q.1 ∧ p.2 ≤ q.2) := by
  induction s with
  | nil => simp
  | cons p s ih =>
    cases s with
    | nil => simp
    | cons q s =>
      rw [List.isChain_cons_cons] at ht hc ⊢
      exact ⟨⟨ht.1,hc.1.le⟩,ih ht.2 hc.2⟩

theorem unpack_exact (hn : 0 < n) (h : Valid X a b cs) {x : Fin (n+1) → ℝ}
    (hx : (model X a b cs).Fits x) :
    ∃ t m, Realizes X a b cs t m ∧ loss ramp n (t :: (m ++ [b])) = (model X a b cs).cost x := by
  let f := point X a b x
  have hp (k) (hk : k ∈ a.2 :: (cs ++ [b.2])) : (f k).1 ∈ locus X a b k :=
    point_mem hx.1 (h.nonempty k hk)
  have hb : f b.2 = b := Prod.ext ((hp b.2 (by simp)).2.2.1 rfl) rfl
  have hd : (a.2 :: (cs ++ [b.2])).map f = f a.2 :: (cs.map f ++ [b]) := by simp [hb]
  have hl := ((build_fits h.inc h.bound).mp hx).2
  have hc : ((a.2 :: (cs ++ [b.2])).map f).IsChain (fun p q => p.2 < q.2) :=
    (List.isChain_map f).mpr h.inc
  have hm : (cs.map f).map Prod.snd = cs := by
    rw [List.map_map]
    exact List.map_id _
  refine ⟨f a.2,cs.map f,⟨h.mark x hx.1,hm,?_,?_⟩,?_⟩
  · rwa [← hd]
  · rw [← hd]
    refine ⟨merge hl hc,?_⟩
    intro p hmem
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hmem
    exact ⟨(hp k hk).2.1,(hp k hk).1⟩
  · rw [← hd, model, build_cost hn h.inc h.bound hl (fun j hj => (hp j hj).1)]

theorem unpack (hn : 0 < n) (h : Valid X a b cs) {x : Fin (n+1) → ℝ}
    (hx : (model X a b cs).Fits x) :
    ∃ t m, Realizes X a b cs t m ∧ loss ramp n (t :: (m ++ [b])) ≤ (model X a b cs).cost x := by
  obtain ⟨t,m,hm,he⟩ := unpack_exact hn h hx
  exact ⟨t,m,hm,he.le⟩

end LinearZero.Cone.Graph.Run
