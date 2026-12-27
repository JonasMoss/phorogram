module

public import LinearZero.RampBox

/-!
# Testing a run by its interval midpoints

Two different counts have ordered closed intervals. The largest point
for the lower count can coincide with the smallest point for the larger
count. A strict witness rules out the only obstruction at the midpoints,
namely two coincident singleton intervals.
-/

noncomputable section
@[expose] public section
namespace LinearZero.Cone.Graph.Run
open FreeCuts Rigid Set

variable {n : ℕ} {X : Fin n → ℝ} {a b p q : Knot} {cs : List ℕ}

def mid (X : Fin n → ℝ) (a b : Knot) := point X a b (fun _ => 1/2)

theorem ordered {i j : ℕ} (h : i < j) (hi : (locus X a b i).Nonempty)
    (hj : (locus X a b j).Nonempty) :
    sSup (locus X a b i) ≤ sInf (locus X a b j) := by
  have hl := ((locus_compact X a b i).sSup_mem hi).2.1.1
  have hr := ((locus_compact X a b j).sInf_mem hj).2.1.2
  exact le_of_not_gt fun he => h.not_ge (hr.trans ((upto_le_below X he).trans hl))

theorem mid_lt (hp : p.1 ∈ locus X a b p.2) (hq : q.1 ∈ locus X a b q.2)
    (hc : p.2 < q.2) (ht : p.1 < q.1) : (mid X a b p.2).1 < (mid X a b q.2).1 := by
  have h := ordered hc ⟨_,hp⟩ ⟨_,hq⟩
  have h₁ := csInf_le (locus_compact X a b p.2).bddBelow hp
  have h₂ := le_csSup (locus_compact X a b q.2).bddAbove hq
  dsimp only [mid,point]
  linarith

private theorem chain_mid {s : List Knot}
    (hc : s.IsChain (fun p q => p.2 < q.2))
    (ht : s.IsChain (fun p q => p.1 < q.1 ∧ p.2 ≤ q.2))
    (hl : ∀ p ∈ s, p.1 ∈ locus X a b p.2) :
    (s.map (mid X a b ∘ Prod.snd)).IsChain (fun p q => p.1 < q.1 ∧ p.2 ≤ q.2) := by
  induction s with
  | nil => simp
  | cons p s ih =>
    cases s with
    | nil => simp
    | cons q s =>
      rw [List.isChain_cons_cons] at hc ht
      rw [List.map_cons,List.map_cons,List.isChain_cons_cons]
      refine ⟨⟨mid_lt (hl p (by simp)) (hl q (by simp)) hc.1 ht.1.1, hc.1.le⟩,?_⟩
      exact ih hc.2 ht.2 (fun r hr => hl r (List.mem_cons_of_mem _ hr))

/-- This finite test uses a single explicitly specified placement. -/
theorem valid_iff_mid :
    Valid X a b cs ↔ Realizes X a b cs (mid X a b a.2) (cs.map (mid X a b)) := by
  refine ⟨fun h => ?_,fun h => ⟨_,_,h⟩⟩
  have hx : (fun _ : Fin (n+1) => (1:ℝ)/2) ∈ box _ := by
    constructor <;> intro i <;> norm_num
  have hp (k) (hk : k ∈ a.2 :: (cs ++ [b.2])) : (mid X a b k).1 ∈ locus X a b k :=
    point_mem hx (h.nonempty k hk)
  have hb : mid X a b b.2 = b := Prod.ext ((hp b.2 (by simp)).2.2.1 rfl) rfl
  have hd : (a.2 :: (cs ++ [b.2])).map (mid X a b) =
      mid X a b a.2 :: (cs.map (mid X a b) ++ [b]) := by simp [hb]
  refine ⟨h.mark _ hx,?_,?_,?_⟩
  · rw [List.map_map]
    exact List.map_id _
  · rw [← hd,List.isChain_map]
    exact h.inc
  · rw [← hd]
    constructor
    · obtain ⟨t,m,hm⟩ := h
      rw [← hm.counts,List.map_map]
      exact chain_mid hm.2.2.1 hm.2.2.2.chain hm.locus
    · intro p hmem
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hmem
      exact ⟨(hp k hk).2.1,(hp k hk).1⟩

theorem Valid.mid_fits (h : Valid X a b cs) :
    (model X a b cs).Fits (fun _ => 1/2) := by
  refine (build_fits h.inc h.bound).mpr ⟨?_,?_⟩
  · constructor <;> intro i <;> norm_num
  · have hb : mid X a b b.2 = b := by
      have hx : (fun _ : Fin (n+1) => (1:ℝ)/2) ∈ box _ := by
        constructor <;> intro i <;> norm_num
      exact Prod.ext ((point_mem hx (h.nonempty b.2 (by simp))).2.2.1 rfl) rfl
    change ((a.2 :: (cs ++ [b.2])).map (mid X a b)).IsChain _
    simp only [List.map_cons,List.map_append,List.map_nil,hb]
    exact (valid_iff_mid.mp h).2.2.2.chain.imp fun _ _ e => e.1

end LinearZero.Cone.Graph.Run
