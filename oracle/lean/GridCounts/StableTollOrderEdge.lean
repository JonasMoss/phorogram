module
public import GridCounts.StableTollOrderMeet
import Mathlib.Tactic

/-! # Expensive exchanges exclude every chord meeting

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At either reference endpoint, the return cost exceeds the price of one bin.
This rules out a profitable unpriced split of a signed edge there.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {j K i a b d m k : ℕ} {C r v D ρ : ℝ}
    {S : Set ℝ} {x y : ℕ → ℝ} {W : ℝ → ℝ}

/-- A positive exchange charge forbids meetings, including a shared end
or a crossing with arbitrarily short overlap. -/
theorem tollReach.no_meet {P : ℝ} (h : tollReach S W x j i d b v P) (hx : Route S 0 r x j)
    (ox : BestPath S (fee W id 0) x j) (hs : (S ∩ Icc 0 r).Finite)
    (hia : i ≤ a) (had : a < d)
    (hy : Route S 0 (x b) y m) (oy : BestPath S (fee W id v) y m)
    (hv : v ≤ P) (hk : k < m) :
    ¬ visitMeet W (x a) (x (a+1)) (y k) (y (k+1)) := by
  have hab := lt_of_le_of_lt (show a+1 ≤ d from had) h.next
  have hj := h.last
  have ha : a < j := by omega
  intro hmeet
  obtain ⟨hl,hr⟩ := hmeet.overlap (hx.inc a ha) (hy.inc k hk)
  have hfee := h.cross hx hs hia had hy oy hk hl hr
  have hp := h.pos
  apply (lt_trans (by positivity) hfee).not_ge
  apply hmeet.fee_nonpos
  · intro z hz hz₁ hz₂
    have hm : z ∈ S := by
      rcases hz with rfl|rfl
      · exact hy.mem k hk.le
      · exact hy.mem _ hk
    exact ox.visit_split (e:=0) (f:=0) ha hm hz₁ hz₂ (by ring) (by ring) (by ring)
  intro z hz hz₁ hz₂
  obtain ⟨d,hd,hd',rfl⟩ : ∃ d, a ≤ d ∧ d ≤ a+1 ∧ x d = z := by
    rcases hz with rfl|rfl
    · exact ⟨a,le_rfl,a.le_succ,rfl⟩
    · exact ⟨_,a.le_succ,le_rfl,rfl⟩
  have hpin := h.pin hx hs (hia.trans hd) (hd'.trans had)
  have hm := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc
    (le_refl 0) (hx.site hj).2.2))
  have h₁ := hx.pinToll_exchange hs ⟨d,hd'.trans ha,rfl⟩ ⟨b,hj,rfl⟩ hy
    (show pathCost (fee W id v) y 0 m ≤ segmentValue S 0 (x b) (fee W id v)+0 by
      rw [hy.optimum_cost hm oy,add_zero]) k.le_succ hk hz₁ hz₂
  rw [pathCost_single] at h₁
  replace h₁ := hpin.trans_le h₁
  rw [← fee_splitGain W hz₁ hz₂]
  unfold fee at h₁ ⊢
  linarith only [h₁,hv]

theorem tollRun.no_meet (h : tollRun S W x j K i b v C D ρ) (hx : Route S 0 r x j)
    (ox : BestPath S (fee W id 0) x j) (hs : (S ∩ Icc 0 r).Finite) (hC : 0 < C) (hρ : 0 < ρ)
    (hia : i ≤ a) (hspan : (↑(a+1-i):ℝ) ≤ ρ*(↑(b-i)+K))
    (hy : Route S 0 (x b) y m) (oy : BestPath S (fee W id v) y m)
    (hv : v ≤ C/32*(↑(b-i)+K)) (hk : k < m) :
    ¬ visitMeet W (x a) (x (a+1)) (y k) (y (k+1)) := by
  exact (h.reach hx hs hC hρ (Nat.le_succ_of_le hia) hspan).no_meet
    hx ox hs hia (Nat.lt_succ_self a) hy oy hv hk

/-- The gap stays nonzero throughout an entire closed reference edge. -/
theorem tollReach.edge_ne {P : ℝ} (h : tollReach S W x j i d b v P) (hx : Route S 0 r x j)
    (ox : BestPath S (fee W id 0) x j) (hs : (S ∩ Icc 0 r).Finite)
    (hia : i ≤ a) (had : a < d)
    (hy : Route S 0 (x b) y m) (oy : BestPath S (fee W id v) y m)
    (hv : v ≤ P)
    {t : ℝ} (ht : t ∈ Icc (x a) (x (a+1))) :
    rampHeight W x j t ≠ rampHeight W y m t := by
  have hab := lt_of_le_of_lt (show a+1 ≤ d from had) h.next
  have hj := h.last
  have ha : a < j := by omega
  have hxa := hx.inc a ha
  have h₀ := (hx.site ha.le).2.1.trans ht.1
  have hb := ht.2.trans_lt (hx.mono ha hj hab)
  have hcover : ∃ k < m, y k ≤ t ∧ t ≤ y (k+1) ∧ x a < y (k+1) ∧ y k < x (a+1) := by
    obtain ⟨k,hk,hl,hr⟩ := hy.reveal_bracket h₀ hb
    rcases lt_or_eq_of_le (hl.trans ht.2) with hlt|he
    · exact ⟨k,hk,hl,hr.le,ht.1.trans_lt hr,hlt⟩
    have hk₀ : 0 < k := Nat.pos_of_ne_zero fun he₀ => by
      rw [he₀,hy.left] at he
      exact ((hx.site ha.le).2.1.trans_lt hxa).ne he
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀.ne'
    have hy' := hy.inc k (Nat.lt_of_succ_lt hk)
    exact ⟨k,Nat.lt_of_succ_lt hk,hy'.le.trans hl,ht.2.trans_eq he.symm,
      hxa.trans_eq he.symm,hy'.trans_eq he⟩
  obtain ⟨k,hk,hl,hr,hxy,hyx⟩ := hcover
  rw [hx.rampHeight_chord W ha ht.1 ht.2,hy.rampHeight_chord W hk hl hr]
  intro he
  exact h.no_meet hx ox hs hia had hy oy hv hk
    (visitMeet.of_chord_eq hxa (hy.inc k hk) hxy hyx ht.1 ht.2 hl hr he)

theorem tollRun.edge_ne (h : tollRun S W x j K i b v C D ρ) (hx : Route S 0 r x j)
    (ox : BestPath S (fee W id 0) x j) (hs : (S ∩ Icc 0 r).Finite) (hC : 0 < C) (hρ : 0 < ρ)
    (hia : i ≤ a) (hspan : (↑(a+1-i):ℝ) ≤ ρ*(↑(b-i)+K))
    (hy : Route S 0 (x b) y m) (oy : BestPath S (fee W id v) y m)
    (hv : v ≤ C/32*(↑(b-i)+K))
    {t : ℝ} (ht : t ∈ Icc (x a) (x (a+1))) :
    rampHeight W x j t ≠ rampHeight W y m t := by
  exact (h.reach hx hs hC hρ (Nat.le_succ_of_le hia) hspan).edge_ne
    hx ox hs hia (Nat.lt_succ_self a) hy oy hv ht

end OracleCount.GridCone
