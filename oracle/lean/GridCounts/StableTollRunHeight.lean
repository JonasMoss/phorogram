module
public import GridCounts.StableTollMidSplit
public import GridCounts.StableRefineCharge
public import GridCounts.StableTollReach
import Mathlib.Tactic

/-! # An expensive stretch forces height separation on every edge

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the competing edge covering the reference midpoint. Insertion at
any of the four endpoints inside the opposite edge controls the offset.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {G : ℕ → ℝ} {j K i a b d m n : ℕ} {C : ℝ}
variable {S : Set ℝ} {l r v H D e : ℝ} {x : ℕ → ℝ} {W : ℝ → ℝ}
variable {p s : ℕ} {y : ℕ → ℝ}
variable {F : ℝ → ℝ → ℝ} {k : ℕ}
variable {ρ M : ℝ}

/-- A small gap on even one reference edge would give a cheap return.
The crossing competitor may have any bin count and any widths. -/
theorem tollReach.height {P : ℝ} (h : tollReach S W x j i d b v P) (hx : Route S 0 r x j)
    (ox : BestPath S (fee W id 0) x j) (hs : (S ∩ Icc 0 r).Finite)
    (hia : i ≤ a) (had : a < d)
    (hy : Route S 0 (x b) y m) (oy : BestPath S (fee W id v) y m)
    (hv : v ≤ P/2)
    (hh : 16*H^2 ≤ P*(x (a+1)-x a)) :
    ∃ z ∈ Icc (x a) (x (a+1)), H < |rampHeight W x j z - rampHeight W y m z| := by
  by_contra! hf
  have hp := h.pos
  have hab := had.trans h.next
  have hj := h.last
  have ha : a < j := hab.trans_le hj
  have hxab := hx.inc a ha
  let t := (x a+x (a+1))/2
  have ht : t ∈ Icc (x a) (x (a+1)) := by
    unfold t
    exact ⟨by linarith only [hxab],by linarith only [hxab]⟩
  obtain ⟨k,hk,hl,hr⟩ := hy.reveal_bracket ((hx.site ha.le).2.1.trans ht.1)
    (lt_of_lt_of_le (show t < x (a+1) by unfold t; linarith only [hxab])
      (hx.mono.monotoneOn ha hj hab))
  have hxy := ht.1.trans_lt hr
  have hyx : y k < x (a+1) := hl.trans_lt (by unfold t; linarith only [hxab])
  apply (h.cross hx hs hia had hy oy hk hxy hyx).not_ge
  apply toll_mid_bound hxab (hy.inc k hk) hl hr.le hp hh
  · intro z hz hz₁ hz₂
    have hm : z ∈ S := by
      rcases hz with rfl|rfl
      · exact hy.mem k hk.le
      · exact hy.mem _ hk
    have h₁ := ox.splitSurplus_nonneg ha hm hz₁ hz₂
    have h₂ := hf z ⟨hz₁,hz₂⟩
    rw [hx.rampHeight_chord W ha hz₁ hz₂] at h₂
    have he : rampHeight W y m z = W z := by
      rcases hz with rfl|rfl
      · exact hy.rampHeight_knot W hk.le
      · exact hy.rampHeight_knot W hk
    rw [he,abs_sub_comm] at h₂
    exact (sub_nonneg.mp h₁).trans h₂
  · intro z hz hz₁ hz₂
    obtain ⟨d,hd,hd',rfl⟩ : ∃ d, a ≤ d ∧ d ≤ a+1 ∧ x d = z := by
      rcases hz with rfl|rfl
      · exact ⟨a,le_rfl,a.le_succ,rfl⟩
      · exact ⟨_,a.le_succ,le_rfl,rfl⟩
    have hdj := hd'.trans ha
    have hpin : P < pinToll S 0 (x d) (x b) (fee W id v) :=
      h.pin hx hs (hia.trans hd) (hd'.trans had)
    have hm := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc
      (le_refl 0) (hx.site hj).2.2))
    have h₁ := hx.pinToll_exchange hs ⟨d,hdj,rfl⟩ ⟨b,hj,rfl⟩ hy
      (show pathCost (fee W id v) y 0 m ≤ segmentValue S 0 (x b) (fee W id v)+0 by
        rw [hy.optimum_cost hm oy,add_zero]) k.le_succ hk hz₁ hz₂
    rw [pathCost_single,tollSplit_fee W v hz₁ hz₂] at h₁
    have h₂ := hf _ ⟨hx.mono.monotoneOn ha.le hdj hd,hx.mono.monotoneOn hdj ha hd'⟩
    rw [hx.rampHeight_knot W hdj,hy.rampHeight_chord W hk hz₁.le hz₂.le] at h₂
    have hv' : v ≤ P/2 := hv
    exact ⟨by linarith only [hpin,h₁,hv'],h₂⟩
  · have he := hf t ht
    rw [hx.rampHeight_chord W ha ht.1 ht.2,hy.rampHeight_chord W hk hl hr.le] at he
    exact he

theorem tollRun.height (h : tollRun S W x j K i b v C D ρ) (hx : Route S 0 r x j)
    (ox : BestPath S (fee W id 0) x j) (hs : (S ∩ Icc 0 r).Finite) (hC : 0 < C) (hρ : 0 < ρ)
    (hia : i ≤ a) (hspan : (↑(a+1-i):ℝ) ≤ ρ*(↑(b-i)+K))
    (hy : Route S 0 (x b) y m) (oy : BestPath S (fee W id v) y m)
    (hv : v ≤ C/64*(↑(b-i)+K))
    (hh : 16*H^2 ≤ C/32*(↑(b-i)+K)*(x (a+1)-x a)) :
    ∃ z ∈ Icc (x a) (x (a+1)), H < |rampHeight W x j z - rampHeight W y m z| := by
  exact (h.reach hx hs hC hρ (Nat.le_succ_of_le hia) hspan).height
    hx ox hs hia (Nat.lt_succ_self a) hy oy (by linarith only [hv]) hh

end OracleCount.GridCone
