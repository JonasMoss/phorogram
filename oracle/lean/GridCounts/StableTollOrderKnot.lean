module
public import GridCounts.StableTollOrderEdge
import Mathlib.Tactic

/-! # The exact height threshold at a disputed knot

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A shared knot costs zero to require. In the other case the split identity
gives a lower bound in terms of both distances to the bracketing edge ends.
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

/-- Even the first knot alone must lie strictly beyond the unpriced
splitting threshold. The excess in the squared height test is controlled
by the return charge minus one signed fee. -/
theorem tollRun.knot_gap (h : tollRun S W x j K i b v C D ρ) (hx : Route S 0 r x j)
    (hs : (S ∩ Icc 0 r).Finite) (hC : 0 < C) (hρ : 0 < ρ)
    (hid : i ≤ d) (hspan : (↑(d-i):ℝ) ≤ ρ*(↑(b-i)+K))
    (hy : Route S 0 (x b) y m) (oy : BestPath S (fee W id v) y m) :
    ∃ k < m, y k < x d ∧ x d < y (k+1) ∧
      (splitRadius (x d) (y k) (y (k+1)))^2 +
        (C/32*(↑(b-i)+K)-v) * ((x d-y k)*(y (k+1)-x d))/(y (k+1)-y k) <
        (rampHeight W x j (x d)-rampHeight W y m (x d))^2 := by
  have hlt : d-i < b-i := Nat.cast_lt.mp (hspan.trans_lt (h.span hx hs hC hρ))
  have hdb : d < b := by omega
  have hj := h.peak.2.1
  have hd := hdb.le.trans hj
  have hpos : 0 < b-i := Nat.sub_pos_of_lt h.next
  have hm := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc
    (le_refl 0) (hx.site hj).2.2))
  have he := hy.optimum_cost hm oy
  have hpin := h.pin hx hs hC hρ hid hspan
  have hab := hx.mono hd hj hdb
  obtain ⟨k,hk,hl,hr⟩ := hy.reveal_bracket (hx.site hd).2.1 hab
  have hl' : y k < x d := by
    refine lt_of_le_of_ne hl fun h' => ?_
    have hle := (hx.pinToll_min hs ⟨d,hd,rfl⟩ ⟨b,hj,rfl⟩ hab.le (fee W id v)).2
      (mem_routeCosts.mpr ⟨y,m,hy,⟨k,hk.le,h'⟩,rfl⟩)
    linarith only [hle,he,hpin,show 0 < C/32*(↑(b-i)+K) by positivity]
  have hc := hx.pinToll_exchange hs ⟨d,hd,rfl⟩ ⟨b,hj,rfl⟩ hy
    (show pathCost (fee W id v) y 0 m ≤ segmentValue S 0 (x b) (fee W id v)+0 by
      rw [he,add_zero]) k.le_succ hk hl' hr
  rw [pathCost_single,tollSplit_fee W v hl' hr] at hc
  refine ⟨k,hk,hl',hr,?_⟩
  rw [hx.rampHeight_knot W hd,hy.rampHeight_chord W hk hl hr.le,← lt_sub_iff_add_lt']
  have hbound : C/32*(↑(b-i)+K)-v < tollSplit W (y k) (x d) (y (k+1)) := by
    linarith only [hc,hpin]
  unfold tollSplit at hbound
  have h₁ := sub_pos.mpr hl'
  have h₂ := sub_pos.mpr hr
  have h₃ := sub_pos.mpr (hy.inc k hk)
  field_simp at hbound ⊢
  linarith only [hbound]

theorem tollRun.knot_ne (h : tollRun S W x j K i b v C D ρ) (hx : Route S 0 r x j)
    (hs : (S ∩ Icc 0 r).Finite) (hC : 0 < C) (hρ : 0 < ρ)
    (hid : i ≤ d) (hspan : (↑(d-i):ℝ) ≤ ρ*(↑(b-i)+K))
    (hy : Route S 0 (x b) y m) (oy : BestPath S (fee W id v) y m)
    (hv : v ≤ C/32*(↑(b-i)+K)) :
    rampHeight W x j (x d) ≠ rampHeight W y m (x d) := by
  obtain ⟨k,_,hl,hr,hg⟩ := h.knot_gap hx hs hC hρ hid hspan hy oy
  have h₁ := sub_pos.mpr hl
  have h₂ := sub_pos.mpr hr
  have h₃ := sub_pos.mpr (hl.trans hr)
  have h₄ := sub_nonneg.mpr hv
  intro he
  rw [he,sub_self,zero_pow (by decide : 2 ≠ 0)] at hg
  exact hg.not_ge (by positivity)

end OracleCount.GridCone
