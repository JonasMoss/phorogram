module

public import OneCount.Flip

/-!
# One number of bins, if there are no free cuts

`oneNumber_of`: if no best core has a free cut (`NoFreeCut`), then all best histograms have the same
number of bins, with a probability that tends to one. Take a shared knot at some place inside of
`D`. `left_count` compares the bins on its left, and by reflection the bins on its right.
-/

open MeasureTheory Set Filter TameBins
open scoped Topology
noncomputable section
@[expose] public section
namespace OneCount
open FreeCuts (Knot below)
open Gap (IsBest IsCore cells)
open OracleCount.LineCount (LWHP)
open TameBins.Edge.Move (fD fk flip)

variable {f : ℝ → ℝ} {D : Set ℝ} {b : ℝ}

/-- **No free cuts.** For a plain density, with a probability that tends to one no best core has two
neighbouring occupied bins with the same height and the same mean of `f`. -/
def NoFreeCut : Prop := ∀ (f : ℝ → ℝ) (D : Set ℝ), Plain f D → LWHP f fun _ X => NoFree f D X

/-- Two best cores have the same number of bins on the left of a shared knot. -/
theorem left_half (h : Plain f D) (hN : LWHP f fun _ X => NoFree f D X) (hb : b ∈ interior D) :
    LWHP f fun _ X => ∀ u z v u' v', z.1 ∈ interior D → z.1 ≤ b →
      IsBest f D X (u ++ z :: v) → IsBest f D X (u' ++ z :: v') →
        leftCount u z = leftCount u' z := by
  have hf := h.shape.density
  refine ((left_likely h hb).and (hN.and (LWHP.of_ae fun n =>
    equal_edges hf h.domain.interval h.cont n))).transfer ?_
  filter_upwards [eventually_gt_atTop 0] with n hn X ⟨hO, hN, hE⟩ u z v u' v' hz hzb hs hs'
  exact left_count hf.integrable h.domain.interval hn hE hN hO u z v u' v' hs hs' hzb
    (hE u z v u' v' hz hs hs')

/-- **One number of bins, if there are no free cuts.** -/
theorem oneNumber_of (hN : NoFreeCut) : OneNumber := by
  intro f D h
  have hf := h.shape.density
  have hD := h.domain.interval
  obtain ⟨c, hc, -⟩ := left_end h
  obtain ⟨B, hB, cB⟩ := exists_right hc
  have hI := Icc_interior hD hc hB
  obtain ⟨Z, hZ⟩ := exists_parts h
  obtain ⟨p, q, cp, pq, qB, hcv⟩ := hZ.exists_curved cB
    (Ioo_subset_Icc_self.trans (hI.trans interior_subset))
  have h' := plain_flip h
  have hc' : (0 - c) ∈ interior (fD 0 D) := by
    rw [interior_flip]; simpa [fD] using hc
  have main : LWHP f fun _ X => least f D X = greatest f D X := by
    refine ((obs_likely hf h.domain hcv le_rfl pq le_rfl).and ((left_half h (hN f D h) hB).and
      (likely_flip hf (left_half h' (hN _ _ h') hc')))).transfer ?_
    filter_upwards [eventually_gt_atTop 0] with n hn X ⟨⟨i, hi, hi'⟩, hL, hR⟩
    have hz : X i ∈ interior D := hI ⟨cp.trans hi.1.le, hi.2.le.trans qB⟩
    -- all best cores have the same number of bins
    have same {s s' : List Knot} (hs : IsBest f D X s) (hs' : IsBest f D X s') :
        (cells n s).length = (cells n s').length := by
      obtain ⟨u, v, rfl⟩ := List.append_of_mem (hi' s hs)
      obtain ⟨u', v', rfl⟩ := List.append_of_mem (hi' s' hs')
      have le {u v : List Knot} {z : Knot} (hs : IsBest f D X (u ++ z :: v)) :
          ∀ y ∈ z :: v, y.2 ≤ n := fun y hy =>
        Edge.Move.core_le hs.1 (List.mem_append_right _ hy)
      have e1 := hL _ _ _ _ _ hz (hi.2.le.trans qB) hs hs'
      have e2 := hR _ _ _ _ _ (by rw [interior_flip]; simpa [fD, fk] using hz)
        (by simp only [fk]; linarith [hi.1]) (best_flip' hs) (best_flip' hs')
      rw [rightCount_flip (le hs), rightCount_flip (le hs')] at e2
      have : ((cells n (u ++ (X i, below X (X i)) :: v)).length : ℝ) =
          (cells n (u' ++ (X i, below X (X i)) :: v')).length := by
        rw [cells_count, cells_count, e1, e2]
      exact_mod_cast this
    have sub : (List.length '' best f D X).Subsingleton := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨s, hs, rfl⟩ := Gap.exists_core hf h.domain.closed hn ha
      obtain ⟨s', hs', rfl⟩ := Gap.exists_core hf h.domain.closed hn hb
      exact same hs hs'
    rw [least, greatest]
    rcases sub.eq_empty_or_singleton with e | ⟨k, e⟩ <;> simp [e]
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp main
  rw [ENNReal.toReal_zero] at this
  exact this

end OneCount
