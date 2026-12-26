module
public import Penalised.FastScanCell
import Mathlib.Tactic

/-! Uniform estimates in physical coordinates. A trimmed scan admits
an upper bound anywhere in the cell. A minimum separated from both
cell boundaries gives a lower bound for the untrimmed scan. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanEnvelope
open Filter Topology Set Real ScanBlocks ScanRebuild ScanRescale

def good (T L V : ℝ) (p : Mark) : Prop :=
  p.2.2 ∈ Icc 0 T ∧ ‖scaledEnds L 0 p.1 p.2.1‖ ≤ V

def inside (T L B V : ℝ) (p : Mark) : Prop :=
  good T L V p ∧ B ≤ L*p.2.2 ∧ B ≤ L*(T-p.2.2)

theorem good_meas (T L V : ℝ) : MeasurableSet {p | good T L V p} := by
  change MeasurableSet ({p : Mark | p.2.2 ∈ Icc 0 T} ∩
    {p | ‖scaledEnds L 0 p.1 p.2.1‖ ≤ V})
  refine MeasurableSet.inter ?_ ?_
  · exact measurable_snd.snd measurableSet_Icc
  exact measurableSet_le (by unfold scaledEnds ScanJoin.axis; fun_prop) measurable_const

theorem inside_meas (T L B V : ℝ) : MeasurableSet {p | inside T L B V p} := by
  change MeasurableSet ({p | good T L V p} ∩
    ({p : Mark | B ≤ L*p.2.2} ∩ {p | B ≤ L*(T-p.2.2)}))
  refine (good_meas T L V).inter (MeasurableSet.inter ?_ ?_)
  all_goals exact measurableSet_le measurable_const (by fun_prop)

private theorem sub {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n) :
    ∃ ns : ℕ → ℕ, Tendsto ns atTop atTop ∧ ∀ n, P (ns n) :=
  subseq_forall_of_frequently (p := P) tendsto_id h

variable {L x C B V : ℕ → ℝ} {c a b : ℝ}

private theorem norm_small (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => V n / B n) atTop (𝓝 0))
    {v : ℕ → ScanPin.Ends} (he : ∀ n, ‖v n‖ ≤ V n) :
    Tendsto (fun n => ‖v n‖ / B n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv ?_ ?_
  · filter_upwards [hb.eventually (eventually_ge_atTop 0)] with n hn
    exact div_nonneg (norm_nonneg _) hn
  filter_upwards [hb.eventually (eventually_ge_atTop 0)] with n hn
  exact div_le_div_of_nonneg_right (he n) hn

theorem upper (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0)) (hc : 0 < c)
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => V n / B n) atTop (𝓝 0)) (hconstant : 16*cStar/c^2 < b) :
    ∀ᶠ n in atTop, ∀ T o : ℝ, 0 ≤ o → ∀ p : Mark, good T (L n) (V n) p →
      (ScanCell.mass T (L n) (x n) o (C n) (B n) p).toReal ≤ b * rare (x n) := by
  by_contra h
  have hf := not_eventually.mp h
  push Not at hf
  obtain ⟨ns,hns,hn⟩ := sub hf
  choose T o ho hbad using hn
  choose p hp hfail using hbad
  let z := fun n => o n + (p n).2.2
  let S := fun n => L (ns n) * (p n).2.2
  let D := fun n => L (ns n) * (T n - (p n).2.2)
  let v := fun n => scaledEnds (L (ns n)) 0 (p n).1 (p n).2.1
  have hz : ∀ᶠ n in atTop, 0 ≤ S n ∧ S n ≤ L (ns n) * z n := by
    filter_upwards [(hL.comp hns).eventually (eventually_ge_atTop 0)] with n hL'
    exact ⟨mul_nonneg hL' (hp n).1.1,
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (ho n)) hL'⟩
  have he := norm_small (V := V ∘ ns) (v := v) (hb.comp hns) (hv.comp hns) (fun n => (hp n).2)
  have hu := ScanCore.all_positions (z := z) (S := S) (T := D) (v := v)
    (hL.comp hns) (hx.comp hns) (hs.comp hns) hc (hC.comp hns) (hb.comp hns) hz he hconstant
  obtain ⟨n,hu',hL',hb'⟩ := (hu.and (((hL.comp hns).eventually (eventually_gt_atTop 0)).and
    ((hb.comp hns).eventually (eventually_ge_atTop 0)))).exists
  have h := hfail n
  simp only [Function.comp_apply] at hL' hb' hu'
  rw [ScanCell.mass_eq hL' hb' (hp n).1] at h
  exact (not_lt.mpr ((div_lt_iff₀ (show 0 < rare (x (ns n)) from exp_pos _)).mp hu').le) h

theorem lower (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0)) (hc : 0 < c)
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => V n / B n) atTop (𝓝 0)) (hconstant : a < 16*cStar/c^2) :
    ∀ᶠ n in atTop, ∀ T o : ℝ, 0 ≤ o → ∀ p : Mark, inside T (L n) (B n) (V n) p →
      a * rare (x n) ≤ (ScanCell.mass T (L n) (x n) o (C n) 0 p).toReal := by
  by_contra h
  have hf := not_eventually.mp h
  push Not at hf
  obtain ⟨ns,hns,hn⟩ := sub hf
  choose T o ho hbad using hn
  choose p hp hfail using hbad
  let z := fun n => o n + (p n).2.2
  let S := fun n => L (ns n) * (p n).2.2
  let D := fun n => L (ns n) * (T n - (p n).2.2)
  let v := fun n => scaledEnds (L (ns n)) 0 (p n).1 (p n).2.1
  have hz : ∀ᶠ n in atTop, S n ≤ L (ns n) * z n := by
    filter_upwards [(hL.comp hns).eventually (eventually_ge_atTop 0)] with n hL'
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (ho n)) hL'
  have he := norm_small (V := V ∘ ns) (v := v) (hb.comp hns) (hv.comp hns)
    (fun n => (hp n).1.2)
  have hi := ScanCore.interior_of_half (L := L ∘ ns) (z := z) (S := S) (T := D)
    (v := v) (hb.comp hns) he hz (by
      filter_upwards [(hb.comp hns).eventually (eventually_ge_atTop 0)] with n hb'
      have hn : (B ∘ ns) n / 2 ≤ (B ∘ ns) n := by linarith
      exact ⟨hn.trans (hp n).2.1,hn.trans (hp n).2.2⟩)
  have hl := ScanTrim.lower (B := fun _ => 0) hi (hL.comp hns) (hx.comp hns)
    (hs.comp hns) hc (hC.comp hns) (by simpa using hi.left)
    (by simpa using hi.right) hconstant
  obtain ⟨n,hl',hL',hb'⟩ := (hl.and (((hL.comp hns).eventually (eventually_gt_atTop 0)).and
    ((hb.comp hns).eventually (eventually_ge_atTop 0)))).exists
  have h := hfail n
  simp only [Function.comp_apply] at hL' hb' hl'
  rw [ScanCell.mass_eq hL' le_rfl (hp n).1.1, ScanCore.inside (hb'.trans (hp n).2.1)
    (hb'.trans (hp n).2.2)] at h
  exact (not_lt.mpr ((lt_div_iff₀ (show 0 < rare (x (ns n)) from exp_pos _)).mp hl').le) h

end OracleCount.Penalised.Extreme.Fast.ScanEnvelope
