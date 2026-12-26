module

public import PseudoRegular.WindowBand
public import PseudoRegular.WindowUnion
public import PseudoRegular.WindowFee
public import PseudoRegular.WindowMoment
public import PseudoRegular.WindowDrop
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk


theorem WindowScan.excess (h : WindowScan) : WindowExcess := by
  intro ε he
  obtain ⟨c,hc,hfee⟩ := window_fee (ε/2) (by positivity)
  let η := ε/2*c^3/64
  have hn : 0 < η := by unfold η; positivity
  have heq : 64*η/c^3 = ε/2 := by unfold η; field_simp
  obtain ⟨C,hC⟩ := h η hn
  filter_upwards [hfee,window_moment η C hn,eventually_gt_atTop 1] with t hf hm ht
  have ht0 := zero_lt_one.trans ht
  have hp := log_pos ht
  intro δ hd m hm'
  obtain ⟨B,hi,hb,hj⟩ := hC δ hd m hm'
  refine ⟨B,hi,hb,?_⟩
  intro j hji
  let R := fun g (r : ScanRun m j) =>
    (r.gain δ B g - t - (binRate/2+ε/2)*log t/t*r.len δ)/r.len δ
  have hu := window_union (fun r : ScanRun m j => r.len δ) R hd
    (show 0 < log t/t^2 by positivity) (show 0 ≤ ε/2*log t/t by positivity)
    (fun r => r.bounds hd)
  have hu' : ∃ E : (ℕ → ℝ) → ℝ, Integrable E gaussLaw ∧
      (∫ g, E g ∂gaussLaw) ≤ ε/2*log t/t ∧ ∀ᵐ g ∂gaussLaw, ∀ r, R g r ≤ E g := by
    apply hu
    intro L hL
    obtain ⟨W,hw,hw',ha⟩ := hj j hji L hL
    let d := L*(c*(t+log t/t*L))^3
    have hdp : 0 < d := by unfold d; positivity
    refine ⟨fun g => W g ^ 4/d,hw.div_const d,fun g => by positivity,?_,?_⟩
    · rw [integral_div]
      have hdrop := window_drop hc ht hL hn
      rw [heq] at hdrop
      exact (div_le_div_of_nonneg_right
        (hw'.trans (mul_le_mul_of_nonneg_left (hm L hL) (sq_nonneg L))) hdp.le).trans hdrop
    filter_upwards [ha] with g hg
    intro r hl hr
    have hl' := hL.trans_le hl
    apply (div_le_iff₀ hl').mpr
    have hh : W g - c*(t+log t/t*r.len δ) ≤ W g ^ 4/d*r.len δ := window_pay hc ht hL hl
    linarith only [hh,hg r hl hr,hf _ hl']
  obtain ⟨E,hE,hE',ha⟩ := hu'
  refine ⟨fun g => E g + ε/2*log t/t,hE.add (integrable_const _),?_,?_⟩
  · rw [integral_add hE (integrable_const _),integral_const,probReal_univ,one_smul]
    rw [show ε*log t/t = ε/2*log t/t + ε/2*log t/t by ring]
    exact add_le_add hE' le_rfl
  filter_upwards [ha] with g hg
  intro i w q hw hq hi' hl hr
  let r : ScanRun m j := ⟨i,w,q,hw,hq,hi',hl,hr⟩
  have hh := (div_le_iff₀ (hd.trans_le (r.bounds hd).1)).mp (hg r)
  simp only [ScanRun.gain,ScanRun.len,r,div_eq_mul_inv] at hh ⊢
  linarith

theorem WindowScan.largePrice (h : WindowScan) : LargePrice :=
  largePrice_of_window_excess h.excess

end OracleCount.PseudoRegular
