module

public import PseudoRegular.PhaseChain
public import PseudoRegular.PhaseBudget
public import PseudoRegular.PhaseSlack
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk


/-- Uniform sharp probability bound for all near-optimal moving runs. -/
theorem near_scan : NearScan := by
  intro A a b hA ha hb
  have hv := binRate_pos
  let B := 1+2*binRate
  have hB : 1 ≤ B := by unfold B; linarith
  have hB' : binRate ≤ B := by unfold B; linarith
  have hB0 := zero_lt_one.trans_le hB
  have ha' : 0 < a/2 := by positivity
  have hb' : 0 < b/3 := by positivity
  obtain ⟨h,hh,hs⟩ := phase_slack hB0 ha'
  obtain ⟨ε,he,hu⟩ := phase_union ha' hb' hA
  let e := min ε (1/4)
  have he' : 0 < e := by unfold e; positivity
  have hh' : 0 < h/4 := by positivity
  filter_upwards [hs,hu,phase_freq_bound hA,phase_budget hB hb',phase_boxes hA hh' he',
    eventually_gt_atTop 1,eventually_ge_atTop (4/(110*h*B))] with L hsl hun hf hbL hbox hl hl'
  intro δ hd m j _
  let S := fun r : ScanRun m j => r.nearBand δ L A
  have hL := zero_lt_one.trans hl
  obtain ⟨N,f,hn,hc⟩ := hbox δ hd m j
  obtain ⟨T,p,ht,hts,hp⟩ := phase_select S f
  have ht' : (T.card:ℝ) ≤ L^(3/4+e) := (Nat.cast_le.mpr ht).trans hn
  have ht1 : (T.card:ℝ) ≤ L^(3/4+ε) := ht'.trans
    (rpow_le_rpow_of_exponent_le hl.le (by unfold e; linarith [min_le_left ε (1/4)]))
  obtain ⟨E,hm,hE,hg⟩ := hun δ hd m j T ht1 hts
  obtain ⟨hu',hk,hk'⟩ := hbL
  have ht2 : (T.card:ℝ) ≤ phaseNetSize B L := by
    refine ht'.trans (le_trans ?_ hk)
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hl.le (by
      norm_num; unfold e; linarith [min_le_right ε (1/4)])
  have hfr := hf δ hd m j
  obtain ⟨U,F,hU,_,hmF,hF,hgF⟩ := phase_chain hd hl.le hB hB' hu' S
    (fun r hr => ⟨hr.2.1,hfr r hr⟩)
  obtain ⟨G,hmG,hG,hgG⟩ := phase_pairs U T hd
    (show 0 < 110*h*B*L by positivity) (zero_lt_one.trans_le hu')
  have hG' : gaussLaw.real G ≤ b/3 := by
    refine hG.trans (le_trans ?_ hk')
    rw [sq]
    have hk0 := (sq_nonneg L).trans hk
    gcongr
  refine ⟨E ∪ F ∪ G,(hm.union hmF).union hmG,?_,ae_of_all _ fun g hgood r h1 h2 h3 => ?_⟩
  · have hF' := hF.trans hk'
    linarith [measureReal_union_le (μ := gaussLaw) E F,measureReal_union_le (μ := gaussLaw) (E ∪ F) G]
  have hr : S r := ⟨h1,h2,h3⟩
  obtain ⟨s,hUs,hrs,hs'⟩ := hgF g (fun e => hgood (.inl (.inr e))) r hr
  obtain ⟨htp,hpr⟩ := hp r hr
  have hpt := hts (p r) htp
  obtain ⟨hc1,hc2,hc3,hc4⟩ := hc r (p r) hr hpt hpr
  have hd' := phase_distance r (p r) hd hl.le hB hB' hh' h2 hpt.2.1 (hfr r hr) (hfr _ hpt)
    hc1 hc2 hc3 hc4
  have hdist : s.distance (p r) δ ≤ 110*h*B*L := by
    refine (s.distance_triangle r (p r) δ).trans ?_
    rw [s.distance_symm]
    linarith only [hrs,hd',(div_le_iff₀ (by positivity : 0 < 110*h*B)).mp hl']
  have huG := hgG g (fun e => hgood (.inr e)) s hUs (p r) htp hdist
  have heG := hg g (fun e => hgood (.inl (.inl e))) _ htp
  have hsl' := hsl _ _ h1 h2 hpt.1 hpt.2.1 (hc2.trans (by nlinarith))
  linarith only [hs',huG,heG,hsl']

end OracleCount.PseudoRegular
