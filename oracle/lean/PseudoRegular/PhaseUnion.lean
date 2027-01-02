module

public import PseudoRegular.PhaseBoxes
public import PseudoRegular.PhaseThreshold
public import PseudoRegular.QuadRun
import Mathlib.Tactic

open MeasureTheory Filter Real
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

/-- Sharp simultaneous threshold for any set of near-optimal representatives
with the phase-cover cardinality. -/
theorem phase_union {a b A : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ L : ℝ in atTop, ∀ δ : ℝ, 0 < δ → ∀ m j : ℕ,
      ∀ S : Finset (ScanRun m j), (S.card:ℝ) ≤ L^(3/4+ε) → (∀ r ∈ S, r.nearBand δ L A) →
      ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussLaw.real E ≤ b ∧
      ∀ g ∉ E, ∀ r ∈ S, r.noise δ g ≤ √(binRate*r.len δ*log (1+r.len δ)) + a*√(L*log L) := by
  obtain ⟨ε,he,ht⟩ := phase_threshold ha
  refine ⟨ε,he,?_⟩
  filter_upwards [ht,near_energy hA he,eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop (-log b/ε))] with L hT hE hl hh
  intro δ hd m j S hs hr
  let u := (3/4+2*ε)*log L
  let V := fun r : ScanRun m j => (binRate/3+ε)*r.len δ
  let bad := fun r : ScanRun m j => {g | 2*√(V r*u)+2*5*u ≤ r.noise δ g}
  have hx := log_pos hl
  have hu : 0 < u := by unfold u; positivity
  have hl' : 0 < L := zero_lt_one.trans hl
  have hp (r) (h : r ∈ S) : gaussLaw.real (bad r) ≤ exp (-u) := by
    have hv := binRate_pos
    have hlr := hl'.trans_le (hr r h).1
    exact r.noise_tail hd (by unfold V; positivity)
      (hE δ hd m j r (hr r h).1 (hr r h).2.2) hu
  refine ⟨⋃ r ∈ S, bad r,?_,?_,?_⟩
  · exact S.measurableSet_biUnion (fun r _ =>
      measurableSet_le measurable_const (r.noise_continuous δ).measurable)
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ hp).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans ?_
    rw [rpow_def_of_pos hl',← exp_add,← Real.le_log_iff_exp_le hb]
    unfold u
    linarith [(div_le_iff₀ he).mp hh]
  intro g hg r h
  have hn : g ∉ bad r := fun ht => hg (Set.mem_iUnion₂.mpr ⟨r,h,ht⟩)
  exact (le_of_not_ge hn).trans (hT _ (hr r h).1 (hr r h).2.1)

end OracleCount.PseudoRegular
