module

public import RegularSecond.Counter.LineDefs
public import RegularSecond.LineValues.Main
public import RegularSecond.LineFormula.Hindsight

/-! # Vanishing normalized hindsight gain along low swings

The same low swings work for every admissible family on both domains.
Compact support supplies the log moment needed for the gain formula. -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open LineFormula

theorem of_swings {f v : ℝ → ℝ} (hf : ∀ Ω ∈ lineDomains, LineH1 Ω f v) (hs : HasCompactSupport f)
    (hw : LineValues.Swings f v LineValues.Low) :
    ∀ Ω ∈ lineDomains, ∀ G ∈ lineFamilies Ω,
      MapClusterPt 0 atTop (fun n => gain G f n / lineScale f v n) := by
  intro Ω hΩ G hG
  have H := hf Ω hΩ
  refine (gainValue_of_formula formula_line).clusterPt hΩ H hG
    (.inl (LineValues.logMoment_of_compact H.integrable hs (by norm_num))) ?_
  rw [mapClusterPt_iff_frequently]
  intro s hs'
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hs'
  have lo := LineValues.often_low hw hΩ H (fun _ _ _ => rfl) hG (half_pos hε)
  refine (lo.and_eventually (H.value_facts hΩ hG (half_pos hε))).mono ?_
  rintro n ⟨hn, _, _, hn0, _⟩
  apply hsub
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

end OracleCount.RegularSecond.Counter
