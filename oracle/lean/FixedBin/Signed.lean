module

public import FixedBin.InteriorFits
public import FixedBin.SelectorLaw
import FixedBin.Marked
import FixedBin.FittedTest
import FixedBin.Zoom
import FixedBin.Coupling
import Mathlib.Tactic

/-! # Signed cut and height errors, with the winning center recorded

See oracle/note/fixed-bin/README.md, “Conditional cut and height laws in Lean”.
Work with bounded continuous tests on the three signed errors. First bound
the test on one winning event, then apply the same bound to its negative. -/

open MeasureTheory ProbabilityTheory Set Filter Topology BoundedContinuousFunction
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin
open HistogramAIC.Linear (law W)

variable {T : Sequence} {s ε : ℝ}

private theorem winning_side {Ω : Type} {E : Set Ω} {ω : Ω} {z d t : ℝ}
    (hs : s = first ∨ s = second) (hz : 0 < z) (hd : z < |d|)
    (hE : ω ∈ E ↔ 0 < d)
    (hf : z < d → near t = first) (hg : d < -z → near t = second) :
    near t = s ↔ ω ∈ side s E := by
  have ne : second ≠ first := by norm_num [first,second]
  rcases lt_abs.mp hd with h|h
  · have hw := hE.mpr (hz.trans h)
    rcases hs with rfl|rfl <;> simp [side, hf h, ne, ne.symm, hw]
  · have hw : ω ∉ E := fun hω => by linarith [hE.mp hω]
    have ht := hg (by linarith)
    rcases hs with rfl|rfl <;> simp [side, ht, ne, hw]

private theorem markedBound (T : Sequence) (s : ℝ) (g : ℝ × ℝ × ℝ →ᵇ ℝ)
    (n : ℕ) (x : Data n) : |markedTest T s g n x| ≤ ‖g‖ := by
  unfold markedTest
  by_cases h : selected T n x = s
  · rw [indicator_of_mem (show x ∈ {x | selected T n x = s} from h)]
    exact g.norm_coe_le_norm _
  rw [indicator_of_notMem (show x ∉ {x | selected T n x = s} from h), abs_zero]
  exact norm_nonneg _

private theorem exceptional {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B C D : Set Ω}
    (ha : μ.real A ≤ ε) (hb : μ.real B ≤ ε) (hc : μ.real C ≤ 2*ε) (hd : μ.real D ≤ ε) :
    μ.real (A ∪ B ∪ C ∪ D) ≤ 5*ε := by
  have h := (measureReal_union_le (μ := μ) (A ∪ B ∪ C) D).trans
    (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) hc)) hd)
  linarith

private theorem upper_limit (h : InteriorFits T) (hs : s = first ∨ s = second)
    (g : ℝ × ℝ × ℝ →ᵇ ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∫ x, markedTest T s g n x ∂samples n) ≤
      (∫ p, g (tangent s (location s p)) ∂law) / 2 + ε := by
  let η := ε / (2 * (1 + 11 * ‖g‖))
  have hη : 0 < η := by unfold η; positivity
  have herr : η * (1 + 11 * ‖g‖) = ε/2 := by
    have hpos : 0 < 1 + 11 * ‖g‖ := by positivity
    unfold η
    field_simp
  obtain ⟨A,hA,K,hK,a,ha,L,hL,hc⟩ := coupling hη
  obtain ⟨z,hz,hodds⟩ := center_odds hη
  obtain ⟨v,_,hlaw⟩ := center_law
  obtain ⟨k,hk,ht⟩ := ((tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (2 * large a L))).and
    ((upperTest_limit hs g).eventually_lt_const (lt_add_of_pos_right _ he))).exists
  let δ := 1 / ((k:ℝ)+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hk' : 0 < (k:ℝ) := lt_trans (mul_pos (by norm_num) (large_pos ha hL)) hk
  filter_upwards [h.approx η hη, hc, fit_on_good hA hK ha hL hz, zoom hs hk' hη,
    fitted_upper hs hA hK hk' hk hδ hη g] with n hu hc' hfit hzoom hlocal
  obtain ⟨U,hU,herrU⟩ := hu
  obtain ⟨Ω,m,μ,hμ,X,B,hx,hb,hbad⟩ := hc'
  have hX : MeasurePreserving X μ (samples n) := hx
  obtain ⟨Y,E,hy,hm,hyLaw,hi,hp,hmiss,hpath⟩ := hzoom hb
  let G (ω : Ω) := centerDiff (B · ω)
  let D₁ := {ω | U (X ω) ≠ T n (X ω)}
  let D₂ := {ω | ¬ Good A K a L (X ω) (B · ω)}
  let D₃ := {ω | |G ω| ≤ z}
  let D₄ := {ω | ¬(ω ∈ E ↔ 0 < G ω)}
  have hd₁ : μ.real D₁ ≤ η := by
    have hm' : MeasurableSet {x | U x ≠ T n x} :=
      (measurableSet_eq_fun hU.1 (h.measurable n)).compl
    exact (hX.measureReal_preimage hm'.nullMeasurableSet).trans_le herrU
  have hd₃ : μ.real D₃ ≤ 2*η := small_margin (hlaw hb).aemeasurable hz
    (hodds hb).1 (hodds hb).2
  have hd : μ.real (D₁ ∪ D₂ ∪ D₃ ∪ D₄) ≤ 5*η := exceptional hd₁ hbad hd₃ hmiss
  have mT := measurable_markedTest (h.measurable n) s g
  have hcomp : ∀ᵐ ω ∂μ, ω ∉ D₁ ∪ D₂ ∪ D₃ ∪ D₄ →
      markedTest T s g n (X ω) ≤ (side s E).indicator (upperTest s g k δ ∘ Y) ω + η := by
    filter_upwards [hpath,hb.cont] with ω hyω hw hω
    simp only [D₁,D₂,D₃,D₄,mem_union,mem_ofPred_eq,not_or,not_not,not_le,ne_eq] at hω
    obtain ⟨⟨⟨heq,hgood⟩,hsep⟩,hside⟩ := hω
    obtain ⟨hband,hf,hg⟩ := hfit U hU (X ω) _ hgood
    have hs' : selected T n (X ω) = s ↔ ω ∈ side s E := by
      unfold selected
      rw [← heq]
      exact winning_side hs hz hsep hside hf hg
    unfold markedTest
    by_cases ho : ω ∈ side s E
    · rw [indicator_of_mem (show X ω ∈ {x | selected T n x = s} from hs'.mpr ho),
        indicator_of_mem ho]
      have hwin := hs'.mpr ho
      unfold selected at hwin
      unfold displacement
      rw [← heq] at hwin ⊢
      exact hlocal hU hgood hw hyω hband hwin
    rw [indicator_of_notMem (show X ω ∉ {x | selected T n x = s} from mt hs'.mp ho),
      indicator_of_notMem ho]
    exact le_add_of_nonneg_right hη.le
  have hupper := marked_upper hy hm hi hp (mT.comp hX.measurable)
    (fun ω => markedBound T s g n (X ω)) (measurable_upperTest s g k δ)
    (upperTest_bound s g k δ) hη hd hcomp
  simp only [Function.comp_apply] at hupper
  rw [← integral_map hX.measurable.aemeasurable mT.aestronglyMeasurable,
    hX.map_eq, window_integral hy hyLaw, herr] at hupper
  linarith only [ht,hupper]

theorem InteriorFits.marked (h : InteriorFits T) (hs : s = first ∨ s = second) :
    MarkedLimit T s := by
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [upper_limit h hs g (half_pos he), upper_limit h hs (-g) (half_pos he)]
    with n hpos hneg
  have htest : markedTest T s (-g) n = fun x => -(markedTest T s g n x) := by
    funext x
    by_cases h : selected T n x = s <;> simp [markedTest,Set.indicator,h]
  rw [htest, integral_neg] at hneg
  simp only [neg_apply, integral_neg] at hneg
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OracleCount.FixedBin
