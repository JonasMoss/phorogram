module

public import FixedBin.Rates
public import FixedBin.LogBand
public import FixedBin.Mixture
import Mathlib.Tactic

/-! # Joint log limit for the degree-six density

Equation (3) of oracle/note/fixed-bin/README.md, “Different orders at the winning cut”,
with the winning cut included. Work in the extended nonnegative reals so an exact
hit has exponent infinity. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

/-- For n ≥ 2 this is log⁺(1/e) / log n with the exact hit convention. -/
def logError (n : ℕ) (e : ℝ) : ℝ≥0∞ :=
  if e = 0 then ⊤ else ENNReal.ofReal (exponent n e)

def report (T : Sequence) (n : ℕ) (X : Data n) : ℝ × ℝ≥0∞ × ℝ≥0∞ :=
  (selected T n X, logError n (cutLoss T n X), logError n (heightLoss T n X))

def atom (s : ℝ) : ℝ × ℝ≥0∞ × ℝ≥0∞ :=
  (s, ENNReal.ofReal (rho s), ENNReal.ofReal (rho s))

theorem measurable_logError (n : ℕ) : Measurable (logError n) := by
  unfold logError exponent
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (((measurable_const.div measurable_id).log.div_const _).ennreal_ofReal)

variable {U : Sequence}

theorem measurable_report (h : SharpRates U) (n : ℕ) : Measurable (report U n) :=
  (measurable_near.comp (h.measurable n)).prodMk
    (((measurable_logError n).comp (meas_cut (h.measurable n))).prodMk
      ((measurable_logError n).comp (meas_height (h.measurable n))))

/-- Either exact hit becomes negligible, even if a fit can choose a center exactly. -/
theorem SharpRates.exact_hits (h : SharpRates U) :
    Tendsto (fun n => (samples n).real {X | cutLoss U n X = 0 ∨ heightLoss U n X = 0})
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨c,hc,C,_,hb⟩ := h.bounds _ (half_pos he)
  filter_upwards [hb,eventually_ge_atTop 1] with n hn hp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  refine lt_of_le_of_lt ((measureReal_mono ?_).trans hn.1) (half_lt_self he)
  intro X hx hband
  have hpos : 0 < c * radius n (near (U n X)) := mul_pos hc (scale_pos hp _)
  rcases hx with hX | hX
  · exact (hpos.trans_le hband.1.1).ne' hX
  · exact (hpos.trans_le hband.2.1).ne' hX

/-- The limit includes the selected population cut. The two coordinates of
the log error agree in the limit, whichever center wins. -/
theorem SharpRates.log_limit (h : SharpRates U) :
    TendstoInDistribution (report U) atTop (fun b : Bool => if b then atom first else atom second)
      samples (bernoulliMeasure true false ⟨1/2,by norm_num⟩) := by
  let : MetricSpace ℝ≥0∞ := TopologicalSpace.metrizableSpaceMetric ℝ≥0∞
  refine mixture_dist samples (selected U) (report U) atom
    (fun n => measurable_near.comp (h.measurable n)) (measurable_report h)
    (fun n X => near_cases _) h.selector_limit ?_
  intro δ hd ε he
  obtain ⟨d₁,hd₁,h₁⟩ := Metric.continuousAt_iff.mp
    (ENNReal.continuous_ofReal.continuousAt (x := rho first)) δ hd
  obtain ⟨d₂,hd₂,h₂⟩ := Metric.continuousAt_iff.mp
    (ENNReal.continuous_ofReal.continuousAt (x := rho second)) δ hd
  obtain ⟨c,hc,C,hC,hb⟩ := h.bounds _ he
  filter_upwards [hb,log_band hc (hc.trans hC) (lt_min hd₁ hd₂)] with n hn hl
  refine (measureReal_mono ?_).trans hn.1
  intro X hX both
  let s := selected U n X
  have hs : s = first ∨ s = second := near_cases _
  have close (e : ℝ) (hb : c * radius n s ≤ e ∧ e ≤ C * radius n s) :
      dist (logError n e) (ENNReal.ofReal (rho s)) < δ := by
    obtain ⟨hp,hx⟩ := hl s hs e hb.1 hb.2
    rw [logError, ite_eq_right hp.ne']
    rw [← Real.dist_eq] at hx
    rcases hs with hs | hs
    · rw [hs] at hx ⊢
      exact h₁ (lt_min_iff.mp hx).1
    · rw [hs] at hx ⊢
      exact h₂ (lt_min_iff.mp hx).2
  change δ ≤ dist (report U n X) (atom (selected U n X)) at hX
  apply not_lt_of_ge hX
  simp only [report, atom, Prod.dist_eq, dist_self]
  exact max_lt hd (max_lt (close _ both.1) (close _ both.2))

end OracleCount.FixedBin
