module
public import HistogramAIC.Window
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! The two-bin limit constant is finite and strictly positive. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.Linear
open Penalised.Local

theorem peak_nonneg : 0 ≤ᵐ[law] peak := by
  filter_upwards [W_bound] with p hp
  simpa [peak] using le_ciSup (peak_bdd hp) 0

theorem peak_int : Integrable peak law := by
  have hm : AEStronglyMeasurable peak law :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n : ℕ => (window_meas n).aestronglyMeasurable)
      (W_bound.mono fun _ h => (window_limit h).comp tendsto_natCast_atTop_atTop)
  refine bound_int.mono' hm ?_
  filter_upwards [W_bound,peak_nonneg] with p hp hn
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ peak p from hn)]
  exact ciSup_le fun u => by linarith [(abs_le.mp (hp u)).2,sq_nonneg u]

theorem peak_unbounded (a : ℝ) : ¬ ∀ᵐ p ∂law, peak p ≤ a := by
  intro ha
  have hf : MeasurePreserving Prod.fst law wiener := measurePreserving_fst
  have h : HasLaw (fun p : Pair => p.1 1 - p.1 0) (gaussianReal 0 1) law := by
    have hj := (wiener_brownian.toIsPreBrownianReal.hasLaw_sub 1 0).comp hf.hasLaw
    simpa [Function.comp_def,Pi.sub_def] using hj
  have hb : ∀ᵐ x ∂gaussianReal 0 1, x ≤ a+1/4 := by
    apply (h.ae_iff (p := fun x => x ≤ a+1/4) (by fun_prop)).mp
    filter_upwards [W_bound,ha] with p hp hy
    have hh := (le_ciSup (peak_bdd hp) 1).trans hy
    norm_num [W] at hh
    linarith
  have hv : ∀ᵐ x : ℝ, x ≤ a+1/4 :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le hb
  rw [ae_iff] at hv
  simp only [not_le] at hv
  exact (isOpen_Ioi.measure_pos (volume : Measure ℝ) (show (Ioi (a+1/4)).Nonempty from nonempty_Ioi)).ne' hv

theorem constant_pos : 0 < constant := by
  have h0 : 0 ≤ constant := integral_nonneg_of_ae peak_nonneg
  refine h0.lt_of_ne fun he => peak_unbounded 0 ?_
  exact ((integral_eq_zero_iff_of_nonneg_ae peak_nonneg peak_int).mp he.symm).le

end OracleCount.HistogramAIC.Linear
