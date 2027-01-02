module
public import HistogramAIC.Sample
public import HaarRisk.PaperKmt
import Mathlib.Tactic

/-! Exact comparison values for the Gaussian part of the coupled experiment. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.Linear
open Penalised Penalised.Local Information GeneralPilot
variable {n : ℕ}

open HaarRisk

def G (m b : ℝ) (v : Cut → ℝ) (t : Cut) :=
  v t - v mid - b * d m (x t)^2 / 4

def topG (m b : ℝ) (v : Cut → ℝ) := ⨆ t, G m b v t

theorem topG_meas (m b : ℝ) : Measurable (topG m b) :=
  Measurable.iSup fun t =>
    ((measurable_pi_apply t).sub (measurable_pi_apply mid)).sub_const _

def factor (b : ℝ) := b ^ (-1/3:ℝ)
def comparison (m b : ℝ) :=
  factor b * ∫ p, window (m / factor b ^ 2) p ∂law

theorem G_local {b : ℝ} (hb : 0 < b) (m : ℝ) (p : Pair) (t : Cut) :
    G m b (localField m (factor b) p) t = factor b * payoff p (m/factor b^2) (x t) := by
  set s := factor b
  have hs : 0 < s := Real.rpow_pos_of_pos hb _
  have he : b = 1/s^3 := by
    unfold s factor
    rw [← Real.rpow_mul_natCast hb.le]
    norm_num [Real.rpow_neg_one]
  unfold G localField payoff
  rw [x_mid,show time (m/s^2) (1/2) = 0 from by simp [time]]
  have hd : b * d m (x t)^2 = s * d (m/s^2) (x t)^2 := by
    rw [he]
    unfold d
    field_simp
  rw [hd]
  ring

theorem topG_local {b : ℝ} (hb : 0 < b) (m : ℝ) (p : Pair) :
    topG m b (localField m (factor b) p) = factor b * window (m/factor b^2) p := by
  unfold topG window
  simp_rw [G_local hb]
  exact (Real.mul_iSup_of_nonneg (Real.rpow_nonneg hb.le _) _).symm

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Fin n → ℝ} {Y : Ω → ℝ → ℝ} {D Z : Ω → ℝ} {r : ℝ}

theorem noise_law (h : CountComparison μ density n r X Y D Z)
    (hm : 1 ≤ widthScale n) {s : ℝ} (hs : 0 < s) :
    MeasurePreserving (fun ω => field (widthScale n) (Y ω)) μ (law.map (localField (widthScale n) s)) := by
  let m := widthScale n
  have hg := density_clock density_h1 m hm
  refine ⟨(field_meas m).comp h.noise.measurable, ?_⟩
  rw [← Function.comp_def (f := field m) (g := Y), ← Measure.map_map
    (field_meas m) h.noise.measurable, h.noise.map_eq,
    Measure.map_map (field_meas m) (Measurable.of_eval hg.measurable)]
  apply field_law hg (lt_of_lt_of_le zero_lt_one hm) hs
  intro t ht
  rw [whiteClock,whiteEnd_eq ht]
  simp only [densityAmp,Real.sq_sqrt (density_h1.dens.nonneg _)]
  rw [← prim_linear ht]
  rfl

theorem gaussian_value (h : CountComparison μ density n r X Y D Z)
    (hm : 1 ≤ widthScale n) {b : ℝ} (hb : 0 < b) :
    let m := widthScale n
    let V := fun ω => field m (Y ω)
    Integrable (fun ω => topG m b (V ω)) μ ∧
    (∫ ω, topG m b (V ω) ∂μ) = comparison m b ∧
    ∀ᵐ ω ∂μ, ∀ t, G m b (V ω) t ≤ topG m b (V ω) := by
  let m := widthScale n
  let s := factor b
  have hs : 0 < s := Real.rpow_pos_of_pos hb _
  have hp := noise_law h hm hs
  have hq : MeasurePreserving (localField m s) law (law.map (localField m s)) :=
    ⟨local_meas _ _,rfl⟩
  have hg := (topG_meas m b).aestronglyMeasurable (μ := law.map (localField m s))
  refine ⟨(hp.integrable_comp hg).mpr ((hq.integrable_comp hg).mp ?_), ?_, ?_⟩
  · exact ((window_int (m/s^2)).const_mul s).congr
      (ae_of_all _ fun p => (topG_local hb m p).symm)
  · rw [mp_int hp hg,← mp_int hq hg]
    unfold s
    simp_rw [topG_local hb]
    rw [integral_const_mul]
    rfl
  · refine hp.quasiMeasurePreserving.ae (show ∀ᵐ v ∂law.map (localField m (factor b)), ∀ t, G m b v t ≤ topG m b v from ?_)
    refine (ae_map_iff (local_meas m s).aemeasurable ?_).mpr ?_
    · rw [ofPred_forall]
      exact MeasurableSet.iInter fun t => measurableSet_le
        (((measurable_pi_apply t).sub (measurable_pi_apply mid)).sub_const _) (topG_meas m b)
    · filter_upwards with p t
      rw [G_local hb,topG_local hb]
      exact mul_le_mul_of_nonneg_left (le_ciSup (window_bdd p _) t) hs.le

theorem scale_top : Tendsto widthScale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp tendsto_natCast_atTop_atTop

theorem comparison_limit {b : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hb : Tendsto b atTop (𝓝 c)) :
    Tendsto (fun n => comparison (widthScale n) (b n)) atTop (𝓝 (factor c * constant)) := by
  have hs : 0 < factor c := Real.rpow_pos_of_pos hc _
  have ht : Tendsto (fun n => factor (b n)) atTop (𝓝 (factor c)) :=
    hb.rpow_const (Or.inl hc.ne')
  have ha := scale_top.atTop_mul_pos (inv_pos.mpr (pow_pos hs 2)) ((ht.pow 2).inv₀ (by positivity))
  simp only [← div_eq_mul_inv] at ha
  exact ht.mul (window_mean ha)

end OracleCount.HistogramAIC.Linear
