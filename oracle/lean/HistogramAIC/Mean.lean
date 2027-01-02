module
public import HistogramAIC.Sandwich
import Mathlib.Tactic

/-! Sample-to-Gaussian comparison in expectation. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.Linear
open Penalised Penalised.Local Information GeneralPilot
variable {n : ℕ}

open HaarRisk
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Fin n → ℝ} {Y : Ω → ℝ → ℝ} {D Z : Ω → ℝ} {r : ℝ}

theorem remainder_mean [NeZero n] (h : CountComparison μ density n r X Y D Z)
    {e : ℝ} (he : 0 < e) (hr : r ≤ e^2) (hw : 1/widthScale n ≤ e^2) :
    Integrable (fun ω => remainder e (X ω) (D ω) (Z ω)) μ ∧
    (∫ ω, remainder e (X ω) (D ω) (Z ω) ∂μ) ≤ 6*e + 200/widthScale n := by
  let m := widthScale n
  have hm : 0 < m := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos n)) _
  have hs : MeasurePreserving X μ (samples n) := h.sample
  have hi : Integrable (fun ω => discrepancy linearLaw (X ω) ^ 2) μ :=
    (hs.integrable_comp (disc_int n).aestronglyMeasurable).mpr (disc_int n)
  have hd : (∫ ω, discrepancy linearLaw (X ω) ^ 2 ∂μ) ≤ 1/(n:ℝ) := by
    rw [mp_int hs (disc_int n).aestronglyMeasurable]
    exact discrepancy_second _
  have ha : Integrable (fun ω => (m*m/n * D ω)^2/e + e) μ :=
    (h.error.div_const e).add (integrable_const e)
  have hb := h.normal.const_mul (4/(m*e))
  have hc := hi.const_mul (200*m^2)
  have hab : Integrable (fun ω => (m*m/n * D ω)^2/e + e + 4/(m*e)*Z ω^2) μ := ha.add hb
  refine ⟨hab.add hc,?_⟩
  unfold remainder
  dsimp only
  rw [integral_add hab hc,integral_add ha hb,
    integral_add (h.error.div_const e) (integrable_const e),integral_div,integral_const,
    probReal_univ,one_smul,integral_const_mul,h.second,mul_one,integral_const_mul]
  have h1 := div_le_div_of_nonneg_right (h.bound.trans hr) he.le
  rw [sq, mul_div_cancel_right₀ _ he.ne'] at h1
  have h2 : 4/(m*e) ≤ 4*e := by
    rw [← div_div, div_le_iff₀ he]
    unfold m
    rw [show (4:ℝ)/widthScale n = 4 * (1/widthScale n) by ring]
    linarith
  have h3 := mul_le_mul_of_nonneg_left hd (show 0 ≤ 200*m^2 by positivity)
  rw [show 200*m^2*(1/(n:ℝ)) = 200/m by
    rw [← scale_cube n]; unfold m at *; field_simp] at h3
  unfold m at *
  linarith

def value (n : ℕ) (q : ℝ) := -(∫ X, best n q X ∂samples n)

theorem value_bounds [NeZero n] (h : CountComparison μ density n r X Y D Z)
    (hm : 1 ≤ widthScale n) {q e : ℝ} (hq : |q| ≤ 1/2)
    (he : 0 < e) (he' : e < 1/2) (hr : r ≤ e^2) (hw : 1/widthScale n ≤ e^2) :
    let m := widthScale n
    (-comparison m (1+q-e)) - (6*e + 200/m) ≤ value n q ∧
    value n q ≤ -comparison m (1+q+e) + (6*e + 200/m) := by
  let m := widthScale n
  let V := fun ω => field m (Y ω)
  let R := fun ω => remainder e (X ω) (D ω) (Z ω)
  obtain ⟨ir,hr'⟩ := remainder_mean h he hr hw
  obtain ⟨il,hl,al⟩ := gaussian_value h hm (show 0 < 1+q+e by linarith [(abs_le.mp hq).1])
  obtain ⟨iu,hu,au⟩ := gaussian_value h hm (show 0 < 1+q-e by linarith [(abs_le.mp hq).1])
  have hs : MeasurePreserving X μ (samples n) := h.sample
  have ib : Integrable (fun ω => best n q (X ω)) μ :=
    (hs.integrable_comp (best_int n q).aestronglyMeasurable).mpr (best_int n q)
  have h1 : (∫ ω, best n q (X ω) ∂μ) ≤
      ∫ ω, topG m (1+q-e) (V ω) + R ω ∂μ := by
    apply integral_mono_ae ib (iu.add ir)
    filter_upwards [h.diff,au] with ω hω hw'
    exact ciSup_le fun t => (sandwich hq he hω t).2.trans (add_le_add_left (hw' t) _)
  have h2 : (∫ ω, topG m (1+q+e) (V ω) - R ω ∂μ) ≤
      ∫ ω, best n q (X ω) ∂μ := by
    apply integral_mono_ae (il.sub ir) ib
    filter_upwards [h.diff] with ω hω
    rw [Pi.sub_apply,sub_le_iff_le_add]
    exact ciSup_le fun t => sub_le_iff_le_add.mp
      ((sandwich hq he hω t).1.trans (profit_le q (X ω) t))
  rw [integral_add iu ir,hu] at h1
  rw [integral_sub il ir,hl] at h2
  dsimp only [value]
  rw [← mp_int hs (best_int n q).aestronglyMeasurable]
  constructor <;> linarith

/-- The full local tilt, in expectation, without a Brownian assumption on the data. -/
theorem value_limit (q : ℝ) (hq : |q| ≤ 1/2) :
    Tendsto (fun n => value n q) atTop (𝓝 (-constant * (1+q)^(-1/3:ℝ))) := by
  obtain ⟨C,c,hC,hc,hk⟩ := exists_uniformKMT
  let e := fun n => √(|kmtRate C c n| + 1/widthScale n)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (((kmtRate_tendsto C c).abs.add (scale_top.const_div_atTop 1)).sqrt)
  have ht : Tendsto (fun n => 6*e n + 200/widthScale n) atTop (𝓝 0) := by
    simpa using (he.const_mul 6).add (scale_top.const_div_atTop 200)
  have hp : 0 < 1+q := by linarith [(abs_le.mp hq).1]
  have h1 := (comparison_limit (show 0 < 1+q-0 by simpa)
    (tendsto_const_nhds.sub he)).neg.sub ht
  have h2 := (comparison_limit (show 0 < 1+q+0 by simpa)
    (tendsto_const_nhds.add he)).neg.add ht
  rw [sub_zero,sub_zero] at h1
  rw [add_zero,add_zero] at h2
  have hl : ∀ᶠ n in atTop,
      -comparison (widthScale n) (1+q-e n) - (6*e n + 200/widthScale n) ≤ value n q ∧
      value n q ≤ -comparison (widthScale n) (1+q+e n) + (6*e n + 200/widthScale n) := by
    filter_upwards [eventually_gt_atTop 0,scale_top.eventually (eventually_ge_atTop 1),
      he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn hm he'
    have := NeZero.mk hn.ne'
    obtain ⟨Ω,_,μ,_,X,Y,D,Z,h⟩ := hk.compare hC hc density_h1 hn
    have hm' : 0 < widthScale n := by linarith
    have heq : e n ^ 2 = |kmtRate C c n| + 1/widthScale n := Real.sq_sqrt (by positivity)
    exact value_bounds h hm hq (show 0 < e n by unfold e; positivity) he'
      (by rw [heq]; exact (le_abs_self _).trans (le_add_of_nonneg_right (by positivity)))
      (by rw [heq]; exact le_add_of_nonneg_left (abs_nonneg _))
  rw [neg_mul,mul_comm constant]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 (hl.mono fun _ h => h.1)
    (hl.mono fun _ h => h.2)

end OracleCount.HistogramAIC.Linear
