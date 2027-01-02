module
public import HistogramAIC.Linear
import Mathlib.Tactic

/-! Exact mean optimism versus hindsight, for the two candidate counts one and two. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.Linear
open Penalised Penalised.Local Information GeneralPilot
variable {n : ℕ}

/-- Both losses are relative to the best two-bin population loss, 1/48.
One bin has ISE 1/12, hence excess 1/16, and training contrast -1.
Ties in corrected training contrast go to two bins. -/
def selected (T : Fit n) (p : ℝ) (X : Fin n → ℝ) :=
  if p ≤ 1/16 + improvement T X - err X mid then excess T X else 1/16

def hindsight (T : Fit n) (X : Fin n → ℝ) := min (excess T X) (1/16)

theorem selected_int_loss (T : Fit n) (p : ℝ) : Integrable (selected T p) (samples n) := by
  let f := fun (X : Fin n → ℝ) (t : Cut) =>
    if p ≤ 1/16 + gain X t - err X mid then risk X t else 1/16
  refine selected_int T.property.1 (f := f) (b := 101) ?_ ?_
  · intro t
    exact Measurable.ite (measurableSet_le measurable_const
      ((measurable_const.add (gain_meas t)).sub (err_meas mid))) (risk_meas t) measurable_const
  intro X t
  unfold f
  split
  · rw [abs_of_nonneg (bounds X t).1.1]
    exact (bounds X t).1.2
  · norm_num

theorem hindsight_int (T : Fit n) : Integrable (hindsight T) (samples n) :=
  (excess_int T).inf (integrable_const _)

private theorem gain_lower (T : Fit n) (X : Fin n → ℝ) (hm : 1 ≤ widthScale n)
    (ht : tol n ≤ 1/256) : -(1/256 : ℝ) ≤ improvement T X := by
  have h := (profit_le 0 X mid).trans (T.property.2 X)
  have h0 : 0 ≤ profit 0 X mid := by
    simpa [profit,gain,drift] using mul_nonneg (sq_nonneg (widthScale n)) (height_pos X mid)
  have h' := h0.trans h
  simp only [profit,zero_mul,sub_zero] at h'
  unfold improvement
  by_contra! hn
  nlinarith [mul_nonneg (show 0 ≤ widthScale n ^ 2 - 1 by nlinarith) (show
    0 ≤ -gain X (T.val X) by linarith)]

theorem agreement [NeZero n] (T : Fit n) {p : ℝ} (hp : p ≤ 1/256)
    (hm : 1 ≤ widthScale n) (ht : tol n ≤ 1/256)
    {X : Fin n → ℝ} (hd : discrepancy linearLaw X ≤ 1/256) :
    selected T p X = excess T X ∧ hindsight T X = excess T X := by
  have h := gain_lower T X hm ht
  have h0 := abs_le.mp ((err_le X mid).trans hd)
  have h1 := abs_le.mp ((err_le X (T.val X)).trans hd)
  have hu : height X (T.val X) ≤ 100 * (1/256:ℝ)^2 := by
    nlinarith [height_le X (T.val X),h1.1,h1.2]
  refine ⟨ite_eq_left (by linarith [h0.2] : p ≤ 1/16 + improvement T X - err X mid), min_eq_left ?_⟩
  unfold improvement gain at h
  unfold excess risk
  linarith [h0.2,h1.1]

def selectedMean (T : Fit n) (p : ℝ) := ∫ X, selected T p X ∂samples n
def hindsightMean (T : Fit n) := ∫ X, hindsight T X ∂samples n

theorem regret [NeZero n] (T : Fit n) {p : ℝ} (hp : p ≤ 1/256)
    (hm : 1 ≤ widthScale n) (ht : tol n ≤ 1/256) :
    let b := 101 * 256^2 / (n:ℝ)
    A T - b ≤ hindsightMean T ∧ hindsightMean T ≤ selectedMean T p ∧
    selectedMean T p ≤ hindsightMean T + b ∧ hindsightMean T ≤ A T := by
  let K : ℝ := 101 * 256^2
  let R := fun X : Fin n → ℝ => K * discrepancy linearLaw X ^ 2
  have ir : Integrable R (samples n) := (disc_int n).const_mul _
  have hb : (∫ X, R X ∂samples n) ≤ K / n := by
    unfold R
    rw [integral_const_mul,← mul_one_div K]
    exact mul_le_mul_of_nonneg_left (discrepancy_second linearLaw) (by unfold K; norm_num)
  have hu (X : Fin n → ℝ) : excess T X ≤ hindsight T X + R X ∧
      selected T p X ≤ hindsight T X + R X := by
    by_cases hd : discrepancy linearLaw X ≤ 1/256
    · obtain ⟨h1,h2⟩ := agreement T hp hm ht hd
      rw [h1,h2]
      have h : 0 ≤ R X := by unfold R K; positivity
      exact ⟨le_add_of_nonneg_right h,le_add_of_nonneg_right h⟩
    have hh : 101 ≤ R X := by
      unfold R K
      nlinarith [not_le.mp hd]
    have hx : excess T X ∈ Icc (0:ℝ) 101 := (bounds X (T.val X)).1
    have h0 : 0 ≤ hindsight T X := le_min hx.1 (by norm_num)
    have h := hx.2.trans (hh.trans (le_add_of_nonneg_left h0))
    refine ⟨h,?_⟩
    unfold selected
    split
    · exact h
    · linarith
  have h1 := integral_mono (excess_int T) ((hindsight_int T).add ir) (fun X => (hu X).1)
  have h2 := integral_mono (selected_int_loss T p) ((hindsight_int T).add ir) (fun X => (hu X).2)
  simp only [Pi.add_apply,integral_add (hindsight_int T) ir] at h1 h2
  refine ⟨sub_le_iff_le_add.mpr (h1.trans (add_le_add_right hb _)),?_,
    h2.trans (add_le_add_right hb _),integral_mono (hindsight_int T) (excess_int T)
      (fun _ => min_le_left _ _)⟩
  refine integral_mono (hindsight_int T) (selected_int_loss T p) (fun X => ?_)
  unfold selected hindsight
  split
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem scale_sq_top : Tendsto (fun n => widthScale n ^ 2) atTop atTop :=
  (tendsto_pow_atTop two_ne_zero).comp scale_top

theorem optimism_zero (T : ∀ n, Fit n) :
    Tendsto (fun n => optimism (T n)) atTop (𝓝 0) := by
  apply (((linear_cic T).2.2).div_atTop scale_sq_top).congr'
  filter_upwards [scale_top.eventually (eventually_gt_atTop 0)] with n hn
  exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hn.ne')

/-- The population separation dominates *any* vanishing deterministic
penalty. Even compared with samplewise hindsight the regret is O(1/n). -/
theorem selection_limit (T : ∀ n, Fit n) {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 0)) :
    Tendsto (fun n => widthScale n ^ 2 * selectedMean (T n) (p n)) atTop (𝓝 (constant/3)) ∧
    Tendsto (fun n => widthScale n ^ 2 * hindsightMean (T n)) atTop (𝓝 (constant/3)) := by
  let K : ℝ := 101 * 256^2
  have hb : Tendsto (fun n : ℕ => widthScale n ^ 2 * (K / n)) atTop (𝓝 0) := by
    apply (scale_top.const_div_atTop K).congr'
    filter_upwards [scale_top.eventually (eventually_gt_atTop 0)] with n hn
    rw [← scale_cube n]
    field_simp
  have ha := (linear_cic T).1
  have hl := ha.sub hb
  have hu := ha.add hb
  rw [sub_zero] at hl
  rw [add_zero] at hu
  have h : ∀ᶠ n in atTop,
      (widthScale n ^ 2 * A (T n) - widthScale n ^ 2 * (K / n) ≤
        widthScale n ^ 2 * hindsightMean (T n)) ∧
      (widthScale n ^ 2 * hindsightMean (T n) ≤ widthScale n ^ 2 * selectedMean (T n) (p n)) ∧
      (widthScale n ^ 2 * selectedMean (T n) (p n) ≤
        widthScale n ^ 2 * A (T n) + widthScale n ^ 2 * (K / n)) := by
    have he : (0:ℝ) < 1/256 := by norm_num
    filter_upwards [eventually_gt_atTop 0,scale_top.eventually (eventually_ge_atTop 1),
      tol_zero.eventually (gt_mem_nhds he),hp.eventually (gt_mem_nhds he)] with n hn hm ht hv
    have := NeZero.mk hn.ne'
    obtain ⟨h1,h2,h3,h4⟩ := regret (T n) hv.le hm ht.le
    rw [← mul_sub,← mul_add]
    exact ⟨mul_le_mul_of_nonneg_left h1 (sq_nonneg _),
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _),
      mul_le_mul_of_nonneg_left (h3.trans (add_le_add_left h4 _)) (sq_nonneg _)⟩
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (h.mono fun _ h => h.1.trans h.2.1) (h.mono fun _ h => h.2.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (h.mono fun _ h => h.1)
    (h.mono fun _ h => h.2.1.trans h.2.2)⟩

theorem perfect_cic (T : ∀ n, Fit n) :
    Tendsto (fun n => widthScale n ^ 2 * selectedMean (T n) (optimism (T n)))
      atTop (𝓝 (constant/3)) ∧
    Tendsto (fun n => widthScale n ^ 2 * hindsightMean (T n)) atTop (𝓝 (constant/3)) :=
  selection_limit T (optimism_zero T)

theorem leading_cic (T : ∀ n, Fit n) :
    Tendsto (fun n => widthScale n ^ 2 *
      selectedMean (T n) ((4*constant/3) / widthScale n ^ 2)) atTop (𝓝 (constant/3)) :=
  (selection_limit T (scale_sq_top.const_div_atTop (4*constant/3))).1

end OracleCount.HistogramAIC.Linear
