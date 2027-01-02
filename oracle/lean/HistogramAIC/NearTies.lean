module
public import HistogramAIC.PeakSlope
public import HistogramAIC.Contrast
import Mathlib.Tactic

/-! Near ties cost something. The sample has density 1/2 + x. The fitted cut competes with the cut
fixed at 1/2, which is the best one, and each training score is corrected by its expected gap to the
test score. The fitted cut keeps being chosen with a positive chance, at a positive share of its cost.
See oracle/entries/bin-number.md, section 2. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.Linear
open Penalised Penalised.Local Information GeneralPilot
variable {n : ℕ}

/-- The samples for which the fitted cut is chosen, if it pays a price p more than the fixed cut. -/
def takesFitted (T : Fit n) (p : ℝ) : Set (Fin n → ℝ) :=
  {X | train X (x (T.val X)) + p ≤ train X (1/2)}

open Classical in
/-- The integrated squared error of the chosen histogram. -/
def chosenLoss (T : Fit n) (p : ℝ) (X : Fin n → ℝ) : ℝ :=
  if X ∈ takesFitted T p then ise X (x (T.val X)) else ise X (1/2)

/-- The expected test score minus training score with the cut fixed at 1/2. -/
def fixedOptimism (n : ℕ) : ℝ := ∫ X, (ise X (1/2) - 13/12) - train X (1/2) ∂samples n

theorem ise_mid (X : Fin n → ℝ) : ise X (1/2) = 1/48 + height X mid := by
  have h := ise_eq X mid
  rw [x_mid] at h
  rw [h]; simp [risk,drift]

theorem takes_iff (T : Fit n) (p : ℝ) (X : Fin n → ℝ) :
    X ∈ takesFitted T p ↔ p ≤ improvement T X - height X mid := by
  have h1 := score_eq X (T.val X)
  have h2 := score_eq X mid
  have h3 : gain X mid = height X mid := by simp [gain,drift]
  rw [x_mid] at h2
  rw [h3] at h2
  unfold takesFitted improvement
  rw [Set.mem_ofPred_eq,h1,h2]
  unfold train
  constructor <;> intro h <;> linarith

theorem takes_meas (T : Fit n) (p : ℝ) : MeasurableSet (takesFitted T p) := by
  have hg : Measurable fun y : Cut × (Fin n → ℝ) => gain y.2 y.1 :=
    measurable_from_prod_countable_right gain_meas
  have hh : Measurable fun X : Fin n → ℝ => height X mid := ((err_meas mid).pow_const 2).div_const _
  have : takesFitted T p = {X | p ≤ improvement T X - height X mid} := by
    ext X; exact takes_iff T p X
  rw [this]
  exact measurableSet_le measurable_const
    ((hg.comp (T.property.1.prodMk measurable_id)).sub hh)

theorem height_int (n : ℕ) : Integrable (fun X => height X mid) (samples n) := by
  refine (integrable_const (100:ℝ)).mono' (((err_meas mid).pow_const 2).div_const _).aestronglyMeasurable
    (ae_of_all _ fun X => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (height_pos X mid)]
  nlinarith [height_le X mid,abs_le.mp (err_one X mid),sq_abs (err X mid),abs_nonneg (err X mid),
    err_one X mid]

/-- The scaled cost of the heights at the fixed cut. -/
def fixedCost (n : ℕ) : ℝ := widthScale n^2 * ∫ X, height X mid ∂samples n

theorem fixedCost_nonneg (n : ℕ) : 0 ≤ fixedCost n :=
  mul_nonneg (sq_nonneg _) (integral_nonneg fun X => height_pos X mid)

theorem fixedCost_zero : Tendsto fixedCost atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (scale_top.const_div_atTop 100) (Eventually.of_forall fixedCost_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0,scale_top.eventually (eventually_gt_atTop 0)] with n hn hm
  have := NeZero.mk hn.ne'
  have h : (∫ X, height X mid ∂samples n) ≤ 100 * (1/n) := by
    refine (integral_mono (height_int n) ((disc_int n).const_mul 100) fun X => ?_).trans ?_
    · refine (height_le X mid).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      simpa using pow_le_pow_left₀ (abs_nonneg _) (err_le X mid) 2
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (discrepancy_second _) (by norm_num)
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  rw [← scale_cube n]; field_simp

theorem fixedOptimism_eq (hn : 0 < n) : fixedOptimism n = 2 * ∫ X, height X mid ∂samples n := by
  have he : Integrable (fun X => err X mid) (samples n) :=
    (integrable_const (1:ℝ)).mono' (err_meas mid).aestronglyMeasurable
      (ae_of_all _ fun X => by simpa using err_one X mid)
  have h (X : Fin n → ℝ) : (ise X (1/2) - 13/12) - train X (1/2) = 2 * height X mid - err X mid := by
    have h2 := score_eq X mid
    have h3 : gain X mid = height X mid := by simp [gain,drift]
    rw [x_mid,h3] at h2
    rw [ise_mid]; unfold train; linarith
  unfold fixedOptimism
  simp_rw [h]
  rw [integral_sub ((height_int n).const_mul 2) he,err_mean hn,integral_const_mul,sub_zero]

/-- The scaled cost paid when the fitted cut is chosen. -/
def paid (T : Fit n) (p : ℝ) : ℝ := widthScale n^2 * ∫ X in takesFitted T p, excess T X ∂samples n

theorem lower_path (T : Fit n) (p q s : ℝ) (X : Fin n → ℝ) :
    (takesFitted T p).indicator (fun X => profit q X (T.val X) - s) X ≤ above (best n q X) s := by
  by_cases h : X ∈ takesFitted T p
  · rw [indicator_of_mem h]
    exact (sub_le_sub_right (profit_le q X _) s).trans (above_ge _ _)
  · rw [indicator_of_notMem h]; exact above_nonneg _ _

theorem upper_path (T : Fit n) (p : ℝ) (X : Fin n → ℝ) :
    above (best n 0 X) (widthScale n^2*p) ≤
      (takesFitted T p).indicator (fun X => profit 0 X (T.val X) - widthScale n^2*p) X +
        tol n + widthScale n^2 * height X mid := by
  have h0 := T.property.2 X
  have ht : 0 ≤ tol n := by unfold tol widthScale; positivity
  have hh := mul_nonneg (sq_nonneg (widthScale n)) (height_pos X mid)
  have e : profit 0 X (T.val X) = widthScale n^2 * improvement T X := by simp [profit,improvement]
  by_cases h : X ∈ takesFitted T p
  · rw [indicator_of_mem h]
    have h1 := mul_le_mul_of_nonneg_left ((takes_iff T p X).mp h) (sq_nonneg (widthScale n))
    refine max_le (by linarith) ?_
    rw [e]; linarith
  · rw [indicator_of_notMem h]
    have h1 := mul_le_mul_of_nonneg_left (not_le.mp fun h' => h ((takes_iff T p X).mpr h')).le
      (sq_nonneg (widthScale n))
    refine max_le ?_ (by linarith)
    rw [e] at h0; linarith

theorem taken_mean (T : Fit n) (p q s : ℝ) :
    (∫ X, (takesFitted T p).indicator (fun X => profit q X (T.val X) - s) X ∂samples n) =
      (∫ X, (takesFitted T p).indicator (fun X => profit 0 X (T.val X)) X ∂samples n) -
        q * paid T p - s * (samples n).real (takesFitted T p) := by
  have hS := takes_meas T p
  rw [integral_indicator hS,integral_indicator hS,
    integral_sub (fitted_int T q).integrableOn (integrable_const _),setIntegral_const]
  have h (X : Fin n → ℝ) : profit q X (T.val X) =
      profit 0 X (T.val X) - q * widthScale n^2 * excess T X := by unfold profit excess; ring
  simp_rw [h]
  rw [integral_sub (fitted_int T 0).integrableOn ((excess_int T).const_mul _).integrableOn,
    integral_const_mul]
  unfold paid
  rw [smul_eq_mul]; ring

theorem taken_int (T : Fit n) (p q s : ℝ) :
    Integrable ((takesFitted T p).indicator (fun X => profit q X (T.val X) - s)) (samples n) :=
  ((fitted_int T q).sub (integrable_const _)).indicator (takes_meas T p)

theorem secants (T : Fit n) (p q s : ℝ) :
    -aboveMean n q (widthScale n^2*p+s) ≤ -aboveMean n 0 (widthScale n^2*p) + (tol n + fixedCost n) +
      (q * paid T p + s * (samples n).real (takesFitted T p)) := by
  have h1 := integral_mono (taken_int T p q (widthScale n^2*p+s))
    (above_int (best_int n q) (widthScale n^2*p+s)) (lower_path T p q _)
  have h2 := integral_mono (above_int (best_int n 0) (widthScale n^2*p))
    (((taken_int T p 0 (widthScale n^2*p)).add (integrable_const (tol n))).add
      ((height_int n).const_mul (widthScale n^2))) (upper_path T p)
  simp only [Pi.add_apply] at h2
  have i1 : Integrable (fun X => (takesFitted T p).indicator
      (fun X => profit 0 X (T.val X) - widthScale n^2*p) X + tol n) (samples n) :=
    (taken_int T p 0 _).add (integrable_const _)
  rw [integral_add i1 ((height_int n).const_mul _),
    integral_add (taken_int T p 0 _) (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_const_mul,taken_mean] at h2
  rw [taken_mean] at h1
  change _ ≤ aboveMean n q _ at h1
  change aboveMean n 0 _ ≤ _ at h2
  unfold fixedCost
  linarith

/-- The two limits for any price with m² p → t > 0. -/
theorem paid_limit (T : ∀ n, Fit n) {p : ℕ → ℝ} {t : ℝ} (ht : 0 < t)
    (hp : Tendsto (fun n => widthScale n^2 * p n) atTop (𝓝 t)) :
    Tendsto (fun n => (samples n).real (takesFitted (T n) (p n))) atTop (𝓝 (tail t)) ∧
    Tendsto (fun n => paid (T n) (p n)) atTop (𝓝 (tailMean t/3)) := by
  have hd : Tendsto (fun n => tol n + fixedCost n) atTop (𝓝 0) := by
    simpa using tol_zero.add fixedCost_zero
  constructor
  · refine secant_limit (F := fun n q => -aboveMean n 0 (widthScale n^2*p n+q)) (fun q _ => ?_)
      (slope_shift ht) hd fun n q _ => ?_
    · have h := (aboveMean_limit (q := 0) (by norm_num) (hp.add_const q)).neg
      simpa [factor] using h
    · simpa using secants (T n) (p n) 0 q
  · refine secant_limit (F := fun n q => -aboveMean n q (widthScale n^2*p n)) (fun q hq => ?_)
      (slope_tilt ht) hd fun n q _ => ?_
    · exact (aboveMean_limit hq hp).neg
    · simpa using secants (T n) (p n) q 0

theorem chosen_eq (T : Fit n) (p : ℝ) (X : Fin n → ℝ) : chosenLoss T p X - 1/48 =
    (takesFitted T p).indicator (excess T) X + (takesFitted T p)ᶜ.indicator (fun X => height X mid) X := by
  unfold chosenLoss
  by_cases h : X ∈ takesFitted T p
  · simp [h,ise_eq,excess]
  · simp only [h,ite_false,not_false_eq_true,indicator_of_notMem,indicator_of_mem,mem_compl_iff]
    rw [ise_mid]; ring

theorem chosen_mean (T : Fit n) (p : ℝ) :
    paid T p ≤ widthScale n^2 * ((∫ X, chosenLoss T p X ∂samples n) - 1/48) ∧
    widthScale n^2 * ((∫ X, chosenLoss T p X ∂samples n) - 1/48) ≤ paid T p + fixedCost n := by
  have hS := takes_meas T p
  have i1 := (excess_int T).indicator hS
  have i2 := (height_int n).indicator hS.compl
  have e : (∫ X, chosenLoss T p X ∂samples n) - 1/48 =
      (∫ X in takesFitted T p, excess T X ∂samples n) +
        ∫ X, (takesFitted T p)ᶜ.indicator (fun X => height X mid) X ∂samples n := by
    have h (X) : chosenLoss T p X = 1/48 + ((takesFitted T p).indicator (excess T) X +
        (takesFitted T p)ᶜ.indicator (fun X => height X mid) X) := by
      rw [← chosen_eq]; ring
    simp_rw [h]
    have i3 : Integrable (fun X => (takesFitted T p).indicator (excess T) X +
        (takesFitted T p)ᶜ.indicator (fun X => height X mid) X) (samples n) := i1.add i2
    rw [integral_add (integrable_const _) i3,integral_const,probReal_univ,one_smul,
      add_sub_cancel_left,integral_add i1 i2,integral_indicator hS]
  have h0 : 0 ≤ ∫ X, (takesFitted T p)ᶜ.indicator (fun X => height X mid) X ∂samples n :=
    integral_nonneg fun X => indicator_nonneg (fun X _ => height_pos X mid) X
  have h1 := integral_mono i2 (height_int n) fun X =>
    indicator_le_self' (fun X _ => height_pos X mid) X
  have hm := sq_nonneg (widthScale n)
  rw [e,mul_add]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hm h0),add_le_add_right (mul_le_mul_of_nonneg_left h1 hm) _⟩

/-- Any price difference p with n^(2/3) p → t > 0. -/
theorem near_ties_price (T : ∀ n, Fit n) {p : ℕ → ℝ} {t : ℝ} (ht : 0 < t)
    (hp : Tendsto (fun n => widthScale n^2 * p n) atTop (𝓝 t)) :
    Tendsto (fun n => (samples n).real (takesFitted (T n) (p n))) atTop (𝓝 (tail t)) ∧
    Tendsto (fun n => widthScale n^2 * ((∫ X, chosenLoss (T n) (p n) X ∂samples n) - 1/48))
      atTop (𝓝 (tailMean t/3)) := by
  obtain ⟨h1,h2⟩ := paid_limit T ht hp
  refine ⟨h1,tendsto_of_tendsto_of_tendsto_of_le_of_le h2 (by simpa using h2.add fixedCost_zero)
    (fun n => (chosen_mean (T n) (p n)).1) fun n => (chosen_mean (T n) (p n)).2⟩

/-- Perfect correction still takes the fitted cut with a chance that tends to P(M > 4C/3), strictly
between 0 and 1, and its scaled extra loss tends to E[M; M > 4C/3]/3 > 0. The better of the two
histograms for each sample has scaled extra loss tending to zero. -/
theorem near_ties (T : ∀ n, Fit n) :
    let p := fun n => optimism (T n) - fixedOptimism n
    Tendsto (fun n => (samples n).real (takesFitted (T n) (p n))) atTop (𝓝 (tail (4*constant/3))) ∧
    Tendsto (fun n => widthScale n^2 * ((∫ X, chosenLoss (T n) (p n) X ∂samples n) - 1/48))
      atTop (𝓝 (tailMean (4*constant/3)/3)) ∧
    Tendsto (fun n => widthScale n^2 *
      ((∫ X, min (ise X (x ((T n).val X))) (ise X (1/2)) ∂samples n) - 1/48)) atTop (𝓝 0) ∧
    tail (4*constant/3) ∈ Ioo (0:ℝ) 1 ∧ 0 < tailMean (4*constant/3) := by
  have hC := constant_pos
  have ht : 0 < 4*constant/3 := by positivity
  have hp : Tendsto (fun n => widthScale n^2 * (optimism (T n) - fixedOptimism n)) atTop
      (𝓝 (4*constant/3)) := by
    have h := (linear_cic T).2.2.sub (fixedCost_zero.const_mul 2)
    rw [mul_zero,sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [fixedOptimism_eq hn]; unfold fixedCost; ring
  obtain ⟨h1,h2⟩ := near_ties_price T ht hp
  refine ⟨h1,h2,?_,⟨tail_pos _,tail_lt_one (by linarith)⟩,
    (mul_pos ht (tail_pos _)).trans_le (tailMean_ge _)⟩
  have key (n : ℕ) : 0 ≤ (∫ X, min (ise X (x ((T n).val X))) (ise X (1/2)) ∂samples n) - 1/48 ∧
      (∫ X, min (ise X (x ((T n).val X))) (ise X (1/2)) ∂samples n) - 1/48 ≤
        ∫ X, height X mid ∂samples n := by
    have h (X : Fin n → ℝ) : min (ise X (x ((T n).val X))) (ise X (1/2)) =
        1/48 + min (excess (T n) X) (height X mid) := by
      rw [ise_eq,ise_mid,min_add_add_left]; rfl
    have i : Integrable (fun X => min (excess (T n) X) (height X mid)) (samples n) :=
      (excess_int (T n)).inf (height_int n)
    simp_rw [h]
    rw [integral_add (integrable_const _) i,integral_const,probReal_univ,one_smul,add_sub_cancel_left]
    exact ⟨integral_nonneg fun X => le_min (bounds X _).1.1 (height_pos X mid),
      integral_mono i (height_int n) fun X => min_le_right _ _⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds fixedCost_zero
    (fun n => mul_nonneg (sq_nonneg _) (key n).1)
    fun n => mul_le_mul_of_nonneg_left (key n).2 (sq_nonneg _)

end OracleCount.HistogramAIC.Linear
