module

public import IntrinsicBudget.Sharp
public import SharpRisk.Main
public import Tolerance.Budget
import Mathlib.Tactic

/-! # The residual rule without a bound on the number of bins

The rule counts the observations in equal fine cells. It chooses a number of blocks with an unbiased
risk score, cuts every block into equal parts, and among all histograms on the fine grid with these
cuts it takes the one closest to its own best line on each block. `residual_sharp`: its risk has the
constant of the oracle for every density in H¹[0,1].

The limit under a budget of l n^(1/3) bins, G(l), is known (`IntrinsicBudget`), and G(l) tends to the
constant of the oracle (`budget_top`). The best histogram with this budget is a competitor of the
rule without a budget. This gives G(l) as an upper bound for every l, but for one case: the forced
cuts alone are more than the budget. Then the regular histogram on the forced cuts is the
competitor. It has short bins, and the case costs at most 12‖f'‖²/l². -/

open MeasureTheory Filter
open scoped Topology RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic.Dyadic
open GeneralPilot Budget Layout

variable {l : ℝ} {n : ℕ} {f : ℝ → ℝ}

/-- The histograms the rule may choose from: on the fine grid, with all forced cuts. -/
def allowed (n : ℕ) (X : Samples n) : Finset Bins := paths n (rule n X)

/-- Squared distance of a histogram to its best fit by one line on each block. -/
def ownResidual (n : ℕ) (X : Samples n) (B : Bins) : ℝ :=
  ‖(trends (2^(rule n X).val) 1)ᗮ.starProjection (vector X B)‖^2

/-- The regular histogram on the forced cuts. -/
def forced (n : ℕ) (X : Samples n) : Bins := Regular.partition (2^depth (rule n X))

theorem forced_mem (n : ℕ) (X : Samples n) : forced n X ∈ allowed n X :=
  path_iff.mpr ⟨Regular.free (by positivity), Regular.grid (depth_le _), Regular.pins le_rfl⟩

theorem forced_loss (h : H1Density f) (hn : 0 < n) (X : Samples n) :
    histLoss f X (forced n X) ≤
      (1/((2^depth (rule n X) : ℕ):ℝ))^2 * Regular.energy f + fluctuation h (counts X)^2 := by
  let N := 2^depth (rule n X)
  have hp : 0 < N := by positivity
  let g := (Set.Ioc (0:ℝ) 1).indicator (deriv f)
  let V (i : ℕ) := ∫ z in cut N i..cut N (i+1), g z ^ 2
  have hv : ∑ a : Fin N, V a.val = Regular.energy f := by
    rw [Fin.sum_univ_eq_sum_range V]
    have he := intervalIntegral.sum_integral_adjacent_intervals (a := cut N)
      (n := N) (μ := volume) (fun i _ => h.dens.sq (cut N i) (cut N (i+1)))
    rw [cut_last hp,show cut N 0 = 0 by simp [cut]] at he
    exact he
  refine le_trans ?_ (add_le_add_right (fluctuation_bound h hn X) _)
  change histLoss f X (Regular.partition N) ≤ (1/(N:ℝ))^2 * Regular.energy f +
    (N:ℝ) * ∑ j ∈ Finset.range N, (delta f X N j)^2
  rw [← histLoss_ext f,(Regular.free hp).histLoss_cont X h.dens.cont,lossOf,
    Regular.partition,Finset.sum_image (Regular.bin_inj hp).injOn,← hv,
    ← Fin.sum_univ_eq_sum_range (fun j => (delta f X N j)^2),
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have he := h.dens.loss_le (X := X) (cut_inc hp (Nat.lt_succ_self a.val))
  rw [show cut N (a.val+1) - cut N a.val = 1/N by unfold cut; push_cast; ring] at he
  exact he.trans_eq (by unfold V g delta; field_simp)

/-- If the forced cuts fit the budget, the menu with the budget is part of the menu without. -/
theorem capped_cases (n : ℕ) (X : Samples n) {C : Bins}
    (hC : C ∈ (affineModel l).grid.capped.paths n X) :
    C ∈ allowed n X ∨ limitBins l n < 2^depth (rule n X) := by
  rcases Nat.lt_or_ge (limitBins l n) (2^depth (rule n X)) with h | h
  · exact Or.inr h
  left
  have hne : ((allowed n X).filter fun B => B.card ≤ limitBins l n).Nonempty :=
    ⟨forced n X, Finset.mem_filter.mpr ⟨forced_mem n X, (Regular.size (by positivity)).trans_le h⟩⟩
  change C ∈ restrictBins (allowed n X) (limitBins l n) _ at hC
  simp only [restrictBins, hne, ↓reduceIte] at hC
  exact (Finset.mem_filter.mp hC).1

private theorem good_case {s c a v w η : ℝ} (hη : 0 < η) (hs : 0 ≤ s)
    (h : s ≤ c + 2 * (a * c + 2 * v + w)) :
    s^2 ≤ (1+η) * c^2 + (48 + 48/η) * ((a*c)^2 + v^2 + w^2) := by
  let z := a*c + 2*v + w
  have h1 : s^2 ≤ (c + 2*z)^2 := pow_le_pow_left₀ hs h 2
  have h2 : (c + 2*z)^2 ≤ (1+η)*c^2 + (4 + 4/η)*z^2 := by
    have : 0 ≤ (η*c - 2*z)^2/η := by positivity
    have e : (η*c - 2*z)^2/η = η*c^2 - 4*c*z + 4/η*z^2 := by field_simp; ring
    linarith
  have h3 : z^2 ≤ 12 * ((a*c)^2 + v^2 + w^2) := by
    unfold z
    nlinarith [sq_nonneg (a*c - 2*v), sq_nonneg (a*c - w), sq_nonneg (2*v - w),
      sq_nonneg (a*c), sq_nonneg w]
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 + 4/η)
  calc _ ≤ _ := h1.trans h2
    _ ≤ (1+η)*c^2 + (4 + 4/η) * (12 * ((a*c)^2 + v^2 + w^2)) := by linarith
    _ = _ := by ring

private theorem bad_case {s c a v w : ℝ} (ha : a ≤ 1/2) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (h : s ≤ c + 2 * (a * c + 2 * v + w)) :
    s^2 ≤ 12 * c^2 + 48 * v^2 + 12 * w^2 := by
  have h0 : s ≤ 2*c + 4*v + 2*w := by nlinarith
  refine (pow_le_pow_left₀ hs h0 2).trans ?_
  nlinarith [sq_nonneg (2*c - 4*v), sq_nonneg (2*c - 2*w), sq_nonneg (4*v - 2*w)]

/-- A measurable choice among the exact minimizers of the residual, without a bound on the number of
bins. -/
def ResidualRule (H : ∀ n, Samples n → Bins) : Prop :=
  ∀ n, (∀ B, MeasurableSet {X | H n X = B}) ∧
    ∀ X, H n X ∈ allowed n X ∧ ∀ B ∈ allowed n X, ownResidual n X (H n X) ≤ ownResidual n X B

theorem allowed_reads (n : ℕ) : Reads (pool n) (allowed n) :=
  fun X Y he => congrArg (fun c => paths n (select n c)) (pool_reads n X Y he)

theorem allowed_valid {X : Samples n} {B : Bins} (hb : B ∈ allowed n X) :
    B ⊆ pool n ∧ FreePartition B := (affineModel 1).grid.valid n X B hb

/-- One such rule exists. It uses the counts of the fine cells only. -/
theorem exists_rule : ∃ H, ResidualRule H ∧ ∀ n, CountableRule (H n) := by
  have aux (n : ℕ) (X Y : Samples n) (he : table (pool n) X = table (pool n) Y)
      (B) (hb : B ∈ allowed n X) : ownResidual n X B = ownResidual n Y B := by
    have hv : vector X B = vector Y B := by
      unfold vector
      exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq (same_hist he (allowed_valid hb).1))
    have hi : rule n X = rule n Y := congrArg (select n) (pool_reads n X Y he)
    have h1 (i j : Scale n) (hij : i = j) (z : Space) :
        ‖(trends (2^i.val) 1)ᗮ.starProjection z‖^2 = ‖(trends (2^j.val) 1)ᗮ.starProjection z‖^2 := by
      subst hij; rfl
    unfold ownResidual
    rw [hv]
    exact h1 _ _ hi _
  choose H _ hc hm using fun n => select_menu _ _ (allowed_reads n) (fun X => ⟨_,forced_mem n X⟩)
    (ownResidual n) (aux n)
  exact ⟨H,fun n => ⟨(hc n).level,hm n⟩,hc⟩

theorem rule_integrable {H : ∀ n, Samples n → Bins} (hs : ResidualRule H) (f : ℝ → ℝ)
    (μ : Measure (Samples n)) [IsFiniteMeasure μ] :
    Integrable (fun X => histLoss f X (H n X)) μ := by
  classical
  have he : (fun X => histLoss f X (H n X)) = fun X =>
      ∑ b ∈ (pool n).powerset, {Y | H n Y = b}.indicator (fun Y => histLoss f Y b) X := by
    funext X
    rw [Finset.sum_eq_single_of_mem (H n X)
      (Finset.mem_powerset.mpr (allowed_valid ((hs n).2 X).1).1)]
    · simp
    intro b _ hb
    exact Set.indicator_of_notMem (fun h : H n X = b => hb h.symm) _
  rw [he]
  refine integrable_finsetSum _ fun b hb => Integrable.indicator ?_ ((hs n).1 b)
  have hr : Reads (pool n) (fun _ : Samples n => b) := fun _ _ _ => rfl
  exact (hr.loss (fun _ => Finset.mem_powerset.mp hb) f).integrable μ

/-- The upper bound for one budget l and one η. -/
theorem residual_upper (h : H1Density f) {H : ∀ n, Samples n → Bins} (hs : ResidualRule H)
    (hl : 0 < l) {η : ℝ} (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, rate n * ∫ X, histLoss f X (H n X) ∂sampleLaw f n ≤
      (1+η) * budgetG f l + 12 * Regular.energy f / l^2 + ε := by
  have hp := sampleLaw_prob h
  let d := (affineModel l).grid.capped
  obtain ⟨C,hh,⟨M,hM,bound⟩,ho⟩ := (affineModel l).sharpMenu hl h
  obtain ⟨A,B,ht⟩ := count_bias h
  let err (n) (i : Scale n) := (layout i).lineLoss (ext f) (A n i) (B n i)
  have he0 (n i) : 0 ≤ err n i := line_nonneg _ _ _
  let a : Statistic := fun n X => angle (rule n X)
  let v : Statistic := fun n X => err n (rule n X)
  let w : Statistic := fun _ X => fluctuation h (counts X)
  let o : Statistic := fun n X => histLoss f X (C n X)
  let K := 48 + 48/η
  have hK : 48 ≤ K := by unfold K; linarith [show 0 < 48/η by positivity]
  have ha0 (n X) : 0 ≤ a n X := by unfold a angle; positivity
  have ha1 (n X) : a n X ≤ 1/2 := by
    unfold a angle
    exact one_div_le_one_div_of_le (by norm_num)
      (le_self_pow₀ (by norm_num) (by unfold split; omega))
  have io (n) : Reads (pool n) (o n) :=
    (hh n).1.loss (fun X => (d.valid n X _ ((hh n).2.2 X).1).1) f
  have ra (n) : Reads (pool n) (a n) :=
    fun X Y he => congrArg (fun c => angle (select n c)) (pool_reads n X Y he)
  have rv (n) : Reads (pool n) (v n) :=
    fun X Y he => congrArg (fun c => err n (select n c)) (pool_reads n X Y he)
  have rw' (n) : Reads (pool n) (w n) :=
    fun X Y he => congrArg (fluctuation h) (pool_reads n X Y he)
  have i2 (n) : Integrable (fun X => (rate n * o n X)^2) (sampleLaw f n) :=
    Reads.integrable (D := pool n) (by intro X Y he; beta_reduce; rw [io n X Y he]) _
  have iu (n) : Integrable (fun X => (a n X * √(o n X))^2) (sampleLaw f n) :=
    Reads.integrable (D := pool n) (by intro X Y he; beta_reduce; rw [ra n X Y he,io n X Y he]) _
  have ia (n) : Integrable (fun X => a n X ^ 2) (sampleLaw f n) :=
    Reads.integrable (D := pool n) (by intro X Y he; beta_reduce; rw [ra n X Y he]) _
  have iv (n) : Integrable (v n) (sampleLaw f n) := (rv n).integrable _
  have iw (n) : Integrable (fun X => w n X ^ 2) (sampleLaw f n) :=
    Reads.integrable (D := pool n) (by intro X Y he; beta_reduce; rw [rw' n X Y he]) _
  have hr (n) : 0 ≤ rate n := by unfold rate; positivity
  have osq (n X) : √(o n X)^2 = o n X := Real.sq_sqrt (histLoss_nonneg _ _ _)
  have leak := leakage_limit a (fun n X => √(o n X)) M hM
    (fun n X => (ha1 n X).trans (by norm_num)) ha0 ia
    (fun n => by simp only [osq]; exact i2 n) iu hr (count_angle h)
    (fun n => by simp only [osq]; exact bound n)
  have lim : Tendsto (fun n => (1+η) * (rate n * ∫ X, o n X ∂sampleLaw f n) +
      K * (rate n * (∫ X, (a n X * √(o n X))^2 ∂sampleLaw f n) +
        rate n * (∫ X, v n X ∂sampleLaw f n) + rate n * ∫ X, w n X ^ 2 ∂sampleLaw f n))
      atTop (𝓝 ((1+η) * budgetG f l + K * (0 + 0 + 0))) :=
    (ho.const_mul _).add (((leak.add ht).add (count_noise h)).const_mul K)
  filter_upwards [lim.eventually_le_const (show _ < (1+η) * budgetG f l + ε by simpa using hε),
    eventually_gt_atTop 0] with n hn hn0
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  have hrT : rate n = ((n:ℝ)^(1/3:ℝ))^2 := by
    unfold rate; rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  let E := 12 * Regular.energy f / (l * (n:ℝ)^(1/3:ℝ))^2
  have hE0 := Regular.energy_nonneg f
  have key (X : Samples n) : histLoss f X (H n X) ≤
      (1+η) * o n X + K * ((a n X * √(o n X))^2 + v n X + w n X ^ 2) + E := by
    have hmem := ((hs n).2 X).1
    obtain ⟨Q,hQ,h1,h2,h3⟩ := affine_geometry l h n hn0 X (A n (rule n X)) (B n (rule n X))
    have hv2 : √(err n (rule n X))^2 = v n X := Real.sq_sqrt (he0 _ _)
    have step {D : Bins} (hD : D ∈ allowed n X) : √(histLoss f X (H n X)) ≤
        √(histLoss f X D) + 2 * (a n X * √(histLoss f X D) + 2 * √(err n (rule n X)) + w n X) := by
      rw [root_loss (h1_memLp h),root_loss (h1_memLp h)]
      have hb := root_bound (trends (2^(rule n X).val) 1) Q (f := (h1_memLp h).toLp f)
        (H := vector X (H n X)) (C := vector X D) (ha0 n X) (ha1 n X) h1 (((hs n).2 X).2 _ hD)
      have h4 := h3 _ hmem
      have h2' : ‖(trends (2^(rule n X).val) 1)ᗮ.starProjection ((h1_memLp h).toLp f)‖ ≤
        √(err n (rule n X)) := h2
      change _ ≤ _ + 2 * (_ + _ + fluctuation h (counts X))
      linarith
    have hsq : √(histLoss f X (H n X))^2 = histLoss f X (H n X) :=
      Real.sq_sqrt (histLoss_nonneg _ _ _)
    have hEE : 0 ≤ E := by unfold E; positivity
    have p1 : 0 ≤ (a n X * √(o n X))^2 := sq_nonneg _
    have p2 : 0 ≤ v n X := he0 _ _
    have p3 : 0 ≤ w n X ^ 2 := sq_nonneg _
    have p4 : 0 ≤ o n X := histLoss_nonneg _ _ _
    rcases capped_cases (l := l) n X ((hh n).2.2 X).1 with hc | hc
    · have := good_case hη (Real.sqrt_nonneg _) (step hc)
      rw [hsq,hv2,osq n X] at this
      exact this.trans (le_add_of_nonneg_right hEE)
    · have h5 := bad_case (ha1 n X) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (step (forced_mem n X))
      rw [hsq,hv2,Real.sq_sqrt (histLoss_nonneg _ _ _)] at h5
      have h6 := forced_loss h hn0 X
      have h7 : l * (n:ℝ)^(1/3:ℝ) ≤ ((2^depth (rule n X) : ℕ):ℝ) :=
        (Nat.lt_floor_add_one _).le.trans
          (by exact_mod_cast Nat.lt_of_le_of_lt (le_max_right _ _) hc)
      have h8 : 12 * ((1/((2^depth (rule n X) : ℕ):ℝ))^2 * Regular.energy f) ≤ E := by
        have : (1/((2^depth (rule n X) : ℕ):ℝ))^2 ≤ (1/(l * (n:ℝ)^(1/3:ℝ)))^2 :=
          pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by positivity) h7) 2
        calc _ ≤ 12 * ((1/(l * (n:ℝ)^(1/3:ℝ)))^2 * Regular.energy f) := by gcongr
          _ = E := by unfold E; field_simp
      have h9 : 48 * ((a n X * √(o n X))^2 + v n X + w n X ^ 2) ≤
          K * ((a n X * √(o n X))^2 + v n X + w n X ^ 2) :=
        mul_le_mul_of_nonneg_right hK (by positivity)
      have h10 : 0 ≤ (1+η) * o n X := by positivity
      change _ ≤ 12 * _ + 48 * v n X + 12 * w n X ^ 2 at h5
      change _ ≤ _ + w n X ^ 2 at h6
      linarith
  have i0 : Integrable (o n) (sampleLaw f n) := (io n).integrable _
  have iR : Integrable (fun X => (a n X * √(o n X))^2 + v n X + w n X ^ 2) (sampleLaw f n) :=
    ((iu n).add (iv n)).add (iw n)
  have hint := integral_mono (rule_integrable hs f (sampleLaw f n))
    (((i0.const_mul (1+η)).add (iR.const_mul K)).add (integrable_const E)) key
  have e1 : (∫ X, ((1+η) * o n X + K * ((a n X * √(o n X))^2 + v n X + w n X ^ 2) + E)
      ∂sampleLaw f n) = (1+η) * (∫ X, o n X ∂sampleLaw f n) +
        K * ((∫ X, (a n X * √(o n X))^2 ∂sampleLaw f n) + (∫ X, v n X ∂sampleLaw f n) +
          ∫ X, w n X ^ 2 ∂sampleLaw f n) + E := by
    have j1 : Integrable (fun X => (1+η) * o n X) (sampleLaw f n) := i0.const_mul _
    have j2 : Integrable (fun X => K * ((a n X * √(o n X))^2 + v n X + w n X ^ 2))
      (sampleLaw f n) := iR.const_mul K
    have j3 : Integrable (fun X => (1+η) * o n X + K * ((a n X * √(o n X))^2 + v n X + w n X ^ 2))
      (sampleLaw f n) := j1.add j2
    have j4 : Integrable (fun X => (a n X * √(o n X))^2 + v n X) (sampleLaw f n) :=
      (iu n).add (iv n)
    rw [integral_add j3 (integrable_const E),integral_add j1 j2,integral_const_mul,
      integral_const_mul,integral_add j4 (iw n),integral_add (iu n) (iv n)]
    simp
  have e2 : rate n * E = 12 * Regular.energy f / l^2 := by
    rw [hrT]; unfold E; field_simp
  have h11 := mul_le_mul_of_nonneg_left (hint.trans_eq e1) (hr n)
  calc _ ≤ _ := h11
    _ = ((1+η) * (rate n * ∫ X, o n X ∂sampleLaw f n) +
      K * (rate n * (∫ X, (a n X * √(o n X))^2 ∂sampleLaw f n) +
        rate n * (∫ X, v n X ∂sampleLaw f n) + rate n * ∫ X, w n X ^ 2 ∂sampleLaw f n)) +
        rate n * E := by ring
    _ ≤ _ := by rw [e2]; linarith

/-- **The residual rule has the constant of the oracle.** Every measurable choice among the exact
minimizers, without a bound on the number of bins, for every density in H¹[0,1]. The second limit
compares with the best histogram for the same sample, with any edges. -/
theorem residual_sharp {H : ∀ n, Samples n → Bins} (hs : ResidualRule H) (h : H1Density f) :
    (∀ n, Integrable (fun X => histLoss f X (H n X)) (sampleLaw f n)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (H n X) ∂sampleLaw f n) atTop
      (𝓝 (SharpRisk.sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, (histLoss f X (H n X) - oracleLoss f X) ∂sampleLaw f n) atTop (𝓝 0) := by
  have hp := sampleLaw_prob h
  have hi (n) := rule_integrable (n := n) hs f (sampleLaw f n)
  have hle (n) (X : Samples n) : oracleLoss f X ≤ histLoss f X (H n X) :=
    oracleLoss_le f X (allowed_valid ((hs n).2 X).1).2
  have hio (n) : Integrable (fun X : Samples n => oracleLoss f X) (sampleLaw f n) :=
    (hi n).mono' (measurable_oracleLoss h n).aestronglyMeasurable (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (oracleLoss_nonneg _ _)]; exact hle n X)
  have hor := SharpRisk.oracle_tendsto h
  have hmain : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (H n X) ∂sampleLaw f n)
      atTop (𝓝 (Tolerance.oracleC f)) := by
    refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
    · filter_upwards [hor.eventually_const_lt hb] with n hn
      exact hn.trans_le (mul_le_mul_of_nonneg_left (integral_mono (hio n) (hi n) (hle n))
        (by positivity))
    · have h1 : Tendsto (fun l : ℝ => (1+1/l) * budgetG f l + 12 * Regular.energy f / l^2) atTop
          (𝓝 ((1+0) * Tolerance.oracleC f + 0)) :=
        ((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).mul
          (Tolerance.budget_top h)).add
          (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)))
      rw [add_zero,add_zero,one_mul] at h1
      obtain ⟨l,h2,hl⟩ := ((h1.eventually_lt_const hb).and (eventually_gt_atTop 0)).exists
      filter_upwards [residual_upper h hs hl (show 0 < 1/l by positivity)
        (half_pos (sub_pos.mpr h2))] with n hn
      change rate n * _ < b
      linarith
  refine ⟨hi,hmain,?_⟩
  have hd := hmain.sub hor
  rw [show Tolerance.oracleC f = SharpRisk.sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)
    from rfl,sub_self] at hd
  refine hd.congr fun n => ?_
  rw [integral_sub (hi n) (hio n),mul_sub]

end OracleCount.Intrinsic.Dyadic
