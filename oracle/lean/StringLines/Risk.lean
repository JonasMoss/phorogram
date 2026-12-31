module

public import StringLines.Scale
public import TautString.Risk
public import SharpRisk.Pilot
public import SharpCount.BorelCompleted
public import JumpRisk.Fit
public import Information.Cells
import Mathlib.Tactic

/-! # Histograms fitted to straight lines through averages of the taut string

`lines_rule`: for every radius r/√n and all k n, lam n with `Window` there is one measurable rule,
which does not know the density. Where the string turns one way and its bins are short it joins the
averages of the string over k bins by straight lines, elsewhere it keeps the slope of the string, and
it fits a histogram to the result. For every piecewise monotone density with a piecewise Lipschitz
derivative that is not zero almost everywhere, the risk of the rule has the oracle's constant.

`lines_risk`: the squared error of the pilot is o(n^{-2/3}). At a point x with f'(x) ≠ 0 the lines are
used for large n (`point_zero`). At every x the pilot is not much worse than the string (`point_dom`).
The risk of the string converges, so Pratt's lemma applies. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.StringLines
open StringSlope GeneralPilot TautString SharpRisk JumpRisk
open SharpCount (sample_regular reg_injective)

variable {f : ℝ → ℝ} {Z : Finset ℝ} {k : ℕ → ℕ} {lam : ℕ → ℝ} {H M r0 x : ℝ}

/-! ### The error on quiet blocks -/

/-- The scale of the error of an average. -/
def avgErr (M H : ℝ) (k : ℕ → ℕ) (n : ℕ) : ℝ := 40*M*avgScale (2048*M^2*H^2) k n

/-- The bound for the squared error at x on a quiet block. -/
def lineErr (Z : Finset ℝ) (M H : ℝ) (k : ℕ → ℕ) (lam : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  errSq Z (lam n) (avgErr M H k n + H*lam n^2) (avgErr M H k n + H*lam n) x

theorem avgErr_lim (W : Window k lam) :
    Tendsto (fun n => cube n^2 * avgErr M H k n^2) atTop (𝓝 0) := by
  have := (avgScale_lim (k := k) (C := 2048*M^2*H^2) (by positivity) W.many).const_mul ((40*M)^2)
  rw [mul_zero] at this
  refine this.congr fun n => ?_
  rw [cube_sq]; unfold avgErr; ring

theorem inner_lim (W : Window k lam) :
    Tendsto (fun n => cube n^2 * (avgErr M H k n + H*lam n^2)^2) atTop (𝓝 0) := by
  have h1 := ((avgErr_lim (M := M) (H := H) W).const_mul 2).add (W.small.const_mul (2*H^2))
  simp only [mul_zero, add_zero] at h1
  refine squeeze_zero' (.of_forall fun n => by positivity) ?_ h1
  filter_upwards [W.lam_zero.eventually_le_const zero_lt_one] with n hn
  have h0 := (W.pos n).le
  rw [← cube_sq]
  have h2 : (avgErr M H k n + H*lam n^2)^2 ≤ 2*avgErr M H k n^2 + 2*H^2*lam n^3 := by
    have : lam n^4 ≤ lam n^3 := pow_le_pow_of_le_one h0 hn (by norm_num)
    nlinarith [sq_nonneg (avgErr M H k n - H*lam n^2), mul_le_mul_of_nonneg_left this (sq_nonneg H)]
  calc _ ≤ cube n^2 * (2*avgErr M H k n^2 + 2*H^2*lam n^3) := by gcongr
    _ = _ := by ring

theorem lineErr_int (W : Window k lam) :
    Tendsto (fun n => cube n^2 * ∫ x, lineErr Z M H k lam n x ∂unitVol) atTop (𝓝 0) := by
  have h1 := (inner_lim (M := M) (H := H) W).add
    ((((avgErr_lim (M := M) (H := H) W).mul W.lam_zero).const_mul (4*(Z.card:ℝ))).add
      (W.small.const_mul (4*(Z.card:ℝ)*H^2)))
  simp only [mul_zero, add_zero] at h1
  refine squeeze_zero (fun n => mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => errSq_nonneg))
    (fun n => ?_) h1
  have h0 := (W.pos n).le
  have h2 : (avgErr M H k n + H*lam n)^2 ≤ 2*avgErr M H k n^2 + 2*H^2*lam n^2 := by
    nlinarith [sq_nonneg (avgErr M H k n - H*lam n)]
  rw [← cube_sq]
  calc _ ≤ cube n^2 * ((avgErr M H k n + H*lam n^2)^2 +
        Z.card*(2*lam n*(2*avgErr M H k n^2 + 2*H^2*lam n^2))) := by
        refine mul_le_mul_of_nonneg_left ((errSq_int Z h0 _ _).2.trans ?_) (sq_nonneg _)
        gcongr
    _ = _ := by ring

theorem lineErr_point (W : Window k lam) (hx : x ∉ Z) :
    Tendsto (fun n => cube n^2 * lineErr Z M H k lam n x) atTop (𝓝 0) := by
  refine (inner_lim (M := M) (H := H) W).congr' ?_
  have : ∀ᶠ n in atTop, ∀ z ∈ Z, lam n < |x-z| := (Filter.eventually_all_finset Z).mpr fun z hz =>
    W.lam_zero.eventually_lt_const (abs_pos.mpr (sub_ne_zero.mpr fun e => hx (e ▸ hz)))
  filter_upwards [this] with n hn
  unfold lineErr errSq
  rw [Finset.sum_eq_zero fun z hz => indicator_of_notMem (fun h => ?_) _, add_zero]
  exact absurd (hn z hz) (not_lt.mpr (abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩))

/-! ### One sample -/

theorem good_rare (h : H1Density f) (hk : Tendsto (fun n => (k n : ℝ) / Real.log n) atTop atTop) :
    Rare f fun n X => GridErr f n X ∧ NoRun f (k n) n X :=
  (gridErr_rare h).and h (runs_rare h hk)

/-- What a good sample gives, for all x at once. -/
theorem sample_bounds (hf : H1Density f) (h : PieceSmooth f Z H) (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hM1 : 1 ≤ M) (W : Window k lam) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ᶠ n : ℕ in atTop, ∀ X, Good X → IsLines X (r0/√n) (k n) (lam n) (g n X)) :
    ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, GridErr f n X ∧ NoRun f (k n) n X →
      SmallNoise f X (40*M^2) (scale n) ∧ ∃ B v m t w, IsString X (r0/√n) B v ∧
        Taut (upCdf X) (loCdf X) (path B v) (r0/√n) m t w ∧ ∀ x ∈ Ioo (0:ℝ) 1,
          (∀ i, On m (k n) (lam n) t w i x → (g n X x - f x)^2 ≤ lineErr Z M H k lam n x) ∧
          ((∀ i, ¬ On m (k n) (lam n) t w i x) → (g n X x - f x)^2 ≤ (stepFn B v x - f x)^2) := by
  filter_upwards [hs, scale_zero.eventually_le_const zero_lt_one,
    (window_log W.many).eventually_gt_atTop (81*M), log_top.eventually_ge_atTop 1,
    eventually_ge_atTop 3, eventually_ge_atTop ⌈2*M⌉₊, eventually_ge_atTop ⌈M^2⌉₊]
    with n a1 a2 a5 hl hn hn1 hn2
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hM2 : M ≤ √n := Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by exact_mod_cast hn2))
  have hr : 0 < scale n := by unfold scale; positivity
  rw [lt_div_iff₀ (by linarith)] at a5
  filter_upwards [sample_regular hf n] with X hX hG
  have hC : 0 ≤ 2048*M^2*H^2 := by positivity
  refine ⟨small_noise hf hM hM1 hn hG.1 hr a2 (scale_cube n), ?_⟩
  obtain ⟨B, v, m, t, w, hB, T, e⟩ := a1 X ⟨reg_injective hX.1, hX.1.mem⟩
  refine ⟨B, v, m, t, w, hB, T, fun x hx => ⟨fun i hi => ?_, fun hi => ?_⟩⟩
  · rw [e]
    exact good_on T hf h hM hM1 hn ((Nat.le_ceil _).trans (by exact_mod_cast hn1)) hM2
      ⟨reg_injective hX.1, hG.1, hG.2⟩ a5 (avgScale_nonneg hC n) (avgScale_pow hC n).le hx hi
  · have hx' := Ioo_subset_Icc_self hx
    obtain ⟨i, i1, i2⟩ := bin_of T ⟨hx.1.le, hx.2⟩
    rw [e, slope_piece hB T i1 i2]
    exact good_off T (hf.nonneg x hx') ((hM x hx').trans hM2) hi i1 i2

/-- The mean of a loss that has a bound V on an event with a rare complement. -/
theorem rare_mean (hf : H1Density f) {n : ℕ} (hn : 0 < n) {P : ℝ} {E : (Fin n → ℝ) → Prop}
    (hP : (sampleLaw f n).real {X | ¬ E X} ≤ P/(n:ℝ)^2) {Y V : (Fin n → ℝ) → ℝ}
    (hY : AEStronglyMeasurable Y (sampleLaw f n)) (hY0 : ∀ X, 0 ≤ Y X) (hYn : ∀ X, Y X ≤ n)
    (hV : Integrable V (sampleLaw f n)) (hV0 : ∀ X, 0 ≤ V X)
    (h : ∀ᵐ X ∂sampleLaw f n, E X → Y X ≤ V X) :
    ∫ X, Y X ∂sampleLaw f n ≤ ∫ X, V X ∂sampleLaw f n + P/n := by
  have := sampleLaw_prob hf n
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  let Bad : Set (Fin n → ℝ) := toMeasurable (sampleLaw f n) {X | ¬ E X}
  have hBad : MeasurableSet Bad := measurableSet_toMeasurable _ _
  have hBp : (sampleLaw f n).real Bad ≤ P/(n:ℝ)^2 := by
    rw [Measure.real, measure_toMeasurable]; exact hP
  have hi : Integrable Y (sampleLaw f n) := Integrable.of_bound hY (n:ℝ) (ae_of_all _ fun X => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hY0 X)]; exact hYn X)
  have h2 : ∫ X, Y X ∂sampleLaw f n ≤ ∫ X, (V X + Bad.indicator (fun _ => (n:ℝ)) X) ∂sampleLaw f n := by
    refine integral_mono_ae hi (hV.add ((integrable_const _).indicator hBad)) ?_
    filter_upwards [h] with X hX
    by_cases hB : X ∈ Bad
    · rw [indicator_of_mem hB]; linarith [hYn X, hV0 X]
    · rw [indicator_of_notMem hB, add_zero]
      exact hX (not_not.mp fun h' => hB (subset_toMeasurable _ _ h'))
  rw [integral_add hV ((integrable_const _).indicator hBad), integral_indicator hBad,
    setIntegral_const, smul_eq_mul] at h2
  refine h2.trans (add_le_add_right ?_ _)
  calc _ ≤ P/(n:ℝ)^2*n := by gcongr
    _ = _ := by field_simp

/-! ### The risk of the pilot -/

section risk
variable (hf : H1Density f) (h : PieceSmooth f Z H) (hr0 : 0 < r0) (W : Window k lam)
  {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : ∀ n, L2Pilot (g n)) (hb : ∀ (n : ℕ) X x, g n X x ∈ Icc 0 √(n:ℝ))
  (hs : ∀ᶠ n : ℕ in atTop, ∀ X, Good X → IsLines X (r0/√n) (k n) (lam n) (g n X))

include hf in
theorem exists_bound : ∃ M, 1 ≤ M ∧ ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn (h1_contOn hf)).bddAbove
  exact ⟨max 1 M, le_max_left _ _, fun x hx => (hM ⟨x, hx, rfl⟩).trans (le_max_right _ _)⟩

include hf hb in
theorem loss_le (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) {n : ℕ} (hn : M ≤ √n) (X : Fin n → ℝ) (x : ℝ) :
    |g n X x - ext f x|^2 ≤ n := by
  have h1 := hb n X x
  have h2 := hf.dens.nonneg x
  have h3 : ext f x ≤ √n := (hM _ (clip_mem x)).trans hn
  rw [← Real.sq_sqrt (Nat.cast_nonneg n)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩) 2

include hf h hr0 W hg hb hs

/-- **At a point with f'(x) ≠ 0 the scaled risk of the pilot tends to zero.** -/
theorem point_zero (hx : x ∈ Ioo (0:ℝ) 1) (hZ : x ∉ Z) (hd : deriv f x ≠ 0) :
    Tendsto (fun n => pointRisk f g n x) atTop (𝓝 0) := by
  obtain ⟨M, hM1, hM⟩ := exists_bound hf
  obtain ⟨σ, c, p, q, hS, hpx, hxq⟩ := h.slant hx hZ hd
  have hc := hS.c0
  obtain ⟨P, hP0, hP⟩ := good_rare hf (window_log W.many)
  set A := 40*M^2 with hAdef
  have hA : 0 ≤ A := by positivity
  obtain ⟨ρ, hρ, h1, h2⟩ : ∃ ρ > 0, p + 3*ρ ≤ x ∧ x + 3*ρ ≤ q := by
    refine ⟨min (x-p) (q-x)/3, by have := sub_pos.mpr hpx; have := sub_pos.mpr hxq; positivity, ?_, ?_⟩
    · linarith [min_le_left (x-p) (q-x)]
    · linarith [min_le_right (x-p) (q-x)]
  set K := 2*(1 + 6*(A+1)/c) with hK
  have hK0 : 0 < K := by positivity
  have z1 := scale_zero.const_mul (8*A)
  have z2 := (root_zero r0).const_mul K
  have z3 := W.block.const_mul K
  have z4 := W.ratio.const_mul (2*K)
  have z5 := scale_sq.const_mul (2*A + 4*A^2/c + 1)
  rw [mul_zero] at z1 z2 z3 z4 z5
  have key : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, GridErr f n X ∧ NoRun f (k n) n X →
      |g n X x - ext f x|^2 ≤ lineErr Z M H k lam n x := by
    filter_upwards [sample_bounds hf h hM hM1 W hs, z1.eventually_lt_const (mul_pos hc hρ),
      scale_zero.eventually_le_const hρ, z2.eventually_lt_const hρ, z3.eventually_le_const hρ,
      z4.eventually_le_const zero_lt_one, z5.eventually_le_const hr0,
      log_top.eventually_ge_atTop 1, eventually_ge_atTop 3] with n a0 a1 a2 a3 a4 a5 a6 hl hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hr : 0 < scale n := by unfold scale; positivity
    have hsn : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn0
    have hsq : 0 < scale n^2 := by positivity
    have a6' : (2*A + 4*A^2/c + 1)*scale n^2 ≤ r0/√n := by rw [le_div_iff₀ hsn]; linarith
    have hT : Tiny A c (scale n) (r0/√n) ρ := ⟨hA, hc, hr, by linarith, a1, a2⟩
    have hpos : 0 ≤ (2*A + 4*A^2/c)*scale n^2 := by positivity
    have hrR : scale n ≤ √(2*(r0/√n)) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hl0 := W.pos n
    rw [← mul_div_assoc, div_le_one hl0] at a5
    filter_upwards [a0] with X hX hG
    obtain ⟨hN, B, v, m, t, w, -, T, h4⟩ := hX hG
    obtain ⟨i, hi⟩ := block_near T hS hf hN hT hrR (Real.sq_sqrt (by positivity)).ge a3 rfl
      (k := k n) (lam := lam n) (x := x) (by linarith) (by linarith) h1 h2
    rw [ext_eq (Ioo_subset_Icc_self hx), sq_abs]
    exact (h4 x hx).1 i hi
  have l2 := (lineErr_point (M := M) (H := H) W hZ).add
    (((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/3 by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul P)
  rw [mul_zero, add_zero] at l2
  refine squeeze_zero' (.of_forall fun n => pointRisk_nonneg n x) ?_ l2
  filter_upwards [key, hP, eventually_gt_atTop 0, eventually_ge_atTop ⌈M^2⌉₊] with n hn hp hn1 hn2
  have hM2 : M ≤ √n := Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by exact_mod_cast hn2))
  have := sampleLaw_prob hf n
  have h3 := rare_mean hf hn1 hp ((err_measurable hf (hg n).meas).comp
    (measurable_prodMk_right (y := x))).aestronglyMeasurable (fun X => sq_nonneg _)
    (fun X => loss_le hf hb hM hM2 X x) (integrable_const (lineErr Z M H k lam n x))
    (fun _ => errSq_nonneg) hn
  rw [integral_const, probReal_univ, one_smul] at h3
  calc pointRisk f g n x ≤ cube n^2 * (lineErr Z M H k lam n x + P/n) := by
        unfold pointRisk; exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = _ := by
        simp only [Function.comp]
        rw [← rate_split hn1, ← cube_sq]; ring

omit hr0 in
/-- **At every point the pilot is not much worse than the string.** -/
theorem point_dom (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hM1 : 1 ≤ M)
    {S : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hS : ∀ᶠ n : ℕ in atTop, ∀ X, Good X → ∀ B v, IsString X (r0/√n) B v → stepFn B v = S n X)
    (hSi : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Ioo (0:ℝ) 1,
      Integrable (fun X => |S n X x - ext f x|^2) (sampleLaw f n)) :
    ∃ P : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x ∈ Ioo (0:ℝ) 1, pointRisk f g n x ≤
      pointRisk f S n x + cube n^2 * lineErr Z M H k lam n x + P * (n:ℝ)^(-(1/3):ℝ) := by
  obtain ⟨P, hP0, hP⟩ := good_rare hf (window_log W.many)
  refine ⟨P, ?_⟩
  filter_upwards [sample_bounds hf h hM hM1 W hs, hS, hSi, hP, eventually_gt_atTop 0,
    eventually_ge_atTop ⌈M^2⌉₊] with n a0 a1 a2 hp hn1 hn2 x hx
  have hM2 : M ≤ √n := Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by exact_mod_cast hn2))
  have := sampleLaw_prob hf n
  have h3 := rare_mean hf hn1 hp ((err_measurable hf (hg n).meas).comp
    (measurable_prodMk_right (y := x))).aestronglyMeasurable (fun X => sq_nonneg _)
    (fun X => loss_le hf hb hM hM2 X x)
    ((a2 x hx).add (integrable_const (lineErr Z M H k lam n x)))
    (fun _ => add_nonneg (by positivity) errSq_nonneg) (by
      filter_upwards [a0, good_ae hf n] with X h4 h5 hG
      obtain ⟨-, B, v, m, t, w, hB, T, h6⟩ := h4 hG
      have e := congrFun (a1 X h5 B v hB) x
      have hx' := ext_eq (f := f) (Ioo_subset_Icc_self hx)
      have e1 : 0 ≤ lineErr Z M H k lam n x := errSq_nonneg
      simp only [Function.comp, Pi.add_apply]
      rw [hx', ← e, sq_abs, sq_abs]
      by_cases hi : ∃ i, On m (k n) (lam n) t w i x
      · obtain ⟨i, hi⟩ := hi
        linarith [(h6 x hx).1 i hi, sq_nonneg (stepFn B v x - f x)]
      · linarith [(h6 x hx).2 (not_exists.mp hi)])
  simp only [Pi.add_apply] at h3
  rw [integral_add (a2 x hx) (integrable_const _), integral_const, probReal_univ, one_smul] at h3
  calc pointRisk f g n x ≤ cube n^2 * ((∫ X, |S n X x - ext f x|^2 ∂sampleLaw f n) +
        lineErr Z M H k lam n x + P/n) := by
        unfold pointRisk; exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = _ := by
        unfold pointRisk
        rw [← rate_split hn1, ← cube_sq]; ring

/-- **The pilot is accurate.** -/
theorem lines_risk (hp : PiecewiseMonotone f) (hd : ∀ᵐ x ∂unitVol, deriv f x ≠ 0) :
    PilotRisk f g := by
  have hprob := hf.prob
  have hU : IsProbabilityMeasure unitVol := ⟨by simp [unitVol]⟩
  obtain ⟨M, hM1, hM⟩ := exists_bound hf
  have hR := radius_root hr0
  obtain ⟨S, H0, hSm, -, hSs⟩ := exists_rule hR
  have hSO : SlopeOf f (fun n => r0/√n) (fun n => r0/√n) S := by
    filter_upwards [hSs] with n hn
    refine ⟨hSm n, ?_⟩
    filter_upwards [good_ae hf n] with X hX
    obtain ⟨⟨B, v, hB⟩, h1⟩ := hn X hX
    exact ⟨_, ⟨le_rfl, le_rfl⟩, B, v, hB, fun x => congrFun (h1 B v hB).1 x⟩
  obtain ⟨C, hC, hdom⟩ := slope_dom hf hp hR hR
  obtain ⟨hSi, hSl⟩ := slope_risk hf hp hR hR hSO
  obtain ⟨P, hdomg⟩ := point_dom hf h W hg hb hs hM hM1
    (hSs.mono fun n hn X hX B v hB => ((hn X hX).2 B v hB).1)
    ((hdom S hSO 1 one_pos).mono fun n ⟨z, _, _, _, z4⟩ x hx => (z4 x hx).1)
  have hI : ∀ᵐ x ∂unitVol, x ∈ Ioo (0:ℝ) 1 := (deriv_ae hf).mono fun x h => h.1
  have hZ : ∀ᵐ x ∂unitVol, x ∉ Z := by unfold unitVol; exact ae_restrict_of_ae h.ae_notMem
  have hpw : Tendsto (fun n : ℕ => P * (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/3 by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul P
    rwa [mul_zero] at this
  let G (n : ℕ) (x : ℝ) : ℝ :=
    pointRisk f S n x + cube n^2 * lineErr Z M H k lam n x + P * (n:ℝ)^(-(1/3):ℝ)
  have hGi : ∀ᶠ n in atTop, Integrable (G n) unitVol := by
    filter_upwards [hSi] with n hn
    exact (hn.2.add ((errSq_int Z (W.pos n).le _ _).1.const_mul _)).add (integrable_const _)
  have hGl : Tendsto (fun n => ∫ x, G n x ∂unitVol) atTop
      (𝓝 (∫ x, tautG * (f x * |deriv f x|)^(2/3:ℝ) ∂unitVol)) := by
    have h1 := (hSl.add (lineErr_int (Z := Z) (M := M) (H := H) W)).add hpw
    rw [add_zero, add_zero] at h1
    have e : ∫ x, tautG * (f x * |deriv f x|)^(2/3:ℝ) ∂unitVol = tautG * roughness f := by
      rw [integral_const_mul, unitVol, ← intervalIntegral.integral_of_le zero_le_one]; rfl
    rw [e]
    refine h1.congr' ?_
    filter_upwards [hSi] with n hn
    have i1 := (errSq_int Z (W.pos n).le (avgErr M H k n + H*lam n^2)
      (avgErr M H k n + H*lam n)).1.const_mul (cube n^2)
    have i2 := integral_add (hn.2.add i1) (integrable_const (P * (n:ℝ)^(-(1/3):ℝ)))
    have i3 := integral_add hn.2 i1
    simp only [Pi.add_apply] at i2
    simp only [G, lineErr]
    rw [i2, i3, integral_const_mul, integral_const, probReal_univ, one_smul]
  -- Pratt's lemma
  have hzero : Tendsto (fun n => ∫ x, pointRisk f g n x ∂unitVol) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := (hGi.and hdomg).exists_forall_of_atTop
    have hN' (n : ℕ) := hN (n+N) (by omega)
    have hsh := tendsto_add_atTop_nat N
    have hp := pratt (μ := unitVol) (φ := fun n x => pointRisk f g (n+N) x) (G := fun n => G (n+N))
      (φ' := fun _ => 0) (G' := fun x => tautG * (f x * |deriv f x|)^(2/3:ℝ))
      (fun n => (pointRisk_meas hf (hg _).meas).aestronglyMeasurable) (fun n => (hN' n).1)
      ((((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (Information.riskDensity_integrable hf)) : Integrable _ unitVol).const_mul _)
      (fun n => ae_of_all _ fun x => pointRisk_nonneg _ x)
      (fun n => hI.mono fun x hx => (hN' n).2 x hx) ?_ ?_ (hGl.comp hsh)
    · rw [integral_zero] at hp
      exact (tendsto_add_atTop_iff_nat N).1 hp
    · filter_upwards [hI, hZ, hd] with x a1 a2 a3
      exact (point_zero hf h hr0 W hg hb hs a1 a2 a3).comp hsh
    · filter_upwards [slope_point hf hp hR hR hSO, hZ] with x a1 a2
      have := (a1.add (lineErr_point (M := M) (H := H) W a2)).add hpw
      rw [add_zero, add_zero] at this
      exact this.comp hsh
  -- the integral over the sample inside
  have hprod : ∀ᶠ n : ℕ in atTop, Integrable (fun p : (Fin n → ℝ) × ℝ => |g n p.1 p.2 - ext f p.2|^2)
      ((sampleLaw f n).prod unitVol) := by
    filter_upwards [eventually_ge_atTop ⌈M^2⌉₊] with n hn2
    have hM2 : M ≤ √n := Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by exact_mod_cast hn2))
    have := sampleLaw_prob hf n
    refine Integrable.of_bound (err_measurable hf (hg n).meas).aestronglyMeasurable (n:ℝ)
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact loss_le hf hb hM hM2 p.1 p.2
  have e (n : ℕ) : (fun X => sqDist (g n X) f) = fun X => ∫ x, |g n X x - ext f x|^2 ∂unitVol := by
    funext X
    simp only [sq_abs]
    exact lossOf_eq f (g n X)
  refine ⟨hg, hprod.mono fun n hn => ?_, hzero.congr' ?_⟩
  · rw [e]; exact hn.integral_prod_left
  · filter_upwards [hprod] with n hn
    have := sampleLaw_prob hf n
    have e1 : ∫ X, sqDist (g n X) f ∂sampleLaw f n =
        ∫ X, ∫ x, |g n X x - ext f x|^2 ∂unitVol ∂sampleLaw f n := by rw [e]
    rw [e1, integral_integral_swap hn, ← cube_sq, ← integral_const_mul]
    rfl

end risk

/-- **One rule from straight lines through averages of the taut string.** -/
theorem lines_rule {r : ℝ} (hr : 0 < r) (W : Window k lam) {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ (g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) (B : ∀ n : ℕ, (Fin n → ℝ) → Bins),
      (∀ n, L2Pilot (g n)) ∧ (∀ n, CountableRule (B n)) ∧
      (∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, TautString.Good X →
        IsLines X (r/√n) (k n) (lam n) (g n X)) ∧
      (∀ n X, PilotNear (g n X) X (B n X) (τ n)) ∧
      ∀ (f : ℝ → ℝ) (Z : Finset ℝ) (H : ℝ), H1Density f → PiecewiseMonotone f →
        PieceSmooth f Z H → (∀ᵐ x ∂unitVol, deriv f x ≠ 0) →
        (∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
          (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) := by
  have key (n : ℕ) : ∃ g : (Fin n → ℝ) → ℝ → ℝ, L2Pilot g ∧ (∀ X x, g X x ∈ Icc 0 √(n:ℝ)) ∧
      (0 < n ∧ 1/(n:ℝ) ≤ 2*(r/√n) → ∀ X, TautString.Good X → IsLines X (r/√n) (k n) (lam n) (g X)) := by
    by_cases h : 0 < n ∧ 1/(n:ℝ) ≤ 2*(r/√n)
    · obtain ⟨g, h1, h2, h3⟩ := exists_lines h.1 h.2 (k n) (lam n)
      exact ⟨g, h1, h2, fun _ => h3⟩
    · exact ⟨fun _ _ => 0, ⟨measurable_const, fun _ => MemLp.zero⟩,
        fun _ _ => ⟨le_rfl, Real.sqrt_nonneg _⟩, fun h' => absurd h' h⟩
  choose g hg hb hs using key
  have hs' : ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, TautString.Good X →
      IsLines X (r/√n) (k n) (lam n) (g n X) := (radius_ok hr).mono fun n hn => hs n hn
  choose B hB hN using fun n => exists_near_rule (hg n) (hτ0 n)
  refine ⟨g, B, hg, hB, hs', hN, fun f Z H hf hp h hd => ?_⟩
  exact pilot_sharp_risk hf (lines_risk hf h hr W hg hb hs' hp hd)
    (fun n => (hτ0 n).le) hτ (fun n => ae_of_all _ (hN n)) fun n =>
    ((hB n).measurable_comp fun b => measurable_histLoss_fixed (h1_contOn hf) b).aestronglyMeasurable

end OracleCount.StringLines
