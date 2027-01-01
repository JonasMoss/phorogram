import Survey.Counts
import Survey.EqualBins
import RegularSecond.Other.Recovery

/-! # A rule that finds the best number of equal bins

Section 6 of oracle/survey.md, after Theorem 6.2. Fit a rough linear spline to the sample, and take the number of bins
whose histogram is closest to it. This is the number that is best for the sample, with probability tending to one.

* `least_spline`: there is one least squares spline.
* `spline_count`: the rule finds the best number. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey
open OracleCount.GeneralPilot (hatSum hatKernel linPilot hatSum_cell hatSum_cont hatSum_inj kerOp kerOp_hatSum
  linPilot_hat hatKernel_symm)
variable {f s t : ℝ → ℝ} {n J : ℕ} {X : Sample n}

/-- s is a continuous linear spline with J equal cells: on each cell [i/J, (i+1)/J] it is a line a + b x. -/
def LinearSpline (J : ℕ) (s : ℝ → ℝ) : Prop :=
  ContinuousOn s (Icc 0 1) ∧ ∀ i < J, ∃ a b : ℝ, ∀ x ∈ Icc ((i:ℝ)/J) (((i:ℝ)+1)/J), s x = a + b * x

/-- s is a linear spline with J cells, and none has a smaller least squares score
∫ s² - 2 (the mean of the s(X_i)), see Counts.lean. -/
def LeastSpline (J : ℕ) (X : Sample n) (s : ℝ → ℝ) : Prop :=
  LinearSpline J s ∧ ∀ t, LinearSpline J t → score X s ≤ score X t

/-- The numbers of bins from which the rule chooses: n^(1/3)/log n ≤ m ≤ n^(1/3) log n. -/
def tried (n : ℕ) : Set ℕ := {m | (n:ℝ)^(1/3:ℝ) / Real.log n ≤ m ∧ (m:ℝ) ≤ (n:ℝ)^(1/3:ℝ) * Real.log n}

/-! ## The least squares spline is that of the library -/

theorem hatSum_linear (hJ : 0 < J) (c : ℕ → ℝ) : LinearSpline J (hatSum J c) := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  refine ⟨(hatSum_cont J c).continuousOn, fun i hi => ⟨c i - (c (i+1) - c i) * i, (c (i+1) - c i) * J, fun x hx => ?_⟩⟩
  rw [hatSum_cell hi c (by have := (div_le_iff₀ hJ').mp hx.1; linarith)
    (by have := (le_div_iff₀ hJ').mp hx.2; linarith)]
  ring

/-- Every x in [0,1] lies in a cell. -/
theorem exists_cell (hJ : 0 < J) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : ∃ i < J, (i:ℝ) ≤ J * x ∧ J * x ≤ (i:ℝ) + 1 := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  rcases hx.2.eq_or_lt with rfl | h
  · refine ⟨J - 1, by omega, ?_, ?_⟩ <;> rw [Nat.cast_sub hJ] <;> push_cast <;> linarith
  · have h0 : 0 ≤ (J:ℝ) * x := mul_nonneg hJ'.le hx.1
    refine ⟨⌊(J:ℝ) * x⌋₊, (Nat.floor_lt h0).mpr (by nlinarith), Nat.floor_le h0, (Nat.lt_floor_add_one _).le⟩

theorem LinearSpline.hats (hJ : 0 < J) (h : LinearSpline J s) :
    ∀ x ∈ Icc (0:ℝ) 1, s x = hatSum J (fun i => s (i/J)) x := by
  intro x hx
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  obtain ⟨i, hi, h1, h2⟩ := exists_cell hJ hx
  obtain ⟨a, b, hab⟩ := h.2 i hi
  have h3 : (i:ℝ)/J ≤ ((i:ℝ)+1)/J := by gcongr; linarith
  rw [hatSum_cell hi _ h1 h2, hab x ⟨(div_le_iff₀ hJ').mpr (by linarith), (le_div_iff₀ hJ').mpr (by linarith)⟩,
    hab _ ⟨le_rfl, h3⟩, show (((i+1:ℕ):ℝ)/J) = ((i:ℝ)+1)/J by push_cast; rfl, hab _ ⟨h3, le_rfl⟩]
  field_simp; ring

theorem score_congr (hX : ∀ i, X i ∈ Icc (0:ℝ) 1) (h : ∀ x ∈ Icc (0:ℝ) 1, s x = t x) :
    score X s = score X t := by
  have h1 : ∫ x in (0:ℝ)..1, s x^2 = ∫ x in (0:ℝ)..1, t x^2 := intervalIntegral.integral_congr fun x hx => by
    rw [uIcc_of_le zero_le_one] at hx
    simp only [h x hx]
  rw [score, score, h1, Finset.sum_congr rfl fun i _ => h _ (hX i)]

/-- The normal equations. -/
theorem normal_equations (hJ : 0 < J) (X : Sample n) (c : ℕ → ℝ) :
    ∫ x in (0:ℝ)..1, linPilot (hatKernel J) X x * hatSum J c x = (∑ i, hatSum J c (X i)) / n := by
  have h1 (x : ℝ) : linPilot (hatKernel J) X x * hatSum J c x =
      (∑ i, hatKernel J (X i) x * hatSum J c x) / n := by
    simp only [linPilot, hatKernel_symm J x]
    rw [div_mul_eq_mul_div, Finset.sum_mul]
  have hc (i : Fin n) : Continuous fun x => hatKernel J (X i) x * hatSum J c x :=
    ((OracleCount.GeneralPilot.hatKernel_cont J).comp (by fun_prop : Continuous fun x : ℝ => (X i, x))).mul
      (hatSum_cont J c)
  simp_rw [h1]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum fun i _ => (hc i).intervalIntegrable _ _]
  congr 1
  exact Finset.sum_congr rfl fun i _ => kerOp_hatSum hJ c (X i)

/-- The score is the squared distance to the spline of the library, up to a constant. -/
theorem score_hats (hJ : 0 < J) (X : Sample n) (c : ℕ → ℝ) : score X (hatSum J c) =
    (∫ x in (0:ℝ)..1, (hatSum J c x - linPilot (hatKernel J) X x)^2) -
      ∫ x in (0:ℝ)..1, linPilot (hatKernel J) X x^2 := by
  obtain ⟨d, hd⟩ := linPilot_hat J X
  have h := normal_equations hJ X c
  rw [hd] at h ⊢
  have h1 := hatSum_cont J c
  have h2 := hatSum_cont J d
  have e : ∀ x, (hatSum J c x - hatSum J d x)^2 =
      hatSum J c x^2 - 2 * (hatSum J d x * hatSum J c x) + hatSum J d x^2 := fun x => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul, h, score]
  ring

/-- **There is one least squares spline** on [0,1], for every sample in [0,1]. -/
theorem least_spline (hJ : 0 < J) (hX : ∀ i, X i ∈ Icc (0:ℝ) 1) :
    LeastSpline J X (linPilot (hatKernel J) X) ∧
      ∀ s, LeastSpline J X s → ∀ x ∈ Icc (0:ℝ) 1, s x = linPilot (hatKernel J) X x := by
  obtain ⟨d, hd⟩ := linPilot_hat J X
  have h0 : LinearSpline J (linPilot (hatKernel J) X) := hd ▸ hatSum_linear hJ d
  have h1 := score_hats hJ X d
  rw [← hd] at h1
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, intervalIntegral.integral_zero,
    zero_sub] at h1
  refine ⟨⟨h0, fun t ht => ?_⟩, fun s hs x hx => ?_⟩
  · rw [score_congr hX (ht.hats hJ), score_hats hJ, h1]
    have := intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun x (_ : x ∈ Icc (0:ℝ) 1) =>
      sq_nonneg (hatSum J (fun i => t (i/J)) x - linPilot (hatKernel J) X x)
    linarith
  · have h2 := hs.2 _ h0
    rw [score_congr hX (hs.1.hats hJ), score_hats hJ, h1] at h2
    have h3 : ∫ x in (0:ℝ)..1, hatSum J (fun i => s (i/J) - d i) x^2 = 0 := by
      refine le_antisymm ?_ (intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _)
      have e : ∀ x, hatSum J (fun i => s (i/J) - d i) x =
          hatSum J (fun i => s (i/J)) x - linPilot (hatKernel J) X x := fun x => by
        rw [hd]; simp only [hatSum, sub_mul, Finset.sum_sub_distrib]
      simp_rw [e]
      linarith
    rw [hs.1.hats hJ x hx, hd]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := hatSum_inj hJ h3 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    beta_reduce
    rw [show s (i/J) = d i by linarith]

/-! ## The theorem -/

/-- **The spline rule finds the best number of bins.** Let f be a density as in Theorem 6.2, and c > 0. Let s be the
least squares linear spline with ⌈c n^(1/4)⌉ cells. There is p > 0 such that for all large n, except with probability at
most n^(-p), there is a number m with two properties. Of all histograms with a number of equal bins in `tried n`, the one
with m bins is strictly closest to s. And its loss is strictly smaller than that of every other number of equal bins. -/
theorem spline_count (hf : Density f) (hu : NotUniform f) (hs : SlopeModulus f) {c : ℝ} (hc : 0 < c) :
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ n : ℕ in atTop, samples f n {X | ¬ ∀ s, LeastSpline ⌈c * (n:ℝ)^(1/4:ℝ)⌉₊ X s →
      ∃ m ∈ tried n, 0 < m ∧
        (∀ k ∈ tried n, k ≠ m → loss s (hist X (equalBins m)) < loss s (hist X (equalBins k))) ∧
        ∀ k, 0 < k → k ≠ m → squareLoss f n m X < squareLoss f n k X} ≤ ENNReal.ofReal ((n:ℝ)^(-p)) := by
  obtain ⟨p, hp, h⟩ := OracleCount.RegularSecond.exact_choice_unit_rate (cut_density hf hu hs) hc
  refine ⟨p, hp, ?_⟩
  filter_upwards [h, eventually_ge_atTop 2] with n h hn
  rw [samples_cut]
  refine le_trans (measure_mono_ae ?_) h
  have ha := off_ae hf hu n
  rw [samples_cut] at ha
  filter_upwards [ha] with X hX h1 h2
  refine h1 fun s hs => ?_
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hJ : 0 < ⌈c * (n:ℝ)^(1/4:ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hS := (least_spline hJ fun i => Ioo_subset_Icc_self (hX i).1).2 s hs
  have e (m : ℕ) (hm : 0 < m) : loss s (hist X (equalBins m)) =
      OracleCount.RegularSecond.splineCrit ⌈c * (n:ℝ)^(1/4:ℝ)⌉₊ m X := by
    rw [loss, OracleCount.RegularSecond.splineCrit, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae ((inner_ae m).mono fun x hx => ?_)
    dsimp only
    rw [hist_at hm hX hx, hS x (Ioo_subset_Icc_self hx.1)]; rfl
  obtain ⟨m, hm, h0, h3, h4⟩ := h2
  refine ⟨m, hm, h0, fun k hk hne => ?_, fun k hk hne => ?_⟩
  · have hk0 : 0 < k := by
      have h5 : 0 < (n:ℝ)^(1/3:ℝ) / Real.log n := div_pos (by positivity) (Real.log_pos hn')
      exact_mod_cast h5.trans_le hk.1
    rw [e m h0, e k hk0]; exact h3 k hk hne
  · rw [square_eq h0 hX, square_eq hk hX]; exact h4 k hk hne

end Survey
