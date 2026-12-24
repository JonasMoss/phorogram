module

public import LineSlope.MedianScale

/-! # One rule with a bandwidth and a scale from the sample

`any_rule`: divide the sample by its median distance, rounded to a power of 2, choose a bandwidth from
the result in any measurable way, between lo n and hi n, take the slope of the normal kernel
estimate, and minimize the criterion with the bound of the bins from the data. This attains the
constant of the oracle for every density in H¹(ℝ). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.LineSlope
open GeneralPilot SharpRisk LineRisk FrequencyRule
variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {a b q τ : ℝ}

/-! ### Size of the histogram -/

theorem sq_bound {g : ℝ → ℝ} {M : ℝ} (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ M) (hi : Integrable g)
    (ht : ∫ x, g x = 1) : ∫ x, g x ^ 2 ≤ M := by
  calc ∫ x, g x ^ 2 ≤ ∫ x, M * g x := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (hi.const_mul M)
          (ae_of_all _ fun x => ?_)
        dsimp only
        rw [pow_two]; exact mul_le_mul_of_nonneg_right (h1 x) (h0 x)
    _ = M := by rw [integral_const_mul, ht, mul_one]

theorem gaussEst_sq (hn : 0 < n) (hb : 0 < b) (X : Fin n → ℝ) :
    ∫ x, gaussEst b X x ^ 2 ≤ 1 / b := by
  have h := (gaussEst_lineH1 hn hb X).density
  refine sq_bound h.nonneg (fun x => ?_) h.integrable h.total
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [gaussEst, div_le_iff₀ hn']
  calc _ ≤ ∑ _k : Fin n, 1 / b := Finset.sum_le_sum fun k _ => (gaussKernel_le hb.le _).trans (by
        have h2 : 1 ≤ √(2 * Real.pi) := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
        exact one_div_le_one_div_of_le hb (le_mul_of_one_le_right hb.le h2))
    _ = _ := by simp [mul_comm]

theorem cell_sq (hn : 0 < n) (hq : 0 < q) (X : Fin n → ℝ) :
    ∫ x, histogram X (cellBins q X) x ^ 2 ≤ 1 / q := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h0 (x t : ℝ) : 0 ≤ cellKernel q x t := by unfold cellKernel; split <;> positivity
  have h1 (x t : ℝ) : cellKernel q x t ≤ 1 / q := by
    unfold cellKernel; split
    · exact le_rfl
    · positivity
  have hm (t : ℝ) : Measurable fun x => cellKernel q x t :=
    (cellKernel_meas q).comp (measurable_id.prodMk measurable_const)
  have hi (t : ℝ) : Integrable fun x => cellKernel q x t := by
    refine ⟨(hm t).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun x => h0 x t)).mpr ?_⟩
    rw [cellKernel_col hq t]; exact ENNReal.one_lt_top
  have ht (t : ℝ) : ∫ x, cellKernel q x t = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => h0 x t) (hm t).aestronglyMeasurable,
      cellKernel_col hq t, ENNReal.toReal_one]
  have e : histogram X (cellBins q X) = fun x => (∑ i, cellKernel q x (X i)) / n :=
    funext fun x => cell_histogram hq X x
  rw [e]
  refine sq_bound (fun x => div_nonneg (Finset.sum_nonneg fun i _ => h0 _ _) hn'.le) (fun x => ?_)
    ((integrable_finsetSum _ fun i _ => hi _).div_const _) ?_
  · rw [div_le_iff₀ hn']
    exact (Finset.sum_le_sum fun i _ => h1 x (X i)).trans_eq (by simp [mul_comm])
  · rw [integral_div, integral_finsetSum _ fun i _ => hi _]
    simp [ht, hn'.ne']

/-- A histogram of the rule with a kernel slope is not large. -/
theorem rule_sq (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 0 < b) (hτ : τ ≤ 1)
    (hB : LineSlopeRat X (lineWidth a X (gaussSlope b X)) (gaussSlope b X) τ B) :
    ∫ x, histogram X B x ^ 2 ≤ 6 / b + 8 * n + 2 := by
  have hT := cbrt_ge_one hn
  have hg := gaussEst_lineH1 hn hb X
  have hd : deriv (gaussEst b X) = gaussSlope b X := funext fun x => (gaussEst_deriv b X x).deriv
  obtain ⟨q0, q1, -⟩ := gridWidth_spec hn
  have hw : (gridWidth n : ℝ) ≤ lineWidth a X (gaussSlope b X) := by
    refine q1.trans ?_
    rw [lineWidth]
    exact le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ (by norm_num)))
  set C := cellBins (gridWidth n : ℝ) X
  have hC : LineShort X (lineWidth a X (gaussSlope b X)) C := cellBins_short q0 hw X
  have h1 := hB.2 C hC (cellBins_rat _ X)
  have k1 := lineLoss_slope hg hB.1.1
  have k2 := lineLoss_slope hg hC.1
  rw [hd] at k1 k2
  have k3 : lineLoss (gaussEst b X) X B ≤ lineLoss (gaussEst b X) X C + 1 := by linarith
  have split {u v : ℝ → ℝ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
      ∫ x, (u x - v x) ^ 2 ≤ 2 * (∫ x, u x ^ 2) + 2 * ∫ x, v x ^ 2 := by
    have i1 : Integrable fun x => 2 * u x ^ 2 := hu.integrable_sq.const_mul 2
    have i2 : Integrable fun x => 2 * v x ^ 2 := hv.integrable_sq.const_mul 2
    have i3 : Integrable fun x => (u x - v x) ^ 2 := (hu.sub hv).integrable_sq
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
    refine integral_mono i3 (i1.add i2) fun x => ?_
    dsimp only
    nlinarith [sq_nonneg (u x + v x)]
  have mB := histogram_mem X B
  have mC := histogram_mem X C
  have mg := (slopePair hg).usq
  have s1 := split (mB.sub mg) mg.neg
  have s2 := split mC mg
  simp only [Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add, sub_add_cancel, neg_sq] at s1
  have g1 := gaussEst_sq hn hb X
  have g2 := cell_sq hn q0 X
  have g3 : 1 / (gridWidth n : ℝ) ≤ 2 * n := by
    have h2 : cbrt n ≤ n := by
      have := cbrt_cube n
      nlinarith [mul_nonneg (sub_nonneg.mpr hT) (by positivity : 0 ≤ cbrt n * (cbrt n + 1))]
    have h3 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h4 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ cbrt n)).le
    rw [gridWidth]; push_cast
    rw [one_div_one_div]; linarith
  have e6 : 6 / b = 6 * (1 / b) := by ring
  unfold lineLoss at k3
  rw [e6]
  linarith

/-! ### The rule -/

/-- The bandwidth β moved into [l,h]. -/
def clip (l h β : ℝ) : ℝ := max l (min β h)

theorem clip_mem {l h : ℝ} (hlh : l ≤ h) (β : ℝ) : clip l h β ∈ Icc l h :=
  ⟨le_max_left _ _, max_le hlh (min_le_right _ _)⟩

theorem slope_measurable {β : (Fin n → ℝ) → ℝ} (hβ : Measurable β) :
    Measurable fun p : (Fin n → ℝ) × ℝ => gaussSlope (β p.1) p.1 p.2 := by
  have h1 : Measurable fun q : ℝ × ℝ => slopeKernel q.1 q.2 := by
    unfold slopeKernel gaussKernel
    fun_prop
  unfold gaussSlope
  refine (Finset.measurable_fun_sum _ fun i _ => ?_).div_const _
  have h2 : Measurable fun p : (Fin n → ℝ) × ℝ => (β p.1, p.2 - p.1 i) :=
    (hβ.comp measurable_fst).prodMk
      (measurable_snd.sub ((measurable_pi_apply i).comp measurable_fst))
  exact h1.comp h2

/-- **One rule with a bandwidth from the sample.** Y is the sample X divided by 2^k, the median
distance between two observations rounded up to a power of 2. The bandwidth for Y is β n Y, moved
into [lo n, hi n], where β is any measurable function, for example a plug-in rule or
cross-validation. C minimizes the criterion for Y with the bound `lineWidth`, and the result is C
times 2^k. The rule B does not depend on f and has the constant of the oracle for every density in
H¹(ℝ). -/
theorem any_rule (ha : 1 ≤ a) {lo hi : ℕ → ℝ} (h0 : ∀ n, 0 < lo n) (hlh : ∀ n, lo n ≤ hi n)
    (h1 : Tendsto hi atTop (𝓝 0)) (h3 : Tendsto (fun n : ℕ => n * lo n ^ 3) atTop atTop)
    {β : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hβ : ∀ n, Measurable (β n)) {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
      (∀ n ≥ 1, ∀ X, let Y := scaleSample (2 ^ (-medianLevel X)) X
        ∃ C, B n X = scaleBins (2 ^ medianLevel X) C ∧
        LineSlopeRat Y (lineWidth a Y (gaussSlope (clip (lo n) (hi n) (β n Y)) Y))
          (gaussSlope (clip (lo n) (hi n) (β n Y)) Y) (τ n) C) ∧
      ∀ f : ℝ → ℝ, LineH1 f →
        (∀ᶠ n : ℕ in atTop, Integrable (fun X => lineLoss f X (B n X))
          (sampleLaw n (tailLaw f))) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
          ∫ X, lineLoss f X (B n X) ∂sampleLaw n (tailLaw f)) atTop (𝓝 (lineLimit f)) := by
  let c (n : ℕ) (X : Fin n → ℝ) : ℝ := clip (lo n) (hi n) (β n X)
  have hc (n : ℕ) (X : Fin n → ℝ) : c n X ∈ Icc (lo n) (hi n) := clip_mem (hlh n) _
  have hcm (n : ℕ) : Measurable (c n) := measurable_const.max ((hβ n).min measurable_const)
  have hex (n : ℕ) : ∃ B : (Fin n → ℝ) → Bins, (n ≥ 1 → ∀ X, LineSlopeRat X
      (lineWidth a X (gaussSlope (c n X) X)) (gaussSlope (c n X) X) (τ n) (B X)) ∧
      ∀ f : ℝ → ℝ, Integrable f → (Integrable fun x => f x ^ 2) →
        Measurable fun X => lineLoss f X (B X) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun _ => ∅, fun h => absurd h (by norm_num), fun _ _ _ => measurable_of_finite _⟩
    · obtain ⟨B, h1, h2⟩ := exists_line_rule ha hn (slope_measurable (hcm n))
        (fun X => gaussSlope_memLp ((h0 n).trans_le (hc n X).1) X) (hτ0 n)
      exact ⟨B, fun _ => h1, h2⟩
  choose B b1 b2 using hex
  refine ⟨fun n X => levelRule (B n) (medianLevel X) X, fun n hn X =>
    ⟨B n (scaleSample (2 ^ (-medianLevel X)) X), rfl, b1 n hn _⟩, fun f hf => ?_⟩
  have hsharp (g : ℝ → ℝ) (hg : LineH1 g) := any_band_sharp ha hg h0 h1 h3 hc hτ
    (fun n => b2 n g hg.density.integrable hg.density.sq)
    ((eventually_ge_atTop 1).mono fun n hn => ae_of_all _ (b1 n hn))
  have hsz : ∀ᶠ n : ℕ in atTop, ∀ X, ∫ x, histogram X (B n X) x ^ 2 ≤ 16 * (n:ℝ) ^ 1 := by
    have hτ1 : ∀ᶠ n : ℕ in atTop, τ n ≤ 1 := by
      filter_upwards [hτ.eventually_lt_const one_pos, eventually_ge_atTop 1] with n hn hn1
      have h2 : 1 ≤ (n:ℝ)^(2/3:ℝ) := Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
      nlinarith [hτ0 n]
    filter_upwards [hτ1, eventually_ge_atTop 1, h3.eventually_ge_atTop 1,
      h1.eventually_lt_const one_pos] with n t1 hn hl hh X
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hcp : 0 < c n X := (h0 n).trans_le (hc n X).1
    have h4 := rule_sq hn ha hcp t1 (b1 n hn X)
    have h5 : 1 / c n X ≤ n := by
      refine (one_div_le_one_div_of_le (h0 n) (hc n X).1).trans ?_
      rw [div_le_iff₀ (h0 n)]
      have h6 : lo n ^ 3 ≤ lo n := by
        have : lo n ≤ 1 := (hlh n).trans hh.le
        calc lo n ^ 3 ≤ lo n ^ 1 := pow_le_pow_of_le_one (h0 n).le this (by norm_num)
          _ = lo n := pow_one _
      exact hl.trans (by gcongr)
    have e6 : 6 / c n X = 6 * (1 / c n X) := by ring
    rw [e6] at h4
    rw [pow_one]; linarith
  exact (scale_transfer hf b2 hsharp (fun n hn X => (b1 n hn X).1.1) (by norm_num) hsz
    (fun n => measurable_medianLevel) (median_tight hf)).2

/-- The window from (n+1)^{-3/10}/10 to (n+1)^{-1/10} is allowed. -/
theorem wide_window : (∀ n : ℕ, 0 < ((n:ℝ) + 1) ^ (-(3/10):ℝ) / 10) ∧
    (∀ n : ℕ, ((n:ℝ) + 1) ^ (-(3/10):ℝ) / 10 ≤ ((n:ℝ) + 1) ^ (-(1/10):ℝ)) ∧
    Tendsto (fun n : ℕ => ((n:ℝ) + 1) ^ (-(1/10):ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n:ℝ) * (((n:ℝ) + 1) ^ (-(3/10):ℝ) / 10) ^ 3) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨fun n => by positivity, fun n => ?_, (tendsto_rpow_neg_atTop (by norm_num)).comp h1, ?_⟩
  · have h2 : ((n:ℝ) + 1) ^ (-(3/10):ℝ) ≤ ((n:ℝ) + 1) ^ (-(1/10):ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
    have h3 : 0 < ((n:ℝ) + 1) ^ (-(3/10):ℝ) := by positivity
    linarith
  · have h2 : Tendsto (fun n : ℕ => ((n:ℝ) + 1) ^ (1/10:ℝ) / 2000) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num)).comp h1).atTop_div_const (by norm_num)
    refine tendsto_atTop_mono' _ ?_ h2
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h3 : (0:ℝ) < (n:ℝ) + 1 := by positivity
    have e1 : (((n:ℝ) + 1) ^ (-(3/10):ℝ)) ^ 3 = ((n:ℝ) + 1) ^ (-(9/10):ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h3.le]; norm_num
    have e2 : ((n:ℝ) + 1) ^ (1/10:ℝ) = ((n:ℝ) + 1) * ((n:ℝ) + 1) ^ (-(9/10):ℝ) := by
      nth_rw 2 [← Real.rpow_one ((n:ℝ) + 1)]
      rw [← Real.rpow_add h3]; norm_num
    rw [div_pow, e1, e2]
    have h4 : 0 < ((n:ℝ) + 1) ^ (-(9/10):ℝ) := by positivity
    have h5 : ((n:ℝ) + 1) * ((n:ℝ) + 1) ^ (-(9/10):ℝ) ≤ 2 * n * ((n:ℝ) + 1) ^ (-(9/10):ℝ) := by
      gcongr; linarith
    linarith

end OracleCount.LineSlope
