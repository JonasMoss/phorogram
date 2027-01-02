import Survey.Counts

/-! # Choosing the number of fitted bins

The main statements of oracle/entries/bin-number.md. For every k let the sample place the cuts of the best
histogram with k bins, among all with bins of width at least w. Then choose k. `Survey/Counts.lean` has the
definitions.

* `gap_four`, `gap_two`: a fit flatters itself by four times its extra loss, and by two times if the cuts are
  fixed.
* `perfect_matches`, `held_out_matches`: two rules that are as good as hindsight over k, in one range of widths.
* `spline_matches`: closest to a spline is as good as hindsight in every list.
* `charged_matches`, `perfect_fails`: very short bins.
* `hindsight_beaten`: hindsight over k loses to equal bins if w is much smaller than n^(-1/3).

Not here: the rule with two halves of the sample, and the results on likelihood. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey
open OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk
variable {n k : ℕ} {f : ℝ → ℝ}

/-! ## How much a fit flatters itself -/

/-- The averages of f over the bins between the cuts c. This is the histogram for infinitely many
observations. -/
def averages (f : ℝ → ℝ) (c : Fin (k+1) → ℝ) (x : ℝ) : ℝ :=
  ∑ e ∈ between c, (Ico e.1 e.2).indicator (fun _ => (∫ t in e.1..e.2, f t) / (e.2 - e.1)) x

/-- The loss of the averages has a unique minimum s over the cuts with bins of width at least w. All bins
of s are wider than w, and the second derivative at s is positive in every direction that moves the inner
cuts. -/
structure BestCuts (f : ℝ → ℝ) (w : ℝ) (s : Fin (k+1) → ℝ) : Prop where
  first : s 0 = 0
  last : s (Fin.last k) = 1
  wide : ∀ j : Fin k, w < s j.succ - s j.castSucc
  unique : ∀ t, Wide w t → t ≠ s → loss f (averages f s) < loss f (averages f t)
  curved : ∀ v : Fin (k+1) → ℝ, v 0 = 0 → v (Fin.last k) = 0 → v ≠ 0 →
    0 < iteratedDeriv 2 (fun r : ℝ => loss f (averages f (s + r • v))) 0

theorem averages_eq {c : Fin (k+1) → ℝ} (h : StrictMono c) : averages f c = FactorFour.average f c := by
  funext x
  rw [averages, sum_between h
    (fun e => (Ico e.1 e.2).indicator (fun _ => (∫ t in e.1..e.2, f t) / (e.2 - e.1)) x)]
  rfl

theorem bestCuts_iff {w : ℝ} (hw : 0 < w) {s : Fin (k+1) → ℝ} :
    BestCuts f w s ↔ FactorFour.BestCuts f k w s := by
  have curve (h0 : StrictMono s) (v : Fin (k+1) → ℝ) :
      iteratedDeriv 2 (fun r : ℝ => loss f (averages f (s + r • v))) 0 =
        iteratedDeriv 2 (fun r : ℝ => FactorFour.loss f (FactorFour.average f (s + r • v))) 0 := by
    have h1 : ∀ᶠ r : ℝ in 𝓝 0, StrictMono (s + r • v) := by
      have h2 (j : Fin k) : ∀ᶠ r : ℝ in 𝓝 0, (s + r • v) j.castSucc < (s + r • v) j.succ := by
        refine ContinuousAt.eventually_lt (by simp; fun_prop) (by simp; fun_prop) ?_
        simpa using h0 Fin.castSucc_lt_succ
      filter_upwards [eventually_all.mpr h2] with r hr using Fin.strictMono_iff_lt_succ.mpr hr
    have h3 : (fun r : ℝ => loss f (averages f (s + r • v))) =ᶠ[𝓝 0]
        fun r : ℝ => FactorFour.loss f (FactorFour.average f (s + r • v)) :=
      h1.mono fun r hr => by beta_reduce; rw [averages_eq hr]; rfl
    exact h3.iteratedDeriv_eq 2
  constructor
  · intro h
    have h0 : StrictMono s := Wide.mono hw ⟨h.first, h.last, fun j => (h.wide j).le⟩
    refine ⟨h.first, h.last, h.wide, fun t ht hne => ?_, fun v v0 v1 hv => ?_⟩
    · have ht := wide_iff'.mpr ht
      have := h.unique t ht hne
      rwa [averages_eq h0, averages_eq (ht.mono hw)] at this
    · rw [← curve h0]; exact h.curved v v0 v1 hv
  · intro h
    have h0 : StrictMono s := Wide.mono hw ⟨h.left, h.right, fun j => (h.wide j).le⟩
    refine ⟨h.left, h.right, h.wide, fun t ht hne => ?_, fun v v0 v1 hv => ?_⟩
    · rw [averages_eq h0, averages_eq (ht.mono hw)]
      exact h.unique t (wide_iff'.mp ht) hne
    · rw [curve h0]; exact h.curved v v0 v1 hv

/-- **The gap is four times the extra loss** (Theorem 1). Let f be a positive density with a continuous
derivative, and let its best cuts s with k ≥ 2 bins be unique and well determined. Then the fits with k bins
have a mean loss above that of the averages by m n^(-2/3), and the mean gap between test and training score
is 4 m n^(-2/3). The number m > 0 does not depend on the fits. -/
theorem gap_four (hf : Density f) (hc : ContDiffOn ℝ 1 f (Icc 0 1)) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    {w : ℝ} (hw : 0 < w) (hk : 2 ≤ k) {s : Fin (k+1) → ℝ}
    (hs : BestCuts f w s) :
    ∃ m > 0, ∀ (τ : ℕ → ℝ) (T : ∀ n, Sample n → Fin (k+1) → ℝ),
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0) → (∀ n, Fit w (τ n) (T n)) →
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ((∫ X, loss f (fitted (T n) X) ∂samples f n) - loss f (averages f s))) atTop (𝓝 m) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * gap f (T n)) atTop (𝓝 (4 * m)) := by
  have h0 : Wide w s := ⟨hs.first, hs.last, fun j => (hs.wide j).le⟩
  obtain ⟨m, hm, h⟩ := FactorFour.factor_four ⟨hc, hpos, hf.mass⟩ hw hk ((bestCuts_iff hw).mp hs)
  refine ⟨m, hm, fun τ T hτ hT => ?_⟩
  obtain ⟨h1, h2⟩ := h τ T hτ fun n => (fit_iff' hw).mp (hT n)
  have e (n : ℕ) : gap f (T n) = FactorFour.meanGap f (T n) := gap_eq hw (hT n).wide
  have e' (n : ℕ) : ∫ X, loss f (fitted (T n) X) ∂samples f n = FactorFour.meanLoss f (T n) := by
    simp only [fitted, samples_eq, hist_fitted hw ((hT n).wide _)]; rfl
  simp only [e, e', averages_eq (h0.mono hw)]
  exact ⟨h1, h2⟩

/-- **With fixed cuts the gap is two times the extra loss**, for every n. And the correction of AIC, computed
from the sample, has the mean 1 - 1/n times the gap. -/
theorem gap_two (hf : Density f) (hc : ContDiffOn ℝ 1 f (Icc 0 1)) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    {w : ℝ} (hw : 0 < w) {s : Fin (k+1) → ℝ} (hs : Wide w s) (hn : 0 < n) :
    gap (n := n) f (fun _ => s) =
      2 * ((∫ X : Sample n, loss f (fitted (fun _ => s) X) ∂samples f n) - loss f (averages f s)) ∧
    ∫ X : Sample n, 2 / n * ∑ e ∈ between s, (count X e / n : ℝ) * (1 - count X e / n) / (e.2 - e.1)
      ∂samples f n = (1 - 1/n) * gap (n := n) f (fun _ => s) := by
  have hf' : FactorFour.Density f := ⟨hc, hpos, hf.mass⟩
  have h1 := FactorFour.FixedCuts.gap_fixed hf' hw (wide_iff'.mp hs) hn
  have h2 := FactorFour.FixedCuts.aic_mean hf' hw (wide_iff'.mp hs) hn
  have e' : ∫ X : Sample n, loss f (fitted (fun _ => s) X) ∂samples f n =
      FactorFour.meanLoss (n := n) f (fun _ => s) := by
    simp only [fitted, samples_eq, hist_fitted hw hs]; rfl
  rw [gap_eq hw fun _ => hs, e', averages_eq (hs.mono hw)]
  refine ⟨h1, ?_⟩
  rw [← h2, samples_eq]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  beta_reduce
  rw [sum_between (hs.mono hw) (fun e => (count X e / n : ℝ) * (1 - count X e / n) / (e.2 - e.1))]
  simp only [count_eq]; rfl

/-! ## Rules that are as good as hindsight -/

/-- **The perfect correction is as good as hindsight** (Theorem 2). Let f be a positive density that is not
uniform, and let w be in one of the two ranges. For every k take a fit with a training score within τ of the
best. Let K minimize the training score plus its exact mean gap. Then the mean loss at K, divided by the
mean of the least loss over k, tends to one. -/
theorem perfect_matches (hf : Density f) (hu : NotUniform f) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    {w τ : ℕ → ℝ} (hw : ∀ n, 0 < w n) (hτ : ∀ n, 0 ≤ τ n) (hr : Range f w τ)
    {c : ∀ n, Fits (w n) n} (hc : ∀ n k, Fit (w n) (τ n) (c n k))
    {K : ∀ n, Sample n → Numbers (w n)} (hK : ∀ n, Minimizes (perfect f (c n)) (K n)) :
    Matches f (fun n X => loss f (fitted (c n (K n X)) X)) (fun n => hindsight f (c n)) := by
  rw [matches_iff]
  simp only [loss_fitted, hindsight_eq]
  have hc := fun n => fits_iff.mp (hc n)
  have hK := fun n => (perfect_iff hf).mp (hK n)
  cases hr with
  | middle h1 h2 h3 h4 h5 =>
    exact ScanCount.perfect_dense ⟨h1, hpos, hf.mass⟩ hu hw h2 h3 hτ h4 h5 hc hK
  | short κ h1 h2 h3 => exact (ShortBins.perfect_short hf.h1 hpos hu h1 h2 h3 hc hK).1

/-- **Hold-out is as good as hindsight** (Theorem 5), in the same two ranges. Fit to the first b observations,
and let K minimize the score on the next v observations. Let b/n → 1, and let v be at least a fixed multiple
of n/log n. The rule returns the fit to the b observations. Its mean loss, divided by the mean of the least
loss over k of the fits to all n observations, tends to one. (The libraries allow a smaller v.) -/
theorem held_out_matches (hf : Density f) (hu : NotUniform f) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    {w τ : ℕ → ℝ} (hw : ∀ n, 0 < w n) (hτ : ∀ n, 0 ≤ τ n) (hr : Range f w τ)
    {b v : ℕ → ℕ} (hbv : ∀ n, b n + v n ≤ n) (hb : Tendsto (fun n : ℕ => (b n:ℝ)/n) atTop (𝓝 1))
    {l : ℝ} (hl : 0 < l) (hv : ∀ᶠ n : ℕ in atTop, l * (n / Real.log n) ≤ v n)
    {c : ∀ n, Fits (w n) n} (hc : ∀ n k, Fit (w n) (τ n) (c n k))
    {a : ∀ n, Fits (w n) (b n)} (ha : ∀ n k, Fit (w n) (τ n) (a n k))
    {K : ∀ n, Sample n → Numbers (w n)} (hK : ∀ n, Minimizes (heldOut (hbv n) (a n)) (K n)) :
    Matches f (fun n X => loss f (fitted (a n (K n X)) (train (hbv n) X))) (fun n => hindsight f (c n)) := by
  have grow (p : ℝ) (hp : 0 < p) (j : ℕ) :
      Tendsto (fun n : ℕ => (n:ℝ)^p / Real.log n^j) atTop atTop := by
    have h := (isLittleO_log_rpow_rpow_atTop (j:ℝ) hp).tendsto_div_nhds_zero
    have h1 : Tendsto (fun x : ℝ => x^p / Real.log x^j) atTop atTop := by
      have h2 : ∀ᶠ x : ℝ in atTop, 0 < Real.log x^(j:ℝ) / x^p := by
        filter_upwards [eventually_gt_atTop 1] with x hx
        have := Real.log_pos hx
        positivity
      refine (tendsto_nhdsWithin_iff.mpr ⟨h, h2⟩).inv_tendsto_nhdsGT_zero.congr fun x => ?_
      simp only [Pi.inv_apply, inv_div, Real.rpow_natCast]
    exact h1.comp tendsto_natCast_atTop_atTop
  rw [matches_iff]
  simp only [hindsight_eq]
  have hc := fun n => fits_iff.mp (hc n)
  have ha := fun n => fits_iff.mp (ha n)
  have hK := fun n => heldOut_iff.mp (hK n)
  have e (n : ℕ) (X : Sample n) : loss f (fitted (a n (K n X)) (train (hbv n) X)) =
      BinNumber.listLoss f (a n) (K n X) (HoldOut.train (places (hbv n)) X) := loss_fitted (a n) _ _
  simp only [e]
  cases hr with
  | middle h1 h2 h3 h4 h5 =>
    refine HoldOut.hold_out ⟨h1, hpos, hf.mass⟩ hu hw h2 h3 hτ h4 h5
      (fun n => places_injective (hbv n)) hb ?_ hc ha hK
    refine tendsto_atTop_mono' atTop ?_ ((grow (1/3) (by norm_num) 2).const_mul_atTop hl)
    filter_upwards [hv, eventually_gt_atTop 1] with n h6 hn
    have hn' : (0:ℝ) < n := by exact_mod_cast (zero_lt_one.trans hn)
    have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h6
    have h7 : (n:ℝ)^(1/3:ℝ) * (n:ℝ)^(2/3:ℝ) = n := by rw [← Real.rpow_add hn']; norm_num
    calc _ = l * ((n:ℝ)^(1/3:ℝ) * (n:ℝ)^(2/3:ℝ)) / Real.log n := by field_simp
      _ = _ := by rw [h7, mul_div_assoc]
  | short κ h1 h2 h3 =>
    refine HoldOut.hold_out_short hf.h1 hpos hu h1 hw h2 hτ h3
      (fun n => places_injective (hbv n)) hb ?_ hc ha hK
    refine tendsto_atTop_mono' atTop ?_ ((grow (κ/3) (by positivity) 3).const_mul_atTop hl)
    filter_upwards [hv, h2, eventually_gt_atTop 1] with n h6 h7 hn
    have hn' : (0:ℝ) < n := by exact_mod_cast (zero_lt_one.trans hn)
    have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have h8 : (n:ℝ)^(κ/3) ≤ ((n:ℝ)^2*w n)^(1/3:ℝ) := by
      rw [show κ/3 = κ*(1/3) by ring, Real.rpow_mul hn'.le]
      exact Real.rpow_le_rpow (by positivity) h7.1 (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    calc _ = l * (n / Real.log n) * (n:ℝ)^(κ/3) := by field_simp
      _ ≤ _ := mul_le_mul h6 h8 (by positivity) (Nat.cast_nonneg _)

/-- **Closest to a spline is as good as hindsight in every list** (Corollary 3). The list may change with n, may
be infinite but countable, and its cuts may depend on the sample in any measurable way. The least loss in the list
must have a finite mean. So it has for the fits with every possible number of bins, at every least width
0 < w ≤ 1. -/
theorem spline_matches (hf : Density f) (hu : NotUniform f) {ι : ℕ → Type} [∀ n, Countable (ι n)]
    [∀ n, Nonempty (ι n)] {m : ∀ n, ι n → ℕ} {c : ∀ n, ∀ k, Sample n → Fin (m n k + 1) → ℝ}
    (hc : ∀ n k, Measurable (c n k)) (h0 : ∀ n k X, c n k X 0 = 0) (h1 : ∀ n k X, c n k X (Fin.last _) = 1)
    (hm : ∀ n k X, StrictMono (c n k X)) (hi : ∀ᶠ n in atTop, Integrable (hindsight f (c n)) (samples f n))
    {K : ∀ n, Sample n → ι n}
    (hK : ∀ n, Minimizes (fun k X => loss (spline n X) (fitted (c n k) X)) (K n)) :
    Matches f (fun n X => loss f (fitted (c n (K n X)) X)) (fun n => hindsight f (c n)) := by
  rw [matches_iff]
  have e (n : ℕ) : hindsight f (c n) = BinNumber.hindsight f (c n) := funext (hindsight_eq (c n))
  simp only [e, samples_eq] at hi
  simp only [loss_fitted, e]
  exact (BinNumber.list_attains hf.h1 hu hc (fun n k X => ⟨h0 n k X, h1 n k X, hm n k X⟩) hi
    fun n => ⟨(hK n).meas, fun X k => by
      have := (hK n).best X k
      rwa [loss_fitted, loss_fitted] at this⟩).2

/-! ## Very short bins -/

/-- **A charge on the shortest bins** makes a rule that is as good as hindsight for n² w ≤ n^(1/8). The least
width w may be as small as one likes. The rule uses the sample only. -/
theorem charged_matches (hf : Density f) (hu : NotUniform f) {w τ : ℕ → ℝ}
    (hw : ∀ᶠ n : ℕ in atTop, 0 < w n ∧ n^2*w n ≤ (n:ℝ)^(1/8:ℝ)) (hτ : ∀ᶠ n in atTop, τ n ≤ 1)
    {c : ∀ n, Fits (w n) n} (hc : ∀ n k, Fit (w n) (τ n) (c n k))
    {K : ∀ n, Sample n → Numbers (w n)} (hK : ∀ n, Minimizes (charged (c n)) (K n)) :
    Matches f (fun n X => loss f (fitted (c n (K n X)) X)) (fun n => hindsight f (c n)) := by
  rw [matches_iff]
  simp only [loss_fitted, hindsight_eq]
  exact ShortBins.charge_matches hf.h1 hu hw hτ (fun n => fits_iff.mp (hc n)) fun n => charged_iff.mp (hK n)

/-- The mean of hindsight is finite. -/
theorem hindsight_integrable (hf : Density f) (hn : 0 < n) {w τ : ℝ} (hw : 0 < w) (hw' : w ≤ 1) {c : Fits w n}
    (hc : ∀ k, Fit w τ (c k)) : Integrable (hindsight f c) (samples f n) := by
  rw [samples_eq, funext (hindsight_eq c)]
  exact BinNumber.hindsight_integrable hf.h1 hn ⟨hw, hw'⟩ (fun k => (hc k).meas)
    fun k X => wide_iff.mp ((hc k).wide X)

/-- **The perfect correction fails at w ≤ 1/(1000 n²).** For the density ½ + x and every n ≥ 200 its mean loss is
at least 5/3, and that of hindsight is at most 1/12. So it is at least 20 times as large. Both means are finite. -/
theorem perfect_fails (hn : 200 ≤ n) {w τ : ℝ} (hw : 0 < w) (hw' : w ≤ 1/(1000*n^2)) (hτ : τ ≤ 1/n)
    {c : Fits w n} (hc : ∀ k, Fit w τ (c k)) {K : Sample n → Numbers w}
    (hK : Minimizes (perfect line c) K) :
    (Integrable (hindsight line c) (samples line n) ∧ ∫ X, hindsight line c X ∂samples line n ≤ 1/12) ∧
    (Integrable (fun X => loss line (fitted (c (K X)) X)) (samples line n) ∧
      5/3 ≤ ∫ X, loss line (fitted (c (K X)) X) ∂samples line n) := by
  classical
  have e1 : line = ClosePair.line := rfl
  let T (k : ℕ) : Sample n → Fin (k+1) → ℝ :=
    if h : 1 ≤ k ∧ k * w ≤ 1 then c ⟨k, h⟩ else 0
  have hT (k : Numbers w) : T k = c k := dite_eq_left k.2
  have hF (k : ℕ) (hk : k ∈ ClosePair.counts w) : FactorFour.Fits w τ (T k) := by
    have := (fit_iff' hw).mp (hc ⟨k, (ClosePair.mem_counts hw).mp hk⟩)
    rwa [← hT] at this
  have hs (k : Numbers w) (X : Sample n) : fitted (c k) X = FactorFour.fitted X (T k X) := by
    rw [hT, fitted, hist_fitted hw ((hc k).wide X)]
  have hp (k : Numbers w) (X : Sample n) : perfect line c k X =
      FactorFour.score X (FactorFour.fitted X (T k X)) + FactorFour.meanGap ClosePair.line (T k) := by
    rw [perfect, hs, gap_eq hw (hc k).wide, hT]; rfl
  have hK' : ClosePair.PerfectChoice ClosePair.line w T fun X => (K X : ℕ) := by
    refine ⟨measurable_to_countable' fun k => ?_, fun X => (ClosePair.mem_counts hw).mpr (K X).2,
      fun X k hk => ?_⟩
    · by_cases h : 1 ≤ k ∧ k * w ≤ 1
      · convert hK.meas ⟨k, h⟩ using 1
        ext X; simp [Subtype.ext_iff]
      · convert MeasurableSet.empty using 1
        ext X
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rintro rfl
        exact h (K X).2
    · have := hK.best X ⟨k, (ClosePair.mem_counts hw).mp hk⟩
      rwa [hp, hp] at this
  have hh (X : Sample n) : hindsight line c X = ClosePair.hindsight ClosePair.line w T X := by
    refine Equiv.iInf_congr (Equiv.subtypeEquivRight fun k => (ClosePair.mem_counts hw).symm) fun k => ?_
    rw [hs]; rfl
  have hn' : (200:ℝ) ≤ n := by exact_mod_cast hn
  have hw1 : w ≤ 1 := hw'.trans ((div_le_one (by positivity)).mpr (by nlinarith))
  have h1 : 5/3 ≤ ∫ X, loss line (fitted (c (K X)) X) ∂samples line n ∧
      ∫ X, hindsight line c X ∂samples line n ≤ 1/12 := by
    simp only [hh, hs, samples_eq]
    exact ClosePair.perfect_fails hn hw hw' hτ hF hK'
  exact ⟨⟨hindsight_integrable line_density (by omega) hw hw1 hc, h1.2⟩,
    .of_integral_ne_zero (by linarith [h1.1]), h1.1⟩

/-! ## The limits of hindsight over k -/

/-- **Hindsight over k loses to equal bins** if n^(1/3) w → 0 (Theorem 6), in the same two ranges. The mean loss
of ⌊n^(1/3)⌋ equal bins, divided by the mean of the least loss over k, tends to zero. For large n both means are
finite, and the second is positive. -/
theorem hindsight_beaten (hf : Density f) (hu : NotUniform f) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    {w τ : ℕ → ℝ} (hw : ∀ n, 0 < w n) (hτ : ∀ n, 0 ≤ τ n) (hr : Range f w τ)
    (hs : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 0))
    {c : ∀ n, Fits (w n) n} (hc : ∀ n k, Fit (w n) (τ n) (c n k)) :
    let equal (n : ℕ) (X : Sample n) :=
      loss f (hist X (between fun j : Fin (⌊(n:ℝ)^(1/3:ℝ)⌋₊ + 1) => (j:ℝ) / ⌊(n:ℝ)^(1/3:ℝ)⌋₊))
    (∀ᶠ n in atTop, Integrable (equal n) (samples f n) ∧ Integrable (hindsight f (c n)) (samples f n) ∧
      0 < ∫ X, hindsight f (c n) X ∂samples f n) ∧
    Tendsto (fun n => (∫ X, equal n X ∂samples f n) / ∫ X, hindsight f (c n) X ∂samples f n) atTop (𝓝 0) := by
  intro equal
  refine ⟨?_, ?_⟩
  · obtain ⟨_, -, ho⟩ := oracle_risk hf.h1
    have ho' := oracle_tendsto hf.h1
    have hpos : 0 < C * J f := mul_pos sharpC_pos (Information.J_pos hf.h1 hu)
    have hw1 : ∀ᶠ n in atTop, w n ≤ 1 := by
      filter_upwards [hs.eventually_le_const one_pos, eventually_ge_atTop 1] with n h1 h2
      have h3 : (1:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Real.one_le_rpow (by exact_mod_cast h2) (by norm_num)
      nlinarith [hw n]
    filter_upwards [hw1, eventually_gt_atTop 0, ho'.eventually_const_lt hpos] with n h1 h2 h4
    have hi := hindsight_integrable hf h2 (hw n) h1 (hc n)
    refine ⟨?_, hi, ?_⟩
    · have hm : 0 < ⌊(n:ℝ)^(1/3:ℝ)⌋₊ :=
        Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast h2) (by norm_num))
      have hB : Wide (1/⌊(n:ℝ)^(1/3:ℝ)⌋₊ : ℝ)
          fun j : Fin (⌊(n:ℝ)^(1/3:ℝ)⌋₊ + 1) => (j:ℝ) / ⌊(n:ℝ)^(1/3:ℝ)⌋₊ := by
        have hm' : (0:ℝ) < ⌊(n:ℝ)^(1/3:ℝ)⌋₊ := by exact_mod_cast hm
        refine ⟨by simp, by rw [Fin.val_last, div_self hm'.ne'], fun j => le_of_eq ?_⟩
        simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring
      have hm' : (0:ℝ) < 1/⌊(n:ℝ)^(1/3:ℝ)⌋₊ := by positivity
      simp only [equal, loss_hist, samples_eq]
      exact ClassRule.histLoss_integrable hf.h1 h2 (isPartition_iff.mp (hB.partition hm'))
    · have h5 : ∫ X, oracle f X ∂samples f n ≤ ∫ X, hindsight f (c n) X ∂samples f n := by
        rw [samples_eq] at hi ⊢
        refine integral_mono ((ho n h2).1.congr (ae_of_all _ fun X => (oracle_eq f X).symm)) hi fun X => ?_
        have : Nonempty (Numbers (w n)) := ⟨⟨1, le_rfl, by simpa using h1⟩⟩
        exact le_ciInf fun k => best_le f X (((hc n k).wide X).partition (hw n))
      refine lt_of_lt_of_le ?_ h5
      simp only [oracle_eq, samples_eq]
      exact pos_of_mul_pos_right h4 (by positivity)
  simp only [equal, loss_hist, hindsight_eq, samples_eq]
  have hc := fun n => fits_iff.mp (hc n)
  cases hr with
  | middle h1 h2 h3 h4 h5 =>
    exact (ScanCount.equal_dense ⟨h1, hpos, hf.mass⟩ hu hw hs h3 hτ h4 hc).2.2
  | short κ h1 h2 h3 => exact ShortBins.equal_beat hf.h1 hpos hu h1 h2 h3 hc

end Survey
