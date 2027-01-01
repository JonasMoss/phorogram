import Survey.Oracle
import Survey.Prices
import PriceSides.AboveMain
import PriceSides.InProbMain
import WidthPower.Mean
import Penalised.HomogeneousFloor
import BrownianC.Width

/-! # Least width and price per bin

The main statements of oracle/entries/width-and-price.md. Fit a histogram by the best score minus a price for
the bins, over all partitions with bins of width at least w. The loss is the integrated squared error.
`Survey/Prices.lean` has the definitions.

* `K`, `slope_loss`: the loss of the rule for Brownian motion with a slope.
* `wide_fit`: at widths c n^(-1/3) the risk has the size n^(-2/3), at every fixed price.
* `price_loss`: at smaller widths the loss is a function of the price divided by L = 2 log(n^(-1/3)/w), and it
  jumps by the factor three at L.
* `price_floor`: no price does better than the price just above L, and prices up to L/2 do much worse.

With fewer partitions a fixed price is enough at much smaller widths, see `Survey/TreePrices.lean`.
Not here: the best price to second order, and more results for Brownian motion with a slope. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace Survey
open OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk
variable {n : ℕ} {f : ℝ → ℝ} {B : Bins}

/-! ## Widths of order n^(-1/3) -/

/-- The partition B of [0,T) has bins of width at least one, and among these it has the largest sum of
(ΔY)²/ℓ - price over its bins, where ℓ is the width of a bin and ΔY the increment of Y over it. -/
def BestFit (Y : ℝ → ℝ) (price T : ℝ) (B : Bins) : Prop :=
  (Cuts 0 T B ∧ ∀ e ∈ B, 1 ≤ e.2 - e.1) ∧ ∀ D : Bins, (Cuts 0 T D ∧ ∀ e ∈ D, 1 ≤ e.2 - e.1) →
    ∑ e ∈ D, ((Y e.2 - Y e.1)^2 / (e.2 - e.1) - price) ≤ ∑ e ∈ B, ((Y e.2 - Y e.1)^2 / (e.2 - e.1) - price)

/-- K(s, price) is the loss per unit of length of the penalised fit for Brownian motion with slope s. This is the
theorem `slope_loss`. -/
def K : ℝ → ℝ → ℝ := Penalised.Local.lossConstant

/-- **What K is.** Let W be a Brownian motion and observe Y(x) = W(x) + s x²/2, so that dY = s x dx + dW. Fit
s x on [0,m) by the mean slope ΔY/ℓ of Y in each bin of a best partition for the price. Such a partition exists. Its
squared error divided by m has a mean that tends to K(s, price), whichever best partitions are taken. -/
theorem slope_loss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal W P)
    (s : ℝ) {price : ℝ} (hp : 0 ≤ price) :
    let Y (ω : Ω) (x : ℝ) : ℝ := W x.toNNReal ω + s*x^2/2
    (∀ m : ℕ, ∀ᵐ ω ∂P, ∃ B, BestFit (Y ω) price m B) ∧
    ∀ B : ℕ → Ω → Bins, (∀ m : ℕ, ∀ᵐ ω ∂P, BestFit (Y ω) price m (B m ω)) →
      Tendsto (fun m : ℕ => (∫ ω, ∑ e ∈ B m ω, (∫ x in e.1..e.2,
        ((Y ω e.2 - Y ω e.1) / (e.2 - e.1) - s*x)^2) ∂P) / m) atTop (𝓝 (K s price)) := by
  intro Y
  have e (ω : Ω) (T : ℝ) (B : Bins) :
      BestFit (Y ω) price T B ↔ BrownianC.BestWide s price T (BrownianC.path W ω) B := by
    simp only [BestFit, BrownianC.BestWide, BrownianC.WideOn, cuts_iff]; rfl
  simp only [e]
  exact ⟨fun m => BrownianC.bestWide_ae h s price m, fun B hB => BrownianC.slopeLoss_tendsto h s hp hB⟩

/-- **At widths c n^(-1/3) every price gives the rate** (Theorem 1). Let f be a density in H¹[0,1] that is not uniform, zeros allowed. Let
n^(1/3) w → c > 0 and let the price be fixed. Then the fit has the risk a n^(-2/3), with
a = (1/c) ∫ f K(c^(3/2) f'/√f, price), and a ≥ C J(f). The power α of the score is not in the limit. The
tolerance τ may be any constant if α ≤ 2. For K see `slope_loss`. -/
theorem wide_fit (hf : Density f) (hu : NotUniform f) {α c price τ : ℝ} {w : ℕ → ℝ} {B : ∀ n, Sample n → Bins}
    (hα : 0 ≤ α) (hα' : α ≤ 2) (hc : 0 < c) (hp : 0 ≤ price) (hτ : 0 ≤ τ)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * w n) atTop (𝓝 c)) (hB : IsRule B)
    (h : ∀ᶠ n in atTop, ∀ X, B n X ∈ wideBins (w n) ∧
      ∀ D ∈ wideBins (w n), priced α price X D ≤ priced α price X (B n X) + τ) :
    let a := (∫ x in Ioc (0:ℝ) 1, f x * K (c^(3/2:ℝ) * deriv f x / √(f x)) price) / c
    HasRisk f (fun n X => loss f (hist X (B n X))) a ∧ C * J f ≤ a := by
  have hw0 : Tendsto w atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have h2 := h1.mul hw
    rw [zero_mul] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [← mul_assoc, ← Real.rpow_add hn']; norm_num
  have hreg : WidthPower.Regime α price c w fun _ => τ := by
    refine ⟨hα, hp, hc, hw, fun _ => hτ, fun _ => by simpa using hw0.mul_const τ, fun _ => ⟨τ, ?_⟩⟩
    filter_upwards [hw.eventually_const_lt hc, hw0.eventually_le_const zero_lt_one] with n h1 h2
    have h3 : 0 < w n := pos_of_mul_pos_right h1 (by positivity)
    exact le_mul_of_one_le_right hτ (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h3 h2 (by linarith))
  have h1 := WidthPower.power_mise_limit hf.h1 hreg (fit := B)
    (.of_forall fun n => hB.loss_measurable hf n) (h.mono fun n h2 X => near_iff.mp (h2 X))
  have h2 : C * J f ≤ Penalised.miseConstant f c price := Penalised.miseConstant_ge_sharp hf.h1 hc hp
  refine ⟨HasRisk.of_pos (lt_of_lt_of_le ?_ h2) ?_, h2⟩
  · exact mul_pos (show 0 < C from lt_trans (by norm_num) BrownianRange.sharpC_between.1) (Information.J_pos hf.h1 hu)
  · simp only [loss_hist, samples_iid]; exact h1

/-! ## Smaller widths: the jump -/

/-- L = 2 log(n^(-1/3)/w). -/
def critical (w : ℕ → ℝ) (n : ℕ) : ℝ := 2 * Real.log ((n:ℝ)^(-(1/3:ℝ)) / w n)

/-- w is much smaller than n^(-1/3) and much larger than log n/n. -/
structure Fast (w : ℕ → ℝ) : Prop where
  pos : ∀ᶠ n in atTop, 0 < w n
  small : Tendsto (critical w) atTop atTop
  large : Tendsto (fun n : ℕ => n*w n/Real.log n) atTop atTop

/-- A positive density with two continuous derivatives and no critical point in [0,1]. -/
structure Slope (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  mass : ∫ x in (0:ℝ)..1, f x = 1
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x
  slope : ∀ x ∈ Icc (0:ℝ) 1, deriv f x ≠ 0

/-- The scaled random variable Y converges to a in mean. The mean of Y exists for all large n. -/
def InMean (f : ℝ → ℝ) (Y : ∀ n, Sample n → ℝ) (a : ℝ) : Prop :=
  (∀ᶠ n in atTop, Integrable (Y n) (samples f n)) ∧
    Tendsto (fun n => ∫ X, |Y n X - a| ∂samples f n) atTop (𝓝 0)

theorem Fast.dense {w : ℕ → ℝ} (h : Fast w) : Penalised.Extreme.Fast.Dense w := ⟨h.pos, h.small, h.large⟩

theorem Slope.density (h : Slope f) : Density f :=
  let ⟨_, _, h1, _⟩ := PriceSides.smooth_pieces h.smooth h.pos h.slope h.mass
  density_iff.mpr h1

/-- The constants of the libraries in terms of J. -/
theorem fastConst_one (hf : Slope f) :
    Penalised.Extreme.Fast.fastConst f 1 = 1/(2*6^(1/3:ℝ)) * J f := by
  rw [Penalised.Extreme.Fast.fastConst, J, Real.rpow_neg (by norm_num)]
  have e : ∫ x in (0:ℝ)..1, f x^(1:ℝ) * ((deriv f x)^2/f x)^(1/3:ℝ) =
      ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    have h0 := hf.pos x hx
    have h1 : (|deriv f x|^2)^(1/3:ℝ) = |deriv f x|^(2/3:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
    rw [← sq_abs, Real.div_rpow (by positivity) h0.le, h1, Real.mul_rpow h0.le (abs_nonneg _),
      mul_div_left_comm, ← Real.rpow_sub h0, mul_comm]
    norm_num
  rw [e]; ring

/-- The loss in the libraries that treat all powers. -/
theorem power_loss (hf : Slope f) (X : Sample n) (hB : IsPartition B) :
    Penalised.Extreme.Fast.powerLoss 1 0 (ext f) X B = histLoss f X B := by
  rw [Penalised.Extreme.Fast.powerLoss_zero,
    Penalised.Extreme.Fast.realized_one hf.density.h1.dens.cont (isPartition_iff.mp hB),
    GeneralPilot.histLoss_ext]

theorem scale_sq {w : ℕ → ℝ} (hw : Fast w) : ∀ᶠ n : ℕ in atTop,
    (n / critical w n)^(2/3:ℝ) = Penalised.Extreme.Fast.countScale (Penalised.Extreme.Fast.gap w) n^2 := by
  filter_upwards [hw.small.eventually_gt_atTop 0] with n hn
  change _ = (((n:ℝ) / critical w n)^(1/3:ℝ))^2
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

theorem PriceRule.rows (hf : Slope f) {α : ℝ} {w price : ℕ → ℝ} (hw : Fast w) {B : ∀ n, Sample n → Bins}
    (hB : PriceRule f α w price (fun _ => 1) B) : Penalised.Extreme.Fast.PriceRows (ext f) α w
      (fun n => price n / critical w n) B := by
  filter_upwards [hB.near, hw.small.eventually_gt_atTop 0] with n h1 h2
  rw [samples_iid] at h1
  rw [hf.density.h1.law_ext]
  filter_upwards [h1] with X hX
  have h3 := near_iff.mp hX
  rwa [← div_mul_cancel₀ (price n) h2.ne'] at h3

/-- **The loss as a function of the price** (Theorem 2). Let the price be about q L, with q > 1/2, and put
c = 1/(2·6^(1/3)) ≈ 0.275. The loss of the rule is a c J(f) (L/n)^(2/3), in mean.

* `above`: a = q^(2/3), if q > 1, or if q = 1 and price - L - (5/3) log L → +∞.
* `below`: a = (2q-1)^(2/3) + 2 (2q-1)^(-1/3), if q < 1, or if q = 1 and price - L - (5/3) log L → -∞.

At q = 1 the factor jumps from 3 to 1. Exactly there we ask for n w/(log n)³ → ∞. The rule may use least squares,
likelihood or any other power α ≥ 0. -/
theorem price_loss (hf : Slope f) {α q : ℝ} (hα : 0 ≤ α) (hq : 1/2 < q) {w price : ℕ → ℝ} (hw : Fast w)
    (hw' : q = 1 → Tendsto (fun n : ℕ => n*w n/Real.log n^3) atTop atTop)
    (hp : Tendsto (fun n => price n / critical w n) atTop (𝓝 q))
    {B : ∀ n, Sample n → Bins} (hB : PriceRule f α w price (fun _ => 1) B) :
    let offset (n : ℕ) : ℝ := price n - (critical w n + 5/3 * Real.log (critical w n))
    let scaled (n : ℕ) (X : Sample n) : ℝ := (n / critical w n)^(2/3:ℝ) * loss f (hist X (B n X))
    (1 < q ∨ q = 1 ∧ Tendsto offset atTop atTop →
      InMean f scaled (q^(2/3:ℝ) * (1/(2*6^(1/3:ℝ)) * J f))) ∧
    (q < 1 ∨ q = 1 ∧ Tendsto offset atTop atBot →
      InMean f scaled (((2*q-1)^(2/3:ℝ) + 2 * (2*q-1)^(-(1/3):ℝ)) * (1/(2*6^(1/3:ℝ)) * J f))) := by
  intro offset scaled
  have hd := hf.density
  obtain ⟨m⟩ := Penalised.Extreme.Fast.model_of_slope hf.smooth hα hf.pos hf.slope hf.mass
  have hE := hB.rows hf hw
  have he (n : ℕ) (X : Sample n) :
      Penalised.Extreme.Fast.powerLoss 1 0 (ext f) X (B n X) = histLoss f X (B n X) :=
    power_loss hf X (hB.rule.partition n X)
  have hme : Penalised.Extreme.Fast.MeasurablePower (ext f) 1 (fun _ => 0) B :=
    .of_forall fun n => by
      simp only [he]; exact (hB.rule.loss_measurable hd n).aestronglyMeasurable
  have hz : (1:ℝ) = 0 → (fun _ : ℕ => (0:ℝ)) = fun n : ℕ => 1/(n:ℝ) := fun h => absurd h one_ne_zero
  have convert {a b : ℝ} (hab : a = b) (h : (∀ᶠ n : ℕ in atTop, Integrable (fun X : Sample n =>
        Penalised.Extreme.Fast.powerLoss 1 0 (ext f) X (B n X)) (iidLaw (densLaw f) n)) ∧
      Tendsto (fun n : ℕ => ∫ X : Sample n,
        |Penalised.Extreme.Fast.countScale (Penalised.Extreme.Fast.gap w) n^2 *
          Penalised.Extreme.Fast.powerLoss 1 0 (ext f) X (B n X) - a| ∂iidLaw (densLaw f) n)
        atTop (𝓝 0)) : InMean f scaled b := by
    subst hab
    simp only [he] at h
    constructor
    · filter_upwards [h.1] with n hn
      simp only [scaled, loss_hist, samples_iid]
      exact hn.const_mul _
    · refine h.2.congr' ?_
      filter_upwards [scale_sq hw] with n hn
      simp only [scaled, loss_hist, samples_iid, hn]
  have hc : Penalised.Extreme.Fast.allocation (ext f) (Penalised.Extreme.Fast.slope f) 1 / 2 =
      1/(2*6^(1/3:ℝ)) * J f := by rw [Penalised.Extreme.Fast.allocation_slope, fastConst_one hf]
  -- the two sides of q = 1
  have hside (h1 : q = 1) : ∃ l U : ℝ, ∃ P : Penalised.Extreme.Fast.MarkedPieces.Conditions f {(0,1)} {(0,1)} l U,
      Nonempty (PriceSides.NearBest f α w price B) := by
    obtain ⟨l, U, -, P⟩ := PriceSides.smooth_pieces hf.smooth hf.pos hf.slope hf.mass
    refine ⟨l, U, P, ⟨⟨.of_forall fun n => hB.rule.observable n _, ?_⟩⟩⟩
    filter_upwards [hB.near] with n hn
    rw [samples_iid] at hn
    exact hn.mono fun X hX => near_iff.mp hX
  refine ⟨?_, ?_⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · have h0 : 0 < q := by linarith
      have h3 := PriceSides.high_mean_abs (s := q^(1/3:ℝ)) m hw.dense zero_le_one
        (Real.one_lt_rpow h1 (by norm_num)) (by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; simpa using hp) hE
        (Penalised.Extreme.Fast.LightMix.raw w) hz hme
      rw [hd.h1.law_ext] at h3
      refine convert ?_ h3
      rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
    · obtain ⟨l, U, P, ⟨h3⟩⟩ := hside h1
      subst h1
      obtain ⟨-, h4, h5⟩ := PriceSides.abs_above (γ := 1) (h3.row hα hw.dense (hw' rfl) hp) hd.h1 P
        (Finset.singleton_nonempty _) zero_le_one h2
      have hmix (n : ℕ) : Penalised.Extreme.Fast.MarkedBase.mix 1 n = 0 := by
        simp [Penalised.Extreme.Fast.MarkedBase.mix]
      have ht := PriceSides.target_eq (γ := 1) hd.h1 P zero_le_one
      rw [fastConst_one hf] at ht
      simp only [PriceSides.realised, hmix] at h4 h5
      rw [ht] at h4
      refine convert ?_ ⟨?_, h4⟩
      · norm_num
      · filter_upwards [h5, scale_sq hw, hw.small.eventually_gt_atTop 0, eventually_gt_atTop 0]
          with n h6 h7 h8 h9
        have h10 : (0:ℝ) < n := by exact_mod_cast h9
        have h11 : Integrable (fun X : Sample n =>
            Penalised.Extreme.Fast.countScale (Penalised.Extreme.Fast.gap w) n^2 *
              Penalised.Extreme.Fast.powerLoss 1 0 (ext f) X (B n X)) (iidLaw (densLaw f) n) := by
          rw [← hmix n]; exact h6
        rw [← h7] at h11
        exact (integrable_const_mul_iff (IsUnit.mk0 _ (by positivity)) _).mp h11
  · rintro (h1 | ⟨h1, h2⟩)
    · have h0 : 0 < 2*q-1 := by linarith
      have h3 := m.subcritical_mean_abs (s := (2*q-1)^(1/3:ℝ)) hw.dense zero_le_one hq h1
        (by positivity) (by rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num) hp hE
        (Penalised.Extreme.Fast.LightMix.raw w) hz hme
      rw [hd.h1.law_ext] at h3
      refine convert ?_ h3
      rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, Real.rpow_neg h0.le, div_eq_mul_inv 2]
      norm_num
      ring
    · obtain ⟨l, U, P, ⟨h3⟩⟩ := hside h1
      subst h1
      obtain ⟨-, h4, h5⟩ := PriceSides.abs_below (γ := 1) (h3.row hα hw.dense (hw' rfl) hp) hd.h1 P
        (Finset.singleton_nonempty _) zero_le_one h2
      have hmix (n : ℕ) : Penalised.Extreme.Fast.MarkedBase.mix 1 n = 0 := by
        simp [Penalised.Extreme.Fast.MarkedBase.mix]
      have ht := PriceSides.target_eq (γ := 1) hd.h1 P zero_le_one
      rw [fastConst_one hf] at ht
      simp only [PriceSides.realised, hmix] at h4 h5
      rw [ht] at h4
      refine convert ?_ ⟨?_, h4⟩
      · norm_num
      · filter_upwards [h5, scale_sq hw, hw.small.eventually_gt_atTop 0, eventually_gt_atTop 0]
          with n h6 h7 h8 h9
        have h10 : (0:ℝ) < n := by exact_mod_cast h9
        have h11 : Integrable (fun X : Sample n =>
            Penalised.Extreme.Fast.countScale (Penalised.Extreme.Fast.gap w) n^2 *
              Penalised.Extreme.Fast.powerLoss 1 0 (ext f) X (B n X)) (iidLaw (densLaw f) n) := by
          rw [← hmix n]; exact h6
        rw [← h7] at h11
        exact (integrable_const_mul_iff (IsUnit.mk0 _ (by positivity)) _).mp h11

/-- **No price does better, and low prices do much worse** (Theorem 2). For every sequence of nonnegative prices
the risk is at least (c J(f) - ε)(L/n)^(2/3) for large n, with c = 1/(2·6^(1/3)). If the price is at most
(1/2 + o(1)) L, then (n/L)^(2/3) times the risk tends to infinity. This includes no price at all. -/
theorem price_floor (hf : Slope f) {α : ℝ} (hα : 0 ≤ α) {w price : ℕ → ℝ} (hw : Fast w)
    (hp : ∀ᶠ n in atTop, 0 ≤ price n)
    {B : ∀ n, Sample n → Bins} (hB : PriceRule f α w price (fun _ => 1) B) :
    let risk (n : ℕ) : ℝ := (n / critical w n)^(2/3:ℝ) * ∫ X, loss f (hist X (B n X)) ∂samples f n
    (∀ᶠ n in atTop, Integrable (fun X => loss f (hist X (B n X))) (samples f n)) ∧
    (∀ a < 1/(2*6^(1/3:ℝ)) * J f, ∀ᶠ n in atTop, a < risk n) ∧
    ((∀ r > 1/2, ∀ᶠ n in atTop, price n ≤ r * critical w n) → Tendsto risk atTop atTop) := by
  intro risk
  have hd := hf.density
  obtain ⟨m⟩ := Penalised.Extreme.Fast.model_of_slope hf.smooth hα hf.pos hf.slope hf.mass
  have hE := hB.rows hf hw
  have he (n : ℕ) (X : Sample n) :
      Penalised.Extreme.Fast.powerLoss 1 0 (ext f) X (B n X) = histLoss f X (B n X) :=
    power_loss hf X (hB.rule.partition n X)
  have hme : Penalised.Extreme.Fast.MeasurablePower (ext f) 1 (fun _ => 0) B :=
    .of_forall fun n => by
      simp only [he]; exact (hB.rule.loss_measurable hd n).aestronglyMeasurable
  have hz : (1:ℝ) = 0 → (fun _ : ℕ => (0:ℝ)) = fun n : ℕ => 1/(n:ℝ) := fun h => absurd h one_ne_zero
  have hi := m.price_integrable hw.dense zero_le_one hE (Penalised.Extreme.Fast.LightMix.raw w) hz hme
  have hp' : ∀ᶠ n in atTop, 0 ≤ price n / critical w n := by
    filter_upwards [hp, hw.small.eventually_gt_atTop 0] with n h1 h2 using by positivity
  have hr : ∀ᶠ n in atTop, Penalised.Extreme.Fast.countScale (Penalised.Extreme.Fast.gap w) n^2 *
      ∫ X : Sample n, Penalised.Extreme.Fast.powerLoss 1 0 (ext f) X (B n X)
        ∂iidLaw (densLaw (ext f)) n = risk n := by
    filter_upwards [scale_sq hw] with n hn
    simp only [risk, he, hn, loss_hist, samples_iid, hd.h1.law_ext]
  refine ⟨?_, fun a ha => ?_, fun h => ?_⟩
  · filter_upwards [hi] with n hn
    simp only [he, hd.h1.law_ext] at hn
    simpa only [loss_hist, samples_iid] using hn
  · rw [← fastConst_one hf, ← Penalised.Extreme.Fast.allocation_slope] at ha
    filter_upwards [hr, m.expected_universal_floor hw.dense zero_le_one hp' hE
      (Penalised.Extreme.Fast.LightMix.raw w) (.of_forall fun _ => .inl one_pos) hi ha] with n h1 h2
    rwa [h1] at h2
  · refine (m.expected_escape hw.dense zero_le_one hp' (fun r hr => ?_) hE
      (Penalised.Extreme.Fast.LightMix.raw w) (.of_forall fun _ => .inl one_pos) hi).congr' hr
    filter_upwards [h r hr, hw.small.eventually_gt_atTop 0] with n h1 h2
    exact (div_le_iff₀ h2).mpr h1

end Survey
