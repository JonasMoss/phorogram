import NumberPrice.Least
import CountCurve.Main

/-! # Choosing a number of bins and choosing a price per bin are the same in the limit

The least width w is of order n^(-1/3). Losses, scores and gaps are in units of 1/(n w). The proof is in
oracle/notes/count-optimism.md, section "The count curve". -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.NumberPrice
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local CountCurve

/-- The limit of the least score plus price, for a price p/n per bin and n^(1/3) w → c. -/
def bestScore (f : ℝ → ℝ) (c p : ℝ) : ℝ := CountCurve.curve (sl f c) (ext f) p 0

/-- The limiting loss at the price p: the integral over x of f C(c^(3/2) f'/√f, p/f). -/
def priceLoss (f : ℝ → ℝ) (c p : ℝ) : ℝ := lossAt (sl f c) (ext f) p

/-- The slope of `bestScore` in the price, for p ≠ 0. -/
def binRate (f : ℝ → ℝ) (c p : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..1, BestWidth.countRate (sl f c y) (p/ext f y)

/-- p is a price for z: it maximises bestScore p - p z over all real p. -/
def PriceFor (f : ℝ → ℝ) (c z p : ℝ) : Prop := ∀ s, bestScore f c s - s*z ≤ bestScore f c p - p*z

variable {f : ℝ → ℝ} {c : ℝ} {w τ : ℕ → ℝ} {d : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ}

/-- What is asked of the density, the widths and the fits. -/
structure Setting (f : ℝ → ℝ) (c : ℝ) (w τ : ℕ → ℝ)
    (d : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ) : Prop where
  dens : FactorFour.Density f
  moves : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1
  pos : 0 < c
  width : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)
  tol : ∀ n, 0 ≤ τ n
  small : Tendsto (fun n : ℕ => n*w n*τ n) atTop (𝓝 0)
  fits : ∀ n, Fits (w n) (τ n) (d n)

/-- The slope exists, lies in (0,1], and p is a price for it. -/
theorem rate_facts (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hc : 0 < c) {p : ℝ}
    (hp : p ≠ 0) : HasDerivAt (bestScore f c) (binRate f c p) p ∧ 0 < binRate f c p ∧ binRate f c p ≤ 1 ∧
      PriceFor f c (binRate f c p) p := by
  obtain ⟨m, M, Θ, P⟩ := exists_profile h c
  have := price_slope P hp
  exact ⟨this, slope_pos h hne hc (slope_price P this), slope_le_one P this, slope_price P this⟩

/-- Every z in (0,1) has a price, and every price is one for some z in (0,1]. -/
theorem prices (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hc : 0 < c) :
    (∀ z, 0 < z → z < 1 → ∃ p, PriceFor f c z p) ∧ ∀ p, ∃ z, 0 < z ∧ z ≤ 1 ∧ PriceFor f c z p := by
  refine ⟨fun z z0 z1 => ?_, price_exists h hne hc⟩
  obtain ⟨m, M, Θ, P⟩ := exists_profile h c
  obtain ⟨B, -, hB⟩ := P.support z0 (sub_pos.mpr z1)
  obtain ⟨p, -, hp⟩ := hB z le_rfl (by linarith)
  exact ⟨p, fun s => by have := hp s; simp only [bestScore]; linarith⟩

/-- All prices for z have the same limiting loss. If z = 1 has a price, it is 1 + c³/12 ∫ f'^2. -/
theorem same_loss (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hc : 0 < c) {z p : ℝ}
    (z0 : 0 < z) (z1 : z ≤ 1) (hp : PriceFor f c z p) :
    (∀ s, PriceFor f c z s → priceLoss f c s = priceLoss f c p) ∧
      (z = 1 → priceLoss f c p = packedLoss f c) :=
  price_loss_unique h hne hc (by rwa [abs_of_pos z0]) hp

theorem Setting.lim (S : Setting f c w τ d) {z vD vS : ℝ} (hz : 0 < z) (hz1 : z ≤ 1)
    (hv : Reads f c z vD vS) {k : ∀ n, Numbers (w n)} (hk : Tendsto (fun n => k n*w n) atTop (𝓝 z)) :
    Tendsto (fun n => n*w n*∫ X, listLoss f (d n) (k n) X ∂sampleLaw f n) atTop (𝓝 vD) ∧
    Tendsto (fun n => n*w n*meanGap f (d n) (k n)) atTop (𝓝 (vD - vS)) := by
  have key : ∀ ε > 0, ∀ᶠ n in atTop, |n*w n*∫ X, listLoss f (d n) (k n) X ∂sampleLaw f n - vD| ≤ ε ∧
      |n*w n*meanGap f (d n) (k n) - (vD - vS)| ≤ ε := fun ε hε => by
    obtain ⟨κ, ρ, hκ, hρ, H⟩ := number_limit S.dens S.moves S.pos S.width hz hz1 hv hε
    filter_upwards [H, S.small.eventually (gt_mem_nhds hκ), Metric.tendsto_nhds.mp hk ρ hρ] with n h1 h2 h3
    rw [Real.dist_eq] at h3
    exact h1 _ _ (S.fits n) (S.tol n) h2.le (k n) h3.le
  constructor <;> refine Metric.tendsto_nhds.mpr fun ε hε => (key (ε/2) (half_pos hε)).mono fun n hn => ?_
  · rw [Real.dist_eq]; linarith [hn.1]
  · rw [Real.dist_eq]; linarith [hn.2]

/-- **The loss at a number is the loss at a price.** Let k w → z in (0,1], and let p be any price for z. Then
n w E L_k tends to the limiting loss at p. The gap G_k, in the same units, tends to that loss less
bestScore p - p z. -/
theorem number_is_price (S : Setting f c w τ d) {z p : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (hp : PriceFor f c z p)
    {k : ∀ n, Numbers (w n)} (hk : Tendsto (fun n => k n*w n) atTop (𝓝 z)) :
    Tendsto (fun n => n*w n*∫ X, listLoss f (d n) (k n) X ∂sampleLaw f n) atTop (𝓝 (priceLoss f c p)) ∧
    Tendsto (fun n => n*w n*meanGap f (d n) (k n)) atTop
      (𝓝 (priceLoss f c p - (bestScore f c p - p*z))) :=
  S.lim hz hz1 (reads_price S.dens (by rwa [abs_of_pos hz]) hp) hk

/-- **At k w → 1** the loss is that of equal bins and the gap is 2, as for AIC's 2k/n. No price is needed. -/
theorem number_top (S : Setting f c w τ d) {k : ∀ n, Numbers (w n)}
    (hk : Tendsto (fun n => k n*w n) atTop (𝓝 1)) :
    Tendsto (fun n => n*w n*∫ X, listLoss f (d n) (k n) X ∂sampleLaw f n) atTop (𝓝 (packedLoss f c)) ∧
    Tendsto (fun n => n*w n*meanGap f (d n) (k n)) atTop (𝓝 2) := by
  have := S.lim one_pos le_rfl (reads_top f c) hk
  rwa [sub_sub_cancel] at this

/-- **The best fit at a price is, in the limit, the best fit with a number of bins.** Let p ≠ 0, and let K have
the least score plus p/n per bin. Then K w tends to `binRate` in probability. The loss at K, and the loss at any
fixed numbers k with k w → `binRate`, have the same limit. -/
theorem price_is_number (S : Setting f c w τ d) {p : ℝ} (hp : p ≠ 0) {K : ∀ n, (Fin n → ℝ) → Numbers (w n)}
    (hK : ∀ n, PricedChoice p (d n) (K n)) :
    (∀ r > 0, Tendsto (fun n => (sampleLaw f n).real {X | r < |K n X*w n - binRate f c p|}) atTop (𝓝 0)) ∧
    Tendsto (fun n => n*w n*∫ X, listLoss f (d n) (K n X) X ∂sampleLaw f n) atTop (𝓝 (priceLoss f c p)) ∧
    ∀ k : ∀ n, Numbers (w n), Tendsto (fun n => k n*w n) atTop (𝓝 (binRate f c p)) →
      Tendsto (fun n => n*w n*∫ X, listLoss f (d n) (k n) X ∂sampleLaw f n) atTop (𝓝 (priceLoss f c p)) := by
  obtain ⟨h1, h2, h3, h4⟩ := rate_facts S.dens S.moves S.pos hp
  refine ⟨fun r hr => ?_, ?_, fun k hk => (number_is_price S h2 h3 h4 hk).1⟩
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨κ, hκ, H⟩ := priced_count S.dens S.moves S.pos S.width h1 hr (half_pos hε)
    filter_upwards [H, S.small.eventually (gt_mem_nhds hκ)] with n a1 a2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    linarith [a1 _ _ (S.fits n) (S.tol n) a2.le _ (hK n)]
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨κ, hκ, H⟩ := priced_loss S.dens S.moves S.pos S.width h1 (half_pos hε)
    filter_upwards [H, S.small.eventually (gt_mem_nhds hκ)] with n a1 a2
    rw [Real.dist_eq]
    have := a1 _ _ (S.fits n) (S.tol n) a2.le _ (hK n)
    exact this.trans_lt (half_lt_self hε)

/-- **Hindsight over the numbers of bins is hindsight over the prices.** The mean of the least loss over k tends
to the least limiting loss over all real prices. With k equal bins added for every k, the limit is the smaller of
that and the least of z + (c³/12 ∫ f'^2)/z² over z in (0,1]. -/
theorem hindsight_price (S : Setting f c w τ d) :
    Tendsto (fun n => n*w n*meanHindsight f (d n)) atTop (𝓝 (⨅ p : ℝ, priceLoss f c p)) ∧
    Tendsto (fun n => n*w n*∫ X, hindsight f (joint (d n)) X ∂sampleLaw f n) atTop
      (𝓝 (min (⨅ p : ℝ, priceLoss f c p) (⨅ z : Ioc (0:ℝ) 1, evenCurve f c z))) := by
  have key : ∀ ε > 0, ∀ᶠ n in atTop, |n*w n*meanHindsight f (d n) - ⨅ p : ℝ, priceLoss f c p| ≤ ε ∧
      |n*w n*∫ X, hindsight f (joint (d n)) X ∂sampleLaw f n -
        min (⨅ p : ℝ, priceLoss f c p) (⨅ z : Ioc (0:ℝ) 1, evenCurve f c z)| ≤ ε := fun ε hε => by
    obtain ⟨κ, hκ, H⟩ := least_limit S.dens S.moves S.pos S.width hε
    filter_upwards [H, S.small.eventually (gt_mem_nhds hκ)] with n h1 h2
    exact h1 _ _ (S.fits n) (S.tol n) h2.le
  constructor <;> refine Metric.tendsto_nhds.mpr fun ε hε => (key (ε/2) (half_pos hε)).mono fun n hn => ?_
  · rw [Real.dist_eq]; linarith [hn.1]
  · rw [Real.dist_eq]; linarith [hn.2]

/-- If A/H → 1, then A has the limit of H, in any units. -/
theorem same_limit {A H s : ℕ → ℝ} {v : ℝ} (h1 : Tendsto (fun n => A n/H n) atTop (𝓝 1))
    (h2 : Tendsto (fun n => s n*H n) atTop (𝓝 v)) : Tendsto (fun n => s n*A n) atTop (𝓝 v) := by
  have h3 := h1.mul h2
  rw [one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [h1.eventually (lt_mem_nhds zero_lt_one)] with n hn
  have : H n ≠ 0 := fun h => by rw [h, div_zero] at hn; exact lt_irrefl _ hn
  field_simp

/-- **The perfect correction is as good as the best price.** Let K minimise the training score plus its exact
mean gap to the test score. Its mean loss tends to the least limiting loss over all prices. -/
theorem perfect_limit (S : Setting f c w τ d) (hw : ∀ n, 0 < w n)
    {K : ∀ n, (Fin n → ℝ) → Numbers (w n)} (hK : ∀ n, PerfectChoice f (d n) (K n)) :
    Tendsto (fun n => n*w n*∫ X, listLoss f (d n) (K n X) X ∂sampleLaw f n) atTop
      (𝓝 (⨅ p : ℝ, priceLoss f c p)) := by
  have hw0 : Tendsto w atTop (𝓝 0) := by
    have := S.width.mul ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/3 by norm_num)).comp
      tendsto_natCast_atTop_atTop)
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn : (0:ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp_apply]
    rw [mul_right_comm, ← Real.rpow_add hn]; norm_num
  exact same_limit (perfect_matches S.dens S.moves hw hw0 (half_pos S.pos)
    ((S.width.eventually (lt_mem_nhds (half_lt_self S.pos))).mono fun _ h => h.le) S.tol S.small S.fits hK)
    (hindsight_price S).1

end OracleCount.NumberPrice
