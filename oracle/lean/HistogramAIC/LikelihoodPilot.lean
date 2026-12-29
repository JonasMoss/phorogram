module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Forward KL comparison for the modified RMG score in
oracle/notes/likelihood-count.md, "A pilot correction with a smaller RMG penalty".
Work under the true law P, writing v = g/f and r = q/f. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot

/-- Only the lower tail of the log ratio needs a bound. -/
theorem log_sq_le {v B : ℝ} (hv : 0 < v) (hB : 2 ≤ B) (hl : -B ≤ Real.log v) :
    Real.log v ^ 2 ≤ 8 * B * (v - 1 - Real.log v) := by
  let x := Real.log v
  have hx : Real.exp x = v := Real.exp_log hv
  change x ^ 2 ≤ 8 * B * (v - 1 - x)
  change -B ≤ x at hl
  have hφ : 0 ≤ v - 1 - x := by linarith [Real.add_one_le_exp x]
  by_cases h : x ≤ -2
  · nlinarith [mul_nonneg (show 0 ≤ x+B by linarith) (show 0 ≤ -x by linarith),
      mul_nonneg (show 0 ≤ B by linarith) (show 0 ≤ 8*(v-1-x)+x by linarith)]
  let u := Real.exp (x/2)
  have hu : u^2 = v := by
    unfold u
    rw [sq, ← Real.exp_add, add_halves, hx]
  have ht : x/2 + 1 ≤ u := Real.add_one_le_exp _
  have hsq : x^2 ≤ 16*(u-1)^2 := by
    by_cases hp : 0 ≤ x
    · nlinarith [mul_nonneg (show 0 ≤ 4*(u-1)-x by linarith)
        (show 0 ≤ 4*(u-1)+x by linarith)]
    have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(x/2)))
      (Real.exp_pos (x/2)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
    have h1 : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    change (-(x/2)+1)*u ≤ 1 at hm
    have hb : -x ≤ 4*(1-u) := by nlinarith
    nlinarith [mul_nonneg (show 0 ≤ 4*(1-u)+x by linarith)
      (show 0 ≤ 4*(1-u)-x by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hB) hφ]

/-- The difference between the pilot and true log scores is small relative
to forward KL, with a price quadratic in the relative density error. -/
theorem pilot_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {v r : Ω → ℝ} {B δ ε : ℝ}
    (hB : 2 ≤ B) (hε : 0 < ε)
    (hv : ∀ᵐ x ∂P, 0 < v x ∧ -B ≤ Real.log (v x))
    (hr : ∀ᵐ x ∂P, |1 - r x| ≤ δ)
    (iv : Integrable v P) (mv : ∫ x, v x ∂P = 1)
    (il : Integrable (fun x => Real.log (v x)) P)
    (ir : Integrable (fun x => r x * Real.log (v x)) P) :
    |(∫ x, Real.log (v x) ∂P) - ∫ x, r x * Real.log (v x) ∂P| ≤
      ε * (-(∫ x, Real.log (v x) ∂P)) + 2 * B * δ^2 / ε := by
  let a := 2 * B * δ^2 / ε
  have i1 : Integrable (fun x => v x - 1) P := iv.sub (integrable_const _)
  have ia : Integrable (fun x => v x - 1 - Real.log (v x)) P := i1.sub il
  rw [← integral_sub il ir]
  refine abs_integral_le_integral_abs.trans ?_
  have hi := (ia.const_mul ε).add (integrable_const a)
  have hb : (∫ x, ε * (v x - 1 - Real.log (v x)) + a ∂P) =
      ε * (-(∫ x, Real.log (v x) ∂P)) + a := by
    rw [integral_add (ia.const_mul ε) (integrable_const a), integral_const_mul,
      integral_sub i1 il,
      integral_sub iv (integrable_const (1 : ℝ)), mv]
    simp
  refine le_trans (integral_mono_ae (il.sub ir).abs hi ?_) hb.le
  filter_upwards [hv, hr] with x hx hd
  change |Real.log (v x) - r x * Real.log (v x)| ≤ ε * (v x - 1 - Real.log (v x)) + a
  rw [← one_sub_mul, abs_mul]
  refine (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans ?_
  have hsq := log_sq_le hx.1 hB hx.2
  have hp : 0 < B := by linarith
  unfold a
  apply le_of_mul_le_mul_left _ (show 0 < 8 * B * ε by positivity)
  have h := sq_nonneg (ε * |Real.log (v x)| - 4 * B * δ)
  rw [sub_sq, mul_pow, sq_abs] at h
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg ε)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : Ω → ℝ} {B δ ε : ℝ}

/-- A normalized likelihood ratio with integrable log scores.
No independence of the fit and pilot is required. -/
structure Fit (P : Measure Ω) (r : Ω → ℝ) (B : ℝ) where
  v : Ω → ℝ
  lower : ∀ᵐ x ∂P, 0 < v x ∧ -B ≤ Real.log (v x)
  integrable : Integrable v P
  normalized : ∫ x, v x ∂P = 1
  logInt : Integrable (fun x => Real.log (v x)) P
  pilotInt : Integrable (fun x => r x * Real.log (v x)) P

def Fit.kl (g : Fit P r B) : ℝ := -(∫ x, Real.log (g.v x) ∂P)

def Fit.pilotLog (g : Fit P r B) : ℝ := ∫ x, r x * Real.log (g.v x) ∂P

/-- Penalty per observation. train and ref are empirical log likelihood
ratios to truth of the fit and pilot. pilotRef is Q log(q/f).
The same value results using absolute log densities instead. -/
def correction (train ref pilotLog pilotRef price : ℝ) : ℝ :=
  price + ((train - ref) - (pilotLog - pilotRef))

/-- The empirical terms shared by the candidates cancel exactly. -/
theorem score_iff (t s ref u v pilotRef p q : ℝ) :
    -t + correction t ref u pilotRef p ≤ -s + correction s ref v pilotRef q ↔
      -u + p ≤ -v + q := by
  unfold correction
  constructor <;> intro h <;> linarith

/-- Compare the selected corrected score with any competitor, even if
the list is sample dependent. Only the competitor pays a price. -/
theorem oracle_bound (g j : Fit P r B) (hB : 2 ≤ B) (hε : 0 < ε)
    (hr : ∀ᵐ x ∂P, |1 - r x| ≤ δ)
    {t s ref pilotRef p q : ℝ} (hp : 0 ≤ p)
    (win : -t + correction t ref g.pilotLog pilotRef p ≤
           -s + correction s ref j.pilotLog pilotRef q) :
    (1 - ε) * g.kl ≤ (1 + ε) * j.kl + q + 4 * B * δ^2 / ε := by
  have aux (a : Fit P r B) : |-a.kl - a.pilotLog| ≤ ε*a.kl + 2*B*δ^2/ε := by
    unfold Fit.kl Fit.pilotLog
    rw [neg_neg]
    exact pilot_error hB hε a.lower hr a.integrable a.normalized a.logInt a.pilotInt
  have h := (score_iff ..).mp win
  have hg := (abs_le.mp (aux g)).1
  have hj := (abs_le.mp (aux j)).2
  simp only [div_eq_mul_inv] at hg hj ⊢
  linarith

/-- Transfer a finite-sample comparison to mean risk. The remainder can
include an exceptional-event cost as well as the price and pilot error. -/
theorem mean_bound {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {chosen trial remainder : S → ℝ}
    (hc : Integrable chosen μ) (ht : Integrable trial μ) (he : Integrable remainder μ)
    (h : ∀ᵐ x ∂μ, (1 - ε) * chosen x ≤ (1 + ε) * trial x + remainder x) :
    (1 - ε) * (∫ x, chosen x ∂μ) ≤
      (1 + ε) * (∫ x, trial x ∂μ) + ∫ x, remainder x ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (ht.const_mul (1+ε)) he]
  exact integral_mono_ae (hc.const_mul _) ((ht.const_mul _).add he) h

/-- Ratio convergence given a sharp trial, a positive oracle and negligible
mean remainder. All five sequences are deterministic. -/
theorem attainment {chosen trial oracle remainder slack : ℕ → ℝ}
    (ho : ∀ᶠ n in atTop, 0 < oracle n)
    (hl : ∀ᶠ n in atTop, oracle n ≤ chosen n)
    (hc : ∀ᶠ n in atTop, (1 - slack n) * chosen n ≤
      (1 + slack n) * trial n + remainder n)
    (hs : Tendsto slack atTop (𝓝 0))
    (ht : Tendsto (fun n => trial n / oracle n) atTop (𝓝 1))
    (he : Tendsto (fun n => remainder n / oracle n) atTop (𝓝 0)) :
    Tendsto (fun n => chosen n / oracle n) atTop (𝓝 1) := by
  have hu := (((tendsto_const_nhds (x := (1:ℝ))).add hs).mul ht |>.add he).div
    ((tendsto_const_nhds (x := (1:ℝ))).sub hs) (by norm_num)
  simp only [add_zero, sub_zero, one_mul, div_one] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [ho, hl] with n hn hn'
    exact (one_le_div hn).mpr hn'
  filter_upwards [ho, hc, hs.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with n hn hb hs'
  apply (le_div_iff₀ (sub_pos.mpr hs')).mpr
  dsimp only
  rw [← mul_div_assoc, ← add_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by rwa [mul_comm (chosen n)]) hn.le

/-- The affine pilot on the benchmark has relative error at most the
absolute slope error, uniformly up to both endpoints. -/
theorem linear_pilot {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    |1 - (1 + s * (x - 1/2)) / (1/2 + x)| ≤ |s - 1| := by
  have hp : 0 < 1/2 + x := by linarith [hx.1]
  conv_lhs => arg 1; lhs; rw [← div_self hp.ne']
  rw [← sub_div, abs_div, abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  rw [show 1/2+x-(1+s*(x-1/2)) = (s-1)*(1/2-x) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr (by constructor <;> linarith [hx.1]))
    (abs_nonneg _)

/-- Error of the actual correction against (Pn - P) log(g/f), per observation. -/
theorem correction_error (g : Fit P r B) (hB : 2 ≤ B) (hε : 0 < ε)
    (hr : ∀ᵐ x ∂P, |1 - r x| ≤ δ)
    (t ref pilotRef price : ℝ) :
    |correction t ref g.pilotLog pilotRef price - (t + g.kl)| ≤
      |price| + |ref - pilotRef| + (ε * g.kl + 2 * B * δ^2 / ε) := by
  have aux : |-g.kl - g.pilotLog| ≤ ε*g.kl + 2*B*δ^2/ε := by
    unfold Fit.kl Fit.pilotLog
    rw [neg_neg]
    exact pilot_error hB hε g.lower hr g.integrable g.normalized g.logInt g.pilotInt
  unfold correction
  rw [show price + (t-ref-(g.pilotLog-pilotRef)) - (t+g.kl) =
    price - (ref-pilotRef) + (-g.kl-g.pilotLog) by ring]
  exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) aux)

/-- Mean relative error for an arbitrary sampling law. The envelope can
depend on the sample and include the cost of exceptional observations. -/
theorem mean_relative_error {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {est gap err : S → ℝ} {b : ℝ}
    (hi : Integrable est μ) (hg : Integrable gap μ) (he : Integrable err μ)
    (h : ∀ᵐ x ∂μ, |est x - gap x| ≤ err x)
    (hb : 0 < b) (hl : b ≤ ∫ x, gap x ∂μ) :
    |(∫ x, est x ∂μ) / (∫ x, gap x ∂μ) - 1| ≤ (∫ x, err x ∂μ) / b := by
  have hp := hb.trans_le hl
  rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, ← integral_sub hi hg]
  have bound := abs_integral_le_integral_abs.trans (integral_mono_ae (hi.sub hg).abs he h)
  exact div_le_div₀ ((abs_nonneg _).trans bound) bound hb hl

/-- Affine density slope from the sample mean, clipped for positivity. -/
def slope (m : ℝ) : ℝ := max (-3/2) (min (3/2) (12 * (m-1/2)))

theorem slope_sq (m : ℝ) : (slope m - 1)^2 ≤ 144 * (m - 7/12)^2 := by
  unfold slope
  rcases le_total (12 * (m-1/2)) (3/2) with h | h
  · rw [min_eq_right h]
    rcases le_total (-3/2) (12 * (m-1/2)) with h' | h'
    · rw [max_eq_right h']
      exact le_of_eq (by ring)
    rw [max_eq_left h']
    nlinarith [sq_nonneg (m-3/8)]
  rw [min_eq_left h, max_eq_right (by norm_num : (-3:ℝ)/2 ≤ 3/2)]
  nlinarith [sq_nonneg (m-5/8)]

/-- For f(x) = x + 1/2 the raw second moment is 5/12, so the variance
of the empirical mean is 11/(144 n). The moment identity is a hypothesis. -/
theorem slope_mse {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {m : S → ℝ} {n : ℝ}
    (hi : Integrable (fun x => (slope (m x) - 1)^2) μ)
    (hm : Integrable (fun x => (m x - 7/12)^2) μ)
    (hv : (∫ x, (m x - 7/12)^2 ∂μ) = 11 / (144*n)) :
    (∫ x, (slope (m x) - 1)^2 ∂μ) ≤ 11/n := by
  refine (integral_mono hi (hm.const_mul 144) (fun x => slope_sq (m x))).trans ?_
  rw [integral_const_mul, hv]
  exact le_of_eq (by ring)

end OracleCount.HistogramAIC.LikelihoodPilot
