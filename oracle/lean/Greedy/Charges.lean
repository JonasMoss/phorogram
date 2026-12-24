import Greedy.Rounding
import Greedy.Limits
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# From errors at all grid sites to bounds in expectation

The grid and its image can both depend on the observations. We never
condition on a site being chosen by the optimal chain.
-/

open MeasureTheory Filter GreedyRounding GreedyLimits
open scoped Topology
noncomputable section
namespace GreedyRisk

def nearErr (p : Params) (s : Site) : ℝ :=
  if 2*p.r < s.e then 0 else s.err^2

def far (p : Params) (s : Site) : ℝ :=
  if 2*p.r < s.e then 1 else 0

def envelope (p : Params) (s : Site) := (charge p s)^2

/-- A pointwise version of truncating a uniformly integrable family.
The coefficient on the rare sites is fixed before taking the sample limit. -/
theorem site_bound (p : Params) {u : ℝ} (hu : 0 < u) (s : Site) :
    charge p s ≤ coeff p * nearErr p s + u * envelope p s + u⁻¹ * far p s := by
  by_cases h : 2*p.r < s.e
  · simp only [nearErr,far,ite_eq_left h,mul_zero,zero_add,mul_one,envelope]
    apply le_of_mul_le_mul_left _ hu
    nlinarith only [mul_inv_cancel₀ hu.ne', sq_nonneg (u*charge p s-1),
      mul_nonneg hu.le (charge_nonneg p s)]
  · have hb : bad p s = 0 := ite_eq_right h
    simp only [nearErr,far,ite_eq_right h,mul_zero,add_zero,charge,hb]
    exact le_add_of_nonneg_right (mul_nonneg hu.le (sq_nonneg _))

def total (n : ℕ) (xs : List Site) (v : Site → ℝ) : ℝ :=
  (xs.map v).sum / scale n

theorem total_bound (p : Params) {u : ℝ} (hu : 0 < u) {n : ℕ} (hn : 0 < n)
    (xs : List Site) :
    total n xs (charge p) ≤ coeff p * total n xs (nearErr p) +
      u * total n xs (envelope p) + u⁻¹ * total n xs (far p) := by
  unfold total
  simp only [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (scale_pos hn).le
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith only [site_bound p hu a, ih]

/-- Only a second moment of the charge at each fixed resolution is needed. -/
structure Moments {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (n : ℕ) (p : Params) (xs : Ω → List Site) (A M : ℝ) : Prop where
  nearInt : Integrable (fun x => total n (xs x) (nearErr p)) μ
  envInt : Integrable (fun x => total n (xs x) (envelope p)) μ
  farInt : Integrable (fun x => total n (xs x) (far p)) μ
  localMean : (∫ x, total n (xs x) (nearErr p) ∂μ) ≤ A * p.r
  second : (∫ x, total n (xs x) (envelope p) ∂μ) ≤ M

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- No measurable optimal comparison chain is needed, as the upper
bound will be integrated over the entire input grid. -/
def Majorizes (n : ℕ) (p : Params) (grid : List Site) (result benchmark : ℝ) : Prop :=
  grid.Pairwise (Ordered p) ∧ ∃ xs : List Site, xs.Sublist grid ∧
    chainCost (original p) xs / scale n ≤ benchmark ∧
    result ≤ chainCost (rounded p) xs / scale n

theorem compare_sample {n : ℕ} (hn : 0 < n) {p : Params} {grid : List Site}
    {r b u : ℝ} (hu : 0 < u) (h : Majorizes n p grid r b) :
    r ≤ factor p * b + 2 * (coeff p * total n grid (nearErr p) +
      u * total n grid (envelope p) + u⁻¹ * total n grid (far p)) := by
  obtain ⟨hg,xs,hxs,hb,hr⟩ := h
  have h0 := div_le_div_of_nonneg_right (transfer p hg hxs) (scale_pos hn).le
  rw [add_div, mul_div_assoc, mul_div_assoc 2] at h0
  exact hr.trans (h0.trans (add_le_add (mul_le_mul_of_nonneg_left hb (factor_nonneg p))
    (mul_le_mul_of_nonneg_left (total_bound p hu hn grid) (by norm_num))))

theorem compare_mean {n : ℕ} (hn : 0 < n) {p : Params} {xs : Ω → List Site}
    {A M u : ℝ} (hu : 0 < u) (h : Moments μ n p xs A M)
    {r b : Ω → ℝ} (hr : Integrable r μ) (hb : Integrable b μ)
    (hc : ∀ᵐ x ∂μ, Majorizes n p (xs x) (r x) (b x)) :
    (∫ x, r x ∂μ) ≤ factor p * (∫ x, b x ∂μ) + 2 * (coeff p * (A*p.r) +
      u * M + u⁻¹ * ∫ x, total n (xs x) (far p) ∂μ) := by
  have h1 := h.nearInt.const_mul (coeff p)
  have h2 := h.envInt.const_mul u
  have h3 := h.farInt.const_mul u⁻¹
  have hm := integral_mono_ae hr ((hb.const_mul (factor p)).add
    (((h1.add h2).add h3).const_mul 2)) (hc.mono fun x hx => compare_sample hn hu hx)
  rw [integral_add' (hb.const_mul _) (((h1.add h2).add h3).const_mul _),
    integral_const_mul, integral_const_mul, integral_add' (h1.add h2) h3, integral_add' h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul] at hm
  exact hm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h.localMean (coeff_nonneg p))
      (mul_le_mul_of_nonneg_left h.second hu.le)) le_rfl) (by norm_num)))
