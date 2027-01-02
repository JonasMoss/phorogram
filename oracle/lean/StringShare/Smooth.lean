import StringShare.Ends
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # The majorant and functions of the bin along a fixed path

Two functions of x satisfy the fundamental theorem of calculus: the majorant (`hull_ftc`), and
(x-a)(b-x)(σN + τ(a+b-2x)) for the bin (a,b) of x and the mean slope N of the Brownian motion on it
(`bin_ftc`). The second is 0 at each vertex. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.StringShare
open OracleCount.Penalised.Local (Path)

variable {w : Path} {a b c x y z t σ τ R : ℝ}

/-- The fundamental theorem for Lipschitz functions. -/
theorem ftc {f g : ℝ → ℝ} {K : ℝ} (hab : a ≤ b)
    (hL : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → |f y - f x| ≤ K*(y-x))
    (hd : ∀ᵐ x, HasDerivAt f (g x) x) :
    IntervalIntegrable g volume a b ∧ ∫ x in a..b, g x = f b - f a := by
  have h1 : LipschitzOnWith K.toNNReal f (uIcc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [uIcc_of_le hab] at hx hy
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal']
    rcases le_total x y with h | h
    · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h)]
      exact (hL x hx y hy h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 h))
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact (hL y hy x hx h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 h))
  refine ⟨h1.absolutelyContinuousOnInterval.intervalIntegrable_deriv.congr_ae
    (ae_restrict_of_ae (hd.mono fun x h => h.deriv)), ?_⟩
  rw [← h1.absolutelyContinuousOnInterval.integral_deriv_eq_sub]
  exact intervalIntegral.integral_congr_ae (hd.mono fun x h _ => h.deriv.symm)

/-- On a bounded set the lines above the path have bounded slopes, and the bins are bounded. -/
theorem local_bound (hw : Tame w) (R : ℝ) : ∃ K, 0 ≤ K ∧ ∀ x ∈ Icc (-R) R,
    (∀ c, (∀ s, V w s ≤ hull w x + c*(s-x)) → |c| ≤ K) ∧ |slope w x| ≤ K ∧ |lft w x| ≤ K ∧
      |rgt w x| ≤ K := by
  obtain ⟨z₀, h0⟩ := top_exists hw 0
  have hT (z : ℝ) : V w z ≤ V w z₀ := by have := h0 z; simpa using this
  have hV := V_cont w
  have hc : Continuous fun x => |V w (x+1)| + |V w (x-1)| := by fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).bddAbove_image hc.continuousOn
  have key : ∀ x ∈ Icc (-R) R, ∀ c, (∀ s, V w s ≤ hull w x + c*(s-x)) → |c| ≤ |V w z₀| + |B| := by
    intro x hx c h
    have h1 := h (x+1)
    have h2 := h (x-1)
    have h3 : hull w x ≤ V w z₀ := by
      have := hull_le (m := V w z₀) (c := 0) hw (fun s => by rw [zero_mul, add_zero]; exact hT s) x
      simpa using this
    have h4 : |V w (x+1)| + |V w (x-1)| ≤ B := hB ⟨x, hx, rfl⟩
    have h5 := neg_abs_le (V w (x+1))
    have h6 := neg_abs_le (V w (x-1))
    have h7 := abs_nonneg (V w (x+1))
    have h8 := abs_nonneg (V w (x-1))
    have h9 := le_abs_self (V w z₀)
    have h10 := le_abs_self B
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨M, hM0, hM⟩ := top_bdd hw (|V w z₀| + |B|)
  refine ⟨|V w z₀| + |B| + M + |R|, by positivity, fun x hx => ?_⟩
  have h0 : 0 ≤ |V w z₀| + |B| := by positivity
  have hx' : |x| ≤ |R| := (abs_le.2 hx).trans (le_abs_self R)
  refine ⟨fun c h => (key x hx c h).trans (by linarith [abs_nonneg R]), ?_⟩
  by_cases ht : Touch w x
  · obtain ⟨h1, h2, -, h3⟩ := hull_touch ht
    rw [h1, h2, h3, abs_zero]
    exact ⟨by positivity, by linarith, by linarith⟩
  · obtain ⟨-, -, h1, h2, h3⟩ := line_above hw ht
    have h4 := key x hx _ h3
    have h5 := hM _ h4 _ h1
    have h6 := hM _ h4 _ h2
    have h7 := abs_nonneg R
    exact ⟨by linarith, by linarith, by linarith⟩

theorem same_near (hw : Tame w) (h : ¬ Touch w x) :
    ∀ᶠ y in 𝓝 x, lft w y = lft w x ∧ rgt w y = rgt w x := by
  obtain ⟨h1, h2, -⟩ := line_above hw h
  filter_upwards [Ioo_mem_nhds h1 h2] with y hy using same_bin hw hy.1 hy.2

/-- **The majorant is the integral of its slope.** -/
theorem hull_ftc (hw : Tame w) (ht : ∀ᵐ x, ¬ Touch w x) (hab : a ≤ b) :
    IntervalIntegrable (slope w) volume a b ∧ ∫ x in a..b, slope w x = hull w b - hull w a := by
  obtain ⟨K, hK, h⟩ := local_bound hw (max |a| |b|)
  have hsub : Icc a b ⊆ Icc (-(max |a| |b|)) (max |a| |b|) := fun x hx =>
    ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1], by
      linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩
  refine ftc (K := K) hab (fun x hx y hy hxy => ?_) (ht.mono fun x hx => ?_)
  · obtain ⟨c, hc⟩ := exists_line hw x
    obtain ⟨d, hd⟩ := exists_line hw y
    have h1 := abs_le.1 ((h x (hsub hx)).1 c hc)
    have h2 := abs_le.1 ((h y (hsub hy)).1 d hd)
    have h3 := hull_le (m := hull w x - c*x) (c := c) hw (fun s => by linarith [hc s]) y
    have h4 := hull_le (m := hull w y - d*y) (c := d) hw (fun s => by linarith [hd s]) x
    have h5 : 0 ≤ y - x := sub_nonneg.2 hxy
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · have h1 : HasDerivAt (fun y => V w (lft w x) + slope w x*(y - lft w x)) (slope w x) x := by
      simpa using (((hasDerivAt_id x).sub_const (lft w x)).const_mul (slope w x)).const_add
        (V w (lft w x))
    refine h1.congr_of_eventuallyEq ((same_near hw hx).mono fun y hy => ?_)
    simp only [hull, slope, hy.1, hy.2]

/-- The mean slope of the Brownian motion on the bin of x. -/
def noise (w : Path) (x : ℝ) : ℝ := (w (rgt w x) - w (lft w x))/(rgt w x - lft w x)

/-- A function of the bin that is 0 at both ends. -/
def F (σ τ : ℝ) (w : Path) (x : ℝ) : ℝ :=
  (x - lft w x)*(rgt w x - x)*(σ*noise w x + τ*(lft w x + rgt w x - 2*x))

/-- Its derivative. -/
def D (σ τ : ℝ) (w : Path) (x : ℝ) : ℝ :=
  (lft w x + rgt w x - 2*x)*(σ*noise w x + τ*(lft w x + rgt w x - 2*x))
    - 2*τ*((x - lft w x)*(rgt w x - x))

theorem noise_eq (h : lft w x < rgt w x) : noise w x = slope w x + (lft w x + rgt w x) := by
  have h1 : rgt w x - lft w x ≠ 0 := by linarith
  unfold noise slope V
  field_simp; ring

theorem noise_bound (hw : Tame w) (R : ℝ) : ∃ K, 0 ≤ K ∧ ∀ x ∈ Icc (-R) R,
    |noise w x| ≤ K ∧ |lft w x| ≤ K ∧ |rgt w x| ≤ K := by
  obtain ⟨K, hK, h⟩ := local_bound hw R
  refine ⟨3*K, by positivity, fun x hx => ?_⟩
  obtain ⟨-, h1, h2, h3⟩ := h x hx
  refine ⟨?_, by linarith, by linarith⟩
  by_cases ht : Touch w x
  · obtain ⟨h4, h5, -⟩ := hull_touch ht
    simp [noise, h4, h5, hK]
  · obtain ⟨h4, h5, -⟩ := line_above hw ht
    rw [noise_eq (h4.trans h5)]
    have := abs_add_three (slope w x) (lft w x) (rgt w x)
    rw [← add_assoc]; linarith

theorem poly_bound {n K : ℝ} (hK : 0 ≤ K) (ha : |a| ≤ K) (hb : |b| ≤ K) (hx : |x| ≤ K) (hy : |y| ≤ K)
    (hn : |n| ≤ K) (hxy : x ≤ y) : |(y-a)*(b-y)*(σ*n + τ*(a+b-2*y)) - (x-a)*(b-x)*(σ*n + τ*(a+b-2*x))| ≤
      (4*K*(|σ| * K + |τ| * (4*K)) + 8 * |τ| * K^2)*(y-x) := by
  have e : (y-a)*(b-y)*(σ*n + τ*(a+b-2*y)) - (x-a)*(b-x)*(σ*n + τ*(a+b-2*x)) =
      ((a+b-x-y)*(σ*n + τ*(a+b-2*y)) - 2*τ*((x-a)*(b-x)))*(y-x) := by ring
  rw [e, abs_mul, abs_of_nonneg (sub_nonneg.2 hxy)]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 hxy)
  rw [abs_le] at ha hb hx hy
  have h1 : |a+b-x-y| ≤ 4*K := abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have h2 : |a+b-2*y| ≤ 4*K := abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have h3 : |x-a| ≤ 2*K := abs_le.2 ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have h4 : |b-x| ≤ 2*K := abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have h5 : |σ*n + τ*(a+b-2*y)| ≤ |σ| * K + |τ| * (4*K) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul h1 h5 (abs_nonneg _) (by positivity)
  · rw [abs_mul, abs_mul, abs_mul, abs_two]
    have := mul_le_mul h3 h4 (abs_nonneg _) (by positivity)
    nlinarith [abs_nonneg τ]

/-- **The function of the bin is the integral of its derivative.** -/
theorem bin_ftc (hw : Tame w) (ht : ∀ᵐ x, ¬ Touch w x) (σ τ : ℝ) :
    ∫ x in (0:ℝ)..1, D σ τ w x = F σ τ w 1 - F σ τ w 0 := by
  obtain ⟨K₀, hK₀, h₀⟩ := noise_bound hw 1
  let K := K₀ + 1
  have hK : 0 ≤ K := by positivity
  have h : ∀ x ∈ Icc (0:ℝ) 1, |noise w x| ≤ K ∧ |lft w x| ≤ K ∧ |rgt w x| ≤ K ∧ |x| ≤ K := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := h₀ x ⟨by linarith [hx.1], hx.2⟩
    have h4 : |x| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], hx.2⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine (ftc (K := 4*K*(|σ| * K + |τ| * (4*K)) + 8 * |τ| * K^2) zero_le_one (fun x hx y hy hxy => ?_)
    (ht.mono fun x hx => ?_)).2
  · obtain ⟨n1, a1, b1, x1⟩ := h x hx
    obtain ⟨n2, a2, b2, x2⟩ := h y hy
    obtain ⟨c, c1, c2, c3, c4⟩ := bin_spec hw x
    obtain ⟨d, d1, d2, d3, d4⟩ := bin_spec hw y
    by_cases hr : rgt w x ≤ y
    · have h1 : rgt w x ≤ lft w y := le_lft ⟨c, c4⟩ hr
      have p1 := poly_bound (σ := σ) (τ := τ) hK a1 b1 x1 b1 n1 c2
      have p2 := poly_bound (σ := σ) (τ := τ) hK a2 b2 a2 x2 n2 d1
      rw [sub_self, mul_zero, zero_mul, zero_sub, abs_neg] at p1
      rw [sub_self (lft w y), zero_mul, zero_mul, sub_zero] at p2
      refine (abs_sub _ _).trans ((add_le_add p2 p1).trans ?_)
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · have e : lft w y = lft w x ∧ rgt w y = rgt w x := by
        rcases lt_or_eq_of_le (c1.trans hxy) with h1 | h1
        · exact same_bin hw h1 (not_le.1 hr)
        · have : y = x := le_antisymm (h1 ▸ c1) hxy
          rw [this]; exact ⟨rfl, rfl⟩
      have p := poly_bound (σ := σ) (τ := τ) hK a1 b1 x1 x2 n1 hxy
      unfold F noise
      rw [e.1, e.2]; exact p
  · have h1 : HasDerivAt (fun y => (y - lft w x)*(rgt w x - y)*
        (σ*noise w x + τ*(lft w x + rgt w x - 2*y))) (D σ τ w x) x := by
      have d1 := (hasDerivAt_id x).sub_const (lft w x)
      have d2 := (hasDerivAt_id x).const_sub (rgt w x)
      have d3 := ((((hasDerivAt_id x).const_mul 2).const_sub (lft w x + rgt w x)).const_mul τ).const_add
        (σ*noise w x)
      refine ((d1.mul d2).mul d3).congr_deriv ?_
      simp only [D, id, Pi.mul_apply]; ring
    refine h1.congr_of_eventuallyEq ((same_near hw hx).mono fun y hy => ?_)
    simp only [F, noise, hy.1, hy.2]

end OracleCount.StringShare
