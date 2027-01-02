import Greedy.RateTree

/-!
# One bin: bias, noise, and what a cut does to them

The loss of a bin is its bias plus its noise. A cut at u lowers the bias by `drop` and raises the noise
by a similar expression in the count errors. For a Lipschitz density a cut that removes a fixed share
of the bias is not close to an end, compared with the cube root of the bias.
-/

open MeasureTheory Set
open scoped Interval
noncomputable section
namespace GreedyStuck

variable {X : List ℝ} {f : ℝ → ℝ} {a c u L : ℝ}

/-- The mean of f on the bin. -/
def avg (f : ℝ → ℝ) (a c : ℝ) : ℝ := (∫ x in a..c, f x) / (c - a)

/-- The integral of (f - mean)^2 over the bin. -/
def bias (f : ℝ → ℝ) (a c : ℝ) : ℝ := ∫ x in a..c, (avg f a c - f x)^2

/-- The primitive of f minus its chord on the bin. -/
def tilt (f : ℝ → ℝ) (a c u : ℝ) : ℝ := (∫ x in a..u, f x) - (u-a)/(c-a) * ∫ x in a..c, f x

/-- The factor that turns squares of detrended paths into changes of the loss. -/
def fac (a c u : ℝ) : ℝ := (c-a) / ((u-a)*(c-u))

/-- What a cut at u takes from the bias. -/
def drop (f : ℝ → ℝ) (a c u : ℝ) : ℝ := fac a c u * tilt f a c u ^ 2

/-- Empirical mass minus true mass between two cuts. -/
def err (f : ℝ → ℝ) (l r : Cut X) : ℝ := ((r.k:ℝ) - l.k) / X.length - ∫ x in l.x..r.x, f x

/-- What a cut at c adds to the noise. -/
def rise (f : ℝ → ℝ) (l r c : Cut X) : ℝ :=
  fac l.x r.x c.x * (err f l c - (c.x-l.x)/(r.x-l.x) * err f l r)^2

theorem fac_pos (h1 : a < u) (h2 : u < c) : 0 < fac a c u :=
  div_pos (by linarith) (mul_pos (by linarith) (by linarith))

theorem drop_nonneg (h1 : a < u) (h2 : u < c) : 0 ≤ drop f a c u :=
  mul_nonneg (fac_pos h1 h2).le (sq_nonneg _)

theorem rise_nonneg {l r c : Cut X} (h1 : l.x < c.x) (h2 : c.x < r.x) : 0 ≤ rise f l r c :=
  mul_nonneg (fac_pos h1 h2).le (sq_nonneg _)

theorem bias_nonneg (h : a ≤ c) : 0 ≤ bias f a c :=
  intervalIntegral.integral_nonneg_of_forall h fun _ => sq_nonneg _

theorem bias_eq (hf : Continuous f) (h : a < c) :
    bias f a c = (∫ x in a..c, f x ^ 2) - (∫ x in a..c, f x)^2 / (c-a) := by
  have := (sub_pos.mpr h).ne'
  rw [bias, bin_eq (hf.intervalIntegrable _ _) ((hf.pow 2).intervalIntegrable _ _), avg]
  field_simp
  ring

theorem split_int (hf : Continuous f) (a u c : ℝ) :
    ∫ x in a..c, f x = (∫ x in a..u, f x) + ∫ x in u..c, f x :=
  (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)).symm

theorem bias_split (hf : Continuous f) (h1 : a < u) (h2 : u < c) :
    bias f a c = bias f a u + bias f u c + drop f a c u := by
  rw [bias_eq hf h1, bias_eq hf h2, bias_eq hf (h1.trans h2), split_int (f := fun x => f x ^ 2) (hf.pow 2) a u c, drop, fac,
    tilt, split_int hf a u c]
  have e1 := (sub_pos.mpr h1).ne'
  have e2 := (sub_pos.mpr h2).ne'
  have e3 := (sub_pos.mpr (h1.trans h2)).ne'
  generalize (∫ x in a..u, f x) = p
  generalize (∫ x in u..c, f x) = q
  field_simp
  ring

theorem loss_nil (hf : Continuous f) {l r : Cut X} (h : l.x < r.x) :
    loss f l [] r = bias f l.x r.x + err f l r ^ 2 / (r.x - l.x) := by
  have := (sub_pos.mpr h).ne'
  rw [bias_eq hf h, loss]
  simp only [hist]
  rw [bin_eq (hf.intervalIntegrable _ _) ((hf.pow 2).intervalIntegrable _ _), height, err]
  generalize ((r.k:ℝ) - l.k) / X.length = m
  field_simp
  ring

theorem err_add (hf : Continuous f) (l c r : Cut X) : err f l r = err f l c + err f c r := by
  rw [err, err, err, split_int hf l.x c.x r.x]; ring

theorem noise_split (hf : Continuous f) {l r c : Cut X} (h1 : l.x < c.x) (h2 : c.x < r.x) :
    err f l c ^ 2 / (c.x-l.x) + err f c r ^ 2 / (r.x-c.x) =
      err f l r ^ 2 / (r.x-l.x) + rise f l r c := by
  rw [rise, fac, err_add hf l c r]
  have e1 := (sub_pos.mpr h1).ne'
  have e2 := (sub_pos.mpr h2).ne'
  have e3 := (sub_pos.mpr (h1.trans h2)).ne'
  field_simp
  ring

theorem loss_one (hf : Continuous f) {l r c : Cut X} (h1 : l.x < c.x) (h2 : c.x < r.x) :
    loss f l [c] r = loss f l [] r - drop f l.x r.x c.x + rise f l r c := by
  have e := loss_append (cs := []) (ds := []) hf (increasing_nil.mpr h1) (increasing_nil.mpr h2)
  rw [List.nil_append] at e
  rw [e, loss_nil hf h1, loss_nil hf h2, loss_nil hf (h1.trans h2), bias_split hf h1 h2]
  linarith [noise_split hf h1 h2]

/-! ### Lipschitz densities -/

variable (hL : ∀ x y, |f x - f y| ≤ L * |x - y|)
include hL

theorem dev_le (hf : Continuous f) (h : a < c) {x : ℝ} (hx : x ∈ Icc a c) :
    |avg f a c - f x| ≤ L * (c-a) := by
  have hw := sub_pos.mpr h
  have hL0 : 0 ≤ L := by
    have := (abs_nonneg _).trans (hL 0 1); simpa using this
  have e : avg f a c - f x = (∫ y in a..c, (f y - f x)) / (c-a) := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, avg]
    field_simp
  rw [e, abs_div, abs_of_pos hw, div_le_iff₀ hw]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := c)
    (f := fun y => f y - f x) (C := L*(c-a)) fun y hy => by
      rw [uIoc_of_le h.le] at hy
      refine (hL y x).trans (mul_le_mul_of_nonneg_left ?_ hL0)
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  rwa [Real.norm_eq_abs, abs_of_pos hw] at this

theorem bias_le (hf : Continuous f) (h : a < c) : bias f a c ≤ L^2 * (c-a)^3 := by
  have h1 : bias f a c ≤ ∫ _ in a..c, (L*(c-a))^2 :=
    intervalIntegral.integral_mono_on h.le
      (((continuous_const.sub hf).pow 2).intervalIntegrable _ _) intervalIntegrable_const
      fun x hx => sq_le_sq' (abs_le.mp (dev_le hL hf h hx)).1 (abs_le.mp (dev_le hL hf h hx)).2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  exact h1.trans_eq (by ring)

/-- The largest deviation from the mean is controlled by the bias. -/
theorem exists_dev (hL0 : 0 < L) (hf : Continuous f) (h : a < c) : ∃ A, 0 ≤ A ∧
    (∀ x ∈ Icc a c, |avg f a c - f x| ≤ A) ∧ A^3 ≤ 8*L*bias f a c := by
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.le)
    ((continuous_const.sub hf).abs.continuousOn (s := Icc a c) (f := fun x => |avg f a c - f x|))
  set A := |avg f a c - f y| with hA
  refine ⟨A, abs_nonneg _, fun x hx => hmax hx, ?_⟩
  have hA0 : 0 ≤ A := abs_nonneg _
  have hAw : A ≤ L*(c-a) := dev_le hL hf h hy
  set δ := A/(2*L)
  have hδ : 0 ≤ δ := by positivity
  have hLδ : L*δ = A/2 := by unfold δ; field_simp
  have hδw : 2*δ ≤ c-a := le_of_mul_le_mul_left (by linarith) hL0
  obtain ⟨p, hp, hpc, hyp⟩ : ∃ p, a ≤ p ∧ p+δ ≤ c ∧ ∀ x ∈ Icc p (p+δ), |x-y| ≤ δ := by
    by_cases hc : y + δ ≤ c
    · exact ⟨y, hy.1, hc, fun x hx => abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
    · exact ⟨y-δ, by linarith, by linarith [hy.2],
        fun x hx => abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have hint : ∀ s t, IntervalIntegrable (fun x => (avg f a c - f x)^2) volume s t :=
    fun s t => ((continuous_const.sub hf).pow 2).intervalIntegrable s t
  have h1 : ∫ _ in p..p+δ, (A/2)^2 ≤ ∫ x in p..p+δ, (avg f a c - f x)^2 := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hint _ _) ?_
    intro x hx
    rw [← sq_abs (avg f a c - f x)]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have h2 := (hL x y).trans (mul_le_mul_of_nonneg_left (hyp x hx) hL0.le)
    have h3 : A ≤ |avg f a c - f x| + |f x - f y| := abs_sub_le _ _ _
    linarith
  have h2 : ∫ x in p..p+δ, (avg f a c - f x)^2 ≤ bias f a c :=
    intervalIntegral.integral_mono_interval hp (by linarith) hpc
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hint _ _)
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h1
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity : 0 ≤ 8*L)
  calc A^3 = 8*L*(δ*(A/2)^2) := by
        rw [show 8*L*(δ*(A/2)^2) = 8*(L*δ)*(A/2)^2 by ring, hLδ]; ring
    _ ≤ _ := h3

omit hL in
theorem tilt_le (hf : Continuous f) (h1 : a < u) (h2 : u < c) {A : ℝ}
    (hA : ∀ x ∈ Icc a c, |avg f a c - f x| ≤ A) :
    |tilt f a c u| ≤ A*(u-a) ∧ |tilt f a c u| ≤ A*(c-u) := by
  have hw := (sub_pos.mpr (h1.trans h2)).ne'
  have key (s t : ℝ) (hst : s ≤ t) (hs : a ≤ s) (ht : t ≤ c) :
      |(∫ x in s..t, f x) - avg f a c * (t-s)| ≤ A*(t-s) := by
    have e : (∫ x in s..t, f x) - avg f a c * (t-s) = -∫ x in s..t, (avg f a c - f x) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [e, abs_neg]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
      (f := fun x => avg f a c - f x) (C := A) fun x hx => by
        rw [uIoc_of_le hst] at hx
        exact hA x ⟨hs.trans hx.1.le, hx.2.trans ht⟩
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at this
  constructor
  · have e : tilt f a c u = (∫ x in a..u, f x) - avg f a c * (u-a) := by
      rw [tilt, avg]; ring
    rw [e]; exact key a u h1.le le_rfl h2.le
  · have e : tilt f a c u = -((∫ x in u..c, f x) - avg f a c * (c-u)) := by
      rw [tilt, avg, split_int hf a u c]; field_simp; ring
    rw [e, abs_neg]; exact key u c h2.le h1.le le_rfl

omit hL in
theorem fac_le (h1 : a < u) (h2 : u < c) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ u-a) (hs2 : s ≤ c-u) :
    fac a c u ≤ 2/s := by
  have e1 := sub_pos.mpr h1
  have e2 := sub_pos.mpr h2
  rw [fac, div_le_div_iff₀ (mul_pos e1 e2) hs]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs1) e2.le, mul_nonneg (sub_nonneg.mpr hs2) e1.le]

/-- A cut that takes the share τ of the bias keeps a distance to both ends. -/
theorem far_from_ends (hL0 : 0 < L) (hf : Continuous f) (h1 : a < u) (h2 : u < c) {τ : ℝ}
    (hτ : 0 < τ) (h : τ * bias f a c ≤ drop f a c u) :
    τ^3 * bias f a c ≤ 512*L^2*(min (u-a) (c-u))^3 := by
  obtain ⟨A, hA0, hA, hA3⟩ := exists_dev hL hL0 hf (h1.trans h2)
  set s := min (u-a) (c-u) with hs
  have hs0 : 0 < s := lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
  have hD := bias_nonneg (f := f) (h1.trans h2).le
  set D := bias f a c
  have ht := tilt_le hf h1 h2 hA
  have ht' : |tilt f a c u| ≤ A*s := by
    rcases min_choice (u-a) (c-u) with h' | h' <;> rw [hs, h']
    exacts [ht.1, ht.2]
  have h3 : τ*D ≤ 2*s*A^2 := by
    refine h.trans ?_
    have h4 : tilt f a c u ^ 2 ≤ (A*s)^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht' 2
    calc drop f a c u ≤ 2/s * (A*s)^2 :=
          mul_le_mul (fac_le h1 h2 hs0 (min_le_left _ _) (min_le_right _ _)) h4 (sq_nonneg _)
            (by positivity)
      _ = 2*s*A^2 := by field_simp
  rcases hD.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; positivity
  have h5 : (τ*D)^3 ≤ 512*L^2*s^3*D^2 := calc
    (τ*D)^3 ≤ (2*s*A^2)^3 := pow_le_pow_left₀ (by positivity) h3 3
    _ = 8*s^3*(A^3)^2 := by ring
    _ ≤ 8*s^3*(8*L*D)^2 := by gcongr
    _ = _ := by ring
  refine le_of_mul_le_mul_right ?_ (pow_pos h0 2)
  calc τ^3*D*D^2 = (τ*D)^3 := by ring
    _ ≤ _ := h5

end GreedyStuck
