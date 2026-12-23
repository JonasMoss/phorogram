module

public import CountClt.CltBounds
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Tactic

/-! # A normal limit by approximation

The last step of section 8 of `oracle/notes/clt-lean.md`, without histograms. For every ε the
variable X n has an approximation S n. The normalized S n is close to a normal law with a variance
w n that need not converge, and X n - S n has variance at most ε² n (`Approx`). If the w n are
bounded below by a number that does not depend on ε, then the variance of X n has the exact order n
(`Approx.upper`, `lower`) and the standardized X n is normal in the limit (`normal_limit`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT

/-! ### Standard deviations -/

section sd
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}

theorem cov_le_sd (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[X, Y; P] ≤ √Var[X; P] * √Var[Y; P] := by
  have h (a b : ℝ) : 0 ≤ a^2*Var[X; P] - 2*(a*b)*cov[X, Y; P] + b^2*Var[Y; P] := by
    have h1 := variance_nonneg ((fun w => a*X w) - fun w => b*Y w) P
    rw [variance_sub (hX.const_mul a) (hY.const_mul b), variance_const_mul, variance_const_mul,
      covariance_const_mul_left, covariance_const_mul_right] at h1
    linarith
  have hx := variance_nonneg X P
  have hy := variance_nonneg Y P
  set x := √Var[X; P] with hx'
  set y := √Var[Y; P] with hy'
  have ex : x^2 = Var[X; P] := Real.sq_sqrt hx
  have ey : y^2 = Var[Y; P] := Real.sq_sqrt hy
  have x0 : 0 ≤ x := Real.sqrt_nonneg _
  have y0 : 0 ≤ y := Real.sqrt_nonneg _
  simp only [← ex, ← ey] at h
  rcases x0.eq_or_lt with h0 | h0
  · by_contra! hc
    rw [← h0, zero_mul] at hc
    have h1 := h ((y^2+1)/cov[X, Y; P]) 1
    rw [← h0, mul_one, mul_assoc, div_mul_cancel₀ _ hc.ne'] at h1
    nlinarith
  rcases y0.eq_or_lt with h2 | h2
  · by_contra! hc
    rw [← h2, mul_zero] at hc
    have h1 := h 1 ((x^2+1)/cov[X, Y; P])
    rw [← h2, one_mul, mul_assoc, div_mul_cancel₀ _ hc.ne'] at h1
    nlinarith
  · have h1 := h y x
    have : 0 < 2*(x*y) := by positivity
    refine le_of_mul_le_mul_left ?_ this
    nlinarith

/-- The triangle inequality for standard deviations. -/
theorem sd_add (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    √Var[fun w => X w + Y w; P] ≤ √Var[X; P] + √Var[Y; P] := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h : Var[fun w => X w + Y w; P] = _ := variance_add hX hY
  rw [h, add_sq, Real.sq_sqrt (variance_nonneg _ _), Real.sq_sqrt (variance_nonneg _ _)]
  linarith [cov_le_sd hX hY]

theorem sd_sub (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    √Var[X; P] ≤ √Var[Y; P] + √Var[fun w => X w - Y w; P] := by
  have h := sd_add (Y := fun w => X w - Y w) hY (hX.sub hY)
  simpa only [add_sub_cancel] using h

omit [IsProbabilityMeasure P] in
theorem var_swap (X Y : Ω → ℝ) :
    Var[fun w => X w - Y w; P] = Var[fun w => Y w - X w; P] := by
  have := variance_const_mul (-1) (fun w => X w - Y w) P
  simp only [neg_mul, one_mul, neg_sub, even_two, Even.neg_pow, one_pow] at this
  exact this.symm

/-- The mean distance to the mean is at most the standard deviation. -/
theorem abs_dev_le (hX : MemLp X 2 P) : ∫ w, |X w - ∫ v, X v ∂P| ∂P ≤ √Var[X; P] := by
  have h1 : MemLp (fun w => |X w - ∫ v, X v ∂P|) 2 P := (hX.sub (memLp_const _)).norm
  refine Real.le_sqrt_of_sq_le ?_
  have h2 := variance_nonneg (fun w => |X w - ∫ v, X v ∂P|) P
  rw [variance_eq_sub h1] at h2
  rw [variance_eq_integral hX.aestronglyMeasurable.aemeasurable]
  simp only [Pi.pow_apply, sq_abs] at h2
  linarith

/-! ### Characteristic functions -/

omit [IsProbabilityMeasure P] in
theorem char_map (hX : AEStronglyMeasurable X P) (t : ℝ) :
    charFun (P.map X) t = ∫ w, Complex.exp (Complex.I * (t * X w : ℝ)) ∂P := by
  rw [charFun_apply_real, integral_map hX.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  congr 1; push_cast; ring

theorem phase_sub (x y : ℝ) :
    ‖Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)‖ ≤ |x - y| := by
  have h : Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y) =
      Complex.exp (Complex.I * y) * (Complex.exp (Complex.I * (x-y : ℝ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add]; congr 2 <;> push_cast <;> ring
  rw [h, norm_mul, mul_comm Complex.I (y:ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem char_sub (hX : Integrable X P) (hY : Integrable Y P) (s t : ℝ) :
    ‖charFun (P.map X) s - charFun (P.map Y) t‖ ≤ ∫ w, |s*X w - t*Y w| ∂P := by
  rw [char_map hX.1, char_map hY.1, ← integral_sub
    (int_phase (Z := fun w => s*X w) (hX.1.const_mul s))
    (int_phase (Z := fun w => t*Y w) (hY.1.const_mul t))]
  exact norm_integral_le_of_norm_le ((hX.const_mul s).sub (hY.const_mul t)).abs
    (ae_of_all _ fun w => phase_sub _ _)

theorem gauss_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog h : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]; exact this hb ha (le_of_not_ge h)
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b-a)) := by rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h4 := Real.add_one_le_exp (-(b-a))
  rw [abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith), h2]
  nlinarith [Real.exp_pos (-a)]

end sd

/-! ### The approximation -/

section limit
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {X S : ∀ n, Ω n → ℝ} {w : ℕ → ℝ} {c ε : ℝ}

/-- S n is an approximation of X n with an error of standard deviation ε √n, and it is close to a
normal law with variance w n. -/
structure Approx (P : ∀ n, Measure (Ω n)) (X S : ∀ n, Ω n → ℝ) (w : ℕ → ℝ) (ε : ℝ) : Prop where
  mem : ∀ᶠ n in atTop, MemLp (S n) 2 (P n)
  char : ∀ t : ℝ, Tendsto (fun n : ℕ => charFun ((P n).map fun x => S n x/√n) t -
    Complex.exp (-(w n*t^2/2 : ℝ))) atTop (𝓝 0)
  mean : Tendsto (fun n : ℕ => (∫ x, S n x ∂P n)/√n) atTop (𝓝 0)
  second : Tendsto (fun n : ℕ => (∫ x, S n x ^ 2 ∂P n)/n - w n) atTop (𝓝 0)
  near : ∀ᶠ n : ℕ in atTop, Var[fun x => X n x - S n x; P n] ≤ ε^2*n
  pos : ∀ᶠ n in atTop, 0 ≤ w n

/-- The scaled standard deviation. -/
def dev (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (n : ℕ) : ℝ := √(Var[X n; P n]/n)

omit [∀ n, IsProbabilityMeasure (P n)] in
theorem dev_nonneg (n : ℕ) : 0 ≤ dev P X n := Real.sqrt_nonneg _

omit [∀ n, IsProbabilityMeasure (P n)] in
theorem dev_sq (n : ℕ) : dev P X n ^ 2 = Var[X n; P n]/n :=
  Real.sq_sqrt (div_nonneg (variance_nonneg _ _) n.cast_nonneg)

/-- The variance of the approximation. -/
theorem Approx.var (h : Approx P X S w ε) :
    Tendsto (fun n => dev P S n ^ 2 - w n) atTop (𝓝 0) := by
  have h1 := h.second.sub (h.mean.pow 2)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [h.mem] with n hn
  rw [dev_sq, variance_eq_sub hn, div_pow, Real.sq_sqrt n.cast_nonneg]
  simp only [Pi.pow_apply]; ring

/-- The two standard deviations are close. -/
theorem Approx.dev_sub (h : Approx P X S w ε) (hX : ∀ n, MemLp (X n) 2 (P n)) (hε : 0 ≤ ε) :
    ∀ᶠ n in atTop, |dev P X n - dev P S n| ≤ ε := by
  filter_upwards [h.mem, h.near, eventually_gt_atTop 0] with n h1 h2 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h3 : √(Var[fun x => X n x - S n x; P n]/n) ≤ ε := by
    refine Real.sqrt_le_iff.mpr ⟨hε, ?_⟩
    rwa [div_le_iff₀ hn']
  have h4 := div_le_div_of_nonneg_right (sd_sub (hX n) h1) (Real.sqrt_nonneg n)
  have h5 := div_le_div_of_nonneg_right (sd_sub h1 (hX n)) (Real.sqrt_nonneg n)
  rw [var_swap (S n) (X n)] at h5
  rw [add_div, ← Real.sqrt_div' _ hn'.le, ← Real.sqrt_div' _ hn'.le, ← Real.sqrt_div' _ hn'.le]
    at h4 h5
  unfold dev
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Approx.upper (h : Approx P X S w ε) (hX : ∀ n, MemLp (X n) 2 (P n)) (hε : 0 ≤ ε) {D : ℝ}
    (hD : ∀ᶠ n in atTop, w n ≤ D) : ∀ᶠ n in atTop, dev P X n ≤ √(D+1) + ε := by
  filter_upwards [h.dev_sub hX hε, hD, h.var.eventually_le_const one_pos] with n h1 h2 h3
  have h4 : dev P S n ≤ √(D+1) := Real.le_sqrt_of_sq_le (by linarith)
  linarith [(abs_le.mp h1).2]

/-- **The lower bound.** -/
theorem Approx.lower (h : Approx P X S w ε) (hX : ∀ n, MemLp (X n) 2 (P n)) (hε : 0 < ε)
    (hw : ∀ᶠ n in atTop, c - ε ≤ √(w n)) : ∀ᶠ n in atTop, c - 3*ε ≤ dev P X n := by
  have h0 := h.var.eventually_const_le (show -ε^2 < 0 by have := pow_pos hε 2; linarith)
  filter_upwards [h.dev_sub hX hε.le, hw, h0, h.pos] with n h1 h2 h3 h4
  have h5 : √(w n) ≤ dev P S n + ε := by
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (dev_nonneg n) hε.le, ?_⟩
    nlinarith [mul_nonneg (dev_nonneg (P := P) (X := S) n) hε.le]
  linarith [(abs_le.mp h1).1]

/-- X n, centred and divided by √n. -/
def scaled (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (n : ℕ) (x : Ω n) : ℝ :=
  (X n x - ∫ y, X n y ∂P n)/√n

theorem scaled_int (hX : ∀ n, MemLp (X n) 2 (P n)) (n : ℕ) : Integrable (scaled P X n) (P n) :=
  (((hX n).integrable one_le_two).sub (integrable_const _)).div_const _

theorem scaled_abs (hX : ∀ n, MemLp (X n) 2 (P n)) (n : ℕ) :
    ∫ x, |scaled P X n x| ∂P n ≤ dev P X n := by
  simp only [scaled, abs_div, abs_of_nonneg (Real.sqrt_nonneg (n:ℝ))]
  rw [integral_div, dev, Real.sqrt_div' _ n.cast_nonneg]
  exact div_le_div_of_nonneg_right (abs_dev_le (hX n)) (Real.sqrt_nonneg _)

/-- The error of the normal law for one approximation. -/
theorem Approx.char_near (h : Approx P X S w ε) (hX : ∀ n, MemLp (X n) 2 (P n)) (hε : 0 < ε)
    {C : ℝ} (hC : ∀ᶠ n in atTop, dev P X n ≤ C) (t : ℝ) :
    ∀ᶠ n in atTop, ‖charFun ((P n).map (scaled P X n)) t -
      Complex.exp (-(dev P X n ^ 2*t^2/2 : ℝ))‖ ≤ ε*(1 + 2*|t| + t^2*(2*C+ε+1)) := by
  have e1 := (h.char t).norm.eventually_le_const (show ‖(0:ℂ)‖ < ε by simpa using hε)
  have e2 := h.mean.abs.eventually_le_const (show |(0:ℝ)| < ε by simpa using hε)
  have e3 := h.var.abs.eventually_le_const (show |(0:ℝ)| < ε by simpa using hε)
  filter_upwards [h.mem, h.near, h.dev_sub hX hε.le, hC, e1, e2, e3, h.pos,
    eventually_gt_atTop 0] with n h1 h2 h3 h4 h5 h6 h7 h8 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn'
  have iX := (hX n).integrable one_le_two
  have iS := h1.integrable one_le_two
  -- first difference
  have d1 : ‖charFun ((P n).map (scaled P X n)) t -
      charFun ((P n).map fun x => S n x/√n) t‖ ≤ |t| * (2*ε) := by
    refine (char_sub (scaled_int hX n) (iS.div_const _) t t).trans ?_
    have hR : MemLp (fun x => X n x - S n x) 2 (P n) := (hX n).sub h1
    set m := ∫ x, (X n x - S n x) ∂P n with hm
    have hm' : m = (∫ x, X n x ∂P n) - ∫ x, S n x ∂P n := integral_sub iX iS
    have iR : Integrable (fun x => |X n x - S n x - m|) (P n) :=
      ((iX.sub iS).sub (integrable_const _)).abs
    have h9 (x : Ω n) : |t*scaled P X n x - t*(S n x/√n)| ≤
        |t| * (|X n x - S n x - m|/√n + |(∫ y, S n y ∂P n)/√n|) := by
      rw [← mul_sub, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
      rw [abs_div, abs_of_pos hs, ← add_div, scaled, ← sub_div, abs_div, abs_of_pos hs]
      refine div_le_div_of_nonneg_right ?_ hs.le
      rw [show X n x - ∫ y, X n y ∂P n - S n x = (X n x - S n x - m) - ∫ y, S n y ∂P n by
        rw [hm']; ring]
      exact abs_sub _ _
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
      (((iR.div_const _).add (integrable_const _)).const_mul _) (ae_of_all _ h9)).trans ?_
    rw [integral_const_mul, integral_add' (iR.div_const _) (integrable_const _), integral_div,
      integral_const, probReal_univ, one_smul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
    have h10 : (∫ x, |X n x - S n x - m| ∂P n)/√n ≤ ε := by
      rw [div_le_iff₀ hs]
      refine (abs_dev_le hR).trans ?_
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rwa [mul_pow, Real.sq_sqrt hn'.le]
    linarith
  -- the two normal laws
  have d2 : ‖Complex.exp (-(w n*t^2/2 : ℝ)) - Complex.exp (-(dev P X n ^ 2*t^2/2 : ℝ))‖ ≤
      ε*(t^2*(2*C+ε+1)) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (gauss_sub (by positivity) (by positivity)).trans ?_
    have x0 := dev_nonneg (P := P) (X := X) n
    have s0 := dev_nonneg (P := P) (X := S) n
    have a1 : |dev P X n ^ 2 - dev P S n ^ 2| ≤ ε*(2*C+ε) := by
      rw [sq_sub_sq, abs_mul, mul_comm, abs_of_nonneg (add_nonneg x0 s0)]
      refine mul_le_mul h3 ?_ (add_nonneg x0 s0) hε.le
      linarith [(abs_le.mp h3).1]
    have a2 : |w n - dev P X n ^ 2| ≤ ε*(2*C+ε+1) := by
      have := abs_add_le (dev P S n ^ 2 - w n) (dev P X n ^ 2 - dev P S n ^ 2)
      rw [abs_sub_comm]
      calc _ = |dev P S n ^ 2 - w n + (dev P X n ^ 2 - dev P S n ^ 2)| := by congr 1; ring
        _ ≤ _ := by linarith
    rw [show w n*t^2/2 - dev P X n ^ 2*t^2/2 = t^2/2*(w n - dev P X n ^ 2) by ring, abs_mul,
      abs_of_nonneg (by positivity)]
    have a3 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ t^2/2 by positivity)
    have a4 : 0 ≤ t^2/2*(ε*(2*C+ε+1)) := (by positivity : 0 ≤ t^2/2*|w n - dev P X n ^ 2|).trans a3
    linarith
  calc _ = ‖(charFun ((P n).map (scaled P X n)) t - charFun ((P n).map fun x => S n x/√n) t) +
        (charFun ((P n).map fun x => S n x/√n) t - Complex.exp (-(w n*t^2/2 : ℝ))) +
        (Complex.exp (-(w n*t^2/2 : ℝ)) - Complex.exp (-(dev P X n ^ 2*t^2/2 : ℝ)))‖ := by
          congr 1; ring
    _ ≤ |t| * (2*ε) + ε + ε*(t^2*(2*C+ε+1)) :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add d1 h5)) d2)
    _ = _ := by ring

/-- **The exact order of the variance.** -/
theorem var_order (hX : ∀ n, MemLp (X n) 2 (P n)) (hc : 0 < c)
    (h : ∀ ε, 0 < ε → ∃ S w, Approx P X S w ε ∧ (∃ D, ∀ᶠ n in atTop, w n ≤ D) ∧
      ∀ᶠ n in atTop, c - ε ≤ √(w n)) :
    ∃ C, 0 < C ∧ ∀ᶠ n in atTop, c/4 ≤ dev P X n ∧ dev P X n ≤ C := by
  obtain ⟨S, w, h1, ⟨D, h2⟩, h3⟩ := h (c/4) (by positivity)
  refine ⟨√(D+1) + c/4, by positivity, ?_⟩
  filter_upwards [h1.upper hX (by positivity) h2, h1.lower hX (by positivity) h3] with n h4 h5
  exact ⟨by linarith, h4⟩

/-- **The normal limit.** -/
theorem normal_limit (hX : ∀ n, MemLp (X n) 2 (P n)) (hc : 0 < c)
    (h : ∀ ε, 0 < ε → ∃ S w, Approx P X S w ε ∧ (∃ D, ∀ᶠ n in atTop, w n ≤ D) ∧
      ∀ᶠ n in atTop, c - ε ≤ √(w n)) :
    TendstoInDistribution (fun n x => (X n x - ∫ y, X n y ∂P n)/√Var[X n; P n]) atTop
      (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  obtain ⟨C, hC, hb⟩ := var_order hX hc h
  -- the normal law with the variance of X n
  have key (t : ℝ) : Tendsto (fun n => charFun ((P n).map (scaled P X n)) t -
      Complex.exp (-(dev P X n ^ 2*t^2/2 : ℝ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_order.mpr ⟨fun a ha => .of_forall fun n => ha.trans_le (norm_nonneg _),
      fun a ha => ?_⟩
    let B := 1 + 2*|t| + t^2*(2*C+1+1)
    have hB : 0 < B := by positivity
    obtain ⟨S, w, h1, -, -⟩ := h (min 1 (a/(2*B))) (by positivity)
    filter_upwards [h1.char_near hX (by positivity) (hb.mono fun n h => h.2) t] with n hn
    refine hn.trans_lt ?_
    have e1 : min 1 (a/(2*B)) ≤ 1 := min_le_left _ _
    have e2 : min 1 (a/(2*B)) ≤ a/(2*B) := min_le_right _ _
    calc _ ≤ a/(2*B)*B := by
          refine mul_le_mul e2 ?_ (by positivity) (by positivity)
          simp only [B]; gcongr
      _ = a/2 := by field_simp
      _ < a := by linarith
  have hm (n) : AEStronglyMeasurable (fun x => (X n x - ∫ y, X n y ∂P n)/√Var[X n; P n]) (P n) :=
    (((hX n).aestronglyMeasurable.sub aestronglyMeasurable_const).mul_const
      (√Var[X n; P n])⁻¹).congr (ae_of_all _ fun x => (div_eq_mul_inv _ _).symm)
  refine TendstoInDistribution.of_tendsto_charFun (fun n => (hm n).aemeasurable) aemeasurable_id
    fun s => ?_
  rw [Measure.map_id, charFun_gaussianReal]
  have e0 : Complex.exp (s*(0:ℝ)*Complex.I - ((1:ℝ≥0):ℝ)*s^2/2) =
      Complex.exp (-(s^2/2 : ℝ)) := by congr 1; push_cast; ring
  rw [e0]
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  -- a subsequence with convergent variances
  obtain ⟨σ, hσ, φ, hφ, hl⟩ := tendsto_subseq_of_frequently_bounded
    (Metric.isBounded_Icc (c/4) C) (hns.eventually hb).frequently
  rw [isClosed_Icc.closure_eq] at hσ
  have hσ0 : 0 < σ := lt_of_lt_of_le (by positivity) hσ.1
  have hm' : Tendsto (fun k => ns (φ k)) atTop atTop := hns.comp hφ.tendsto_atTop
  refine ⟨φ, ?_⟩
  have hinv : Tendsto (fun k => s/dev P X (ns (φ k))) atTop (𝓝 (s/σ)) :=
    tendsto_const_nhds.div hl hσ0.ne'
  -- t = s/σ
  have a1 := (key (s/σ)).comp hm'
  have a2 : Tendsto (fun k => Complex.exp (-(dev P X (ns (φ k)) ^ 2*(s/σ)^2/2 : ℝ))) atTop
      (𝓝 (Complex.exp (-(s^2/2 : ℝ)))) := by
    have h1 : Tendsto (fun k => dev P X (ns (φ k)) ^ 2*(s/σ)^2/2) atTop (𝓝 (σ^2*(s/σ)^2/2)) :=
      ((hl.pow 2).mul_const _).div_const _
    rw [show σ^2*(s/σ)^2/2 = s^2/2 by field_simp] at h1
    exact (Complex.continuous_exp.tendsto _).comp
      ((Complex.continuous_ofReal.tendsto _).comp h1).neg
  have a3 := a1.add a2
  simp only [Function.comp_apply, sub_add_cancel, zero_add] at a3
  -- replace s/σ by s/σ_n
  have a4 : Tendsto (fun k => charFun ((P (ns (φ k))).map fun x => (X (ns (φ k)) x -
      ∫ y, X (ns (φ k)) y ∂P (ns (φ k)))/√Var[X (ns (φ k)); P (ns (φ k))]) s -
      charFun ((P (ns (φ k))).map (scaled P X (ns (φ k)))) (s/σ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun k => |s/dev P X (ns (φ k)) - s/σ| * C) atTop (𝓝 0) := by
      have := ((hinv.sub_const (s/σ)).abs).mul_const C
      simpa using this
    refine squeeze_zero' (.of_forall fun k => norm_nonneg _) ?_ h1
    filter_upwards [hm'.eventually hb, hm'.eventually (eventually_gt_atTop 0)] with k hk hn
    set n := ns (φ k)
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hs : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn'
    have hd : 0 < dev P X n := lt_of_lt_of_le (by positivity) hk.1
    have e1 : √Var[X n; P n] = dev P X n * √n := by
      rw [dev, Real.sqrt_div' _ hn'.le, div_mul_cancel₀ _ hs.ne']
    have i1 : Integrable (fun x => (X n x - ∫ y, X n y ∂P n)/√Var[X n; P n]) (P n) :=
      (((hX n).integrable one_le_two).sub (integrable_const _)).div_const _
    refine (char_sub i1 (scaled_int hX n) s (s/σ)).trans ?_
    have e2 (x : Ω n) : |s*((X n x - ∫ y, X n y ∂P n)/√Var[X n; P n]) - s/σ*scaled P X n x| =
        |s/dev P X n - s/σ| * |scaled P X n x| := by
      rw [← abs_mul, e1, scaled]; congr 1; field_simp
    simp only [e2]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((scaled_abs hX n).trans hk.2) (abs_nonneg _)
  have a5 := a4.add a3
  simp only [sub_add_cancel, zero_add] at a5
  exact a5

end limit

end OracleCount.CLT
