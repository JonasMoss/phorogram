module

public import TwoNormal.JoinError
import Mathlib.Tactic

/-!
# One flat interval

`Nearly`: the centred number of bins in a flat interval of probability `p` has, given a number of
observations close to its mean, nearly the mean 0 and the variance `p s`, and a fourth moment of
the order `p²`. So its characteristic function is close to that of a normal law, with an error of
the order `p √p` (`Nearly.char`). `pin_nearly` proves it for `pinNo`, from `PinLaw`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal.Law
open TameBins
open OracleCount (iidLaw)

variable {n m : ℕ} {κ : Measure ℝ} {T : ∀ m : ℕ, (Fin m → ℝ) → ℝ} {p s B C A e t : ℝ}

/-- A statistic with nearly the mean 0 and the variance `p s`, for a number of observations near
`n p`. -/
structure Nearly (n : ℕ) (κ : Measure ℝ) (T : ∀ m : ℕ, (Fin m → ℝ) → ℝ) (p s B C A e : ℝ) :
    Prop where
  meas : ∀ m, Measurable (T m)
  bdd : ∃ b : ℝ, ∀ m, m ≤ n → ∀ y, |T m y| ≤ b
  all : ∀ m, m ≤ n → ∫ y, T m y ^ 2 ∂iidLaw κ m ≤ B
  mean : ∀ m, m ≤ n → |(m : ℝ) - n * p| ≤ A * √n → |∫ y, T m y ∂iidLaw κ m| ≤ e
  second : ∀ m, m ≤ n → |(m : ℝ) - n * p| ≤ A * √n → |∫ y, T m y ^ 2 ∂iidLaw κ m - p * s| ≤ e
  fourth : ∀ m, m ≤ n → |(m : ℝ) - n * p| ≤ A * √n → ∫ y, T m y ^ 4 ∂iidLaw κ m ≤ C * p ^ 2

/-! ## The characteristic function -/

theorem exp_taylor (x : ℝ) : ‖Complex.exp (x * Complex.I) - (1 + x * Complex.I - x ^ 2 / 2)‖ ≤
    4 * |x| ^ 3 := by
  have hn : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  rcases le_total |x| 1 with h | h
  · have h1 := Complex.exp_bound (x := x * Complex.I) (by rwa [hn]) (n := 3) (by norm_num)
    have e : ∑ i ∈ Finset.range 3, ((x : ℂ) * Complex.I) ^ i / i.factorial =
        1 + x * Complex.I - x ^ 2 / 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      rw [mul_pow (x : ℂ) Complex.I 2, Complex.I_sq]; norm_num; ring
    rw [e, hn] at h1
    refine h1.trans ?_
    have : 0 ≤ |x| ^ 3 := by positivity
    norm_num [Nat.factorial]
    linarith
  · refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖(1 : ℂ) + x * Complex.I - x ^ 2 / 2‖ ≤ 1 + |x| + |x| ^ 2 / 2 := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
      · rw [hn, norm_one]
      · simp
    have h3 : |x| ≤ |x| ^ 2 := by nlinarith
    have h4 : |x| ^ 2 ≤ |x| ^ 3 := by nlinarith [sq_nonneg |x|]
    linarith

theorem cube_le (x : ℝ) {l : ℝ} (hl : 0 < l) : |x| ^ 3 ≤ l * x ^ 2 + x ^ 4 / l := by
  have h : 0 ≤ (|x| * (l - |x|)) ^ 2 + l * |x| ^ 3 := by positivity
  have e2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have e4 : x ^ 4 = |x| ^ 4 := (Even.pow_abs (by decide) x).symm
  rw [e2, e4, ← mul_le_mul_iff_left₀ hl, add_mul, div_mul_cancel₀ _ hl.ne']
  nlinarith

theorem exp_quad {x : ℝ} (hx : 0 ≤ x) : |Real.exp (-x) - (1 - x)| ≤ x ^ 2 / 2 := by
  have h1 := Real.add_one_le_exp (-x)
  rw [abs_of_nonneg (by linarith)]
  have h2 := Real.quadratic_le_exp_of_nonneg hx
  have h3 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-x)
  have h5 : Real.exp (-x) * (1 + x + x ^ 2 / 2) ≤ 1 := by nlinarith
  have h6 : 0 < 1 + x + x ^ 2 / 2 := by positivity
  have h7 : 1 ≤ (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) := by
    nlinarith [sq_nonneg (x ^ 2)]
  nlinarith

theorem Nearly.memLp [IsProbabilityMeasure κ] (h : Nearly n κ T p s B C A e) (hm : m ≤ n)
    (q : ℝ≥0∞) : MemLp (T m) q (iidLaw κ m) := by
  obtain ⟨b, hb⟩ := h.bdd
  exact MemLp.of_bound (h.meas m).aestronglyMeasurable b (ae_of_all _ (hb m hm))

/-- **The characteristic function for one interval.** -/
theorem Nearly.char [IsProbabilityMeasure κ] (h : Nearly n κ T p s B C A e) (hp : 0 < p)
    (hs : 0 ≤ s) (hm : m ≤ n) (hA : |(m : ℝ) - n * p| ≤ A * √n) (t : ℝ) :
    ‖∫ y, Complex.exp ((t * T m y : ℝ) * Complex.I) ∂iidLaw κ m -
      ((Real.exp (-(p * s * t ^ 2 / 2)) : ℝ) : ℂ)‖ ≤ |t| * e + t ^ 2 / 2 * e +
        4 * |t| ^ 3 * (√p * (p * s + e) + C * p ^ 2 / √p) + (p * s * t ^ 2 / 2) ^ 2 / 2 := by
  have i1 : Integrable (T m) (iidLaw κ m) := (h.memLp hm 1).integrable le_rfl
  have i2 : Integrable (fun y => T m y ^ 2) (iidLaw κ m) := (h.memLp hm 2).integrable_sq
  have i4 : Integrable (fun y => T m y ^ 4) (iidLaw κ m) := by
    have := ((h.memLp hm 4).integrable_norm_pow (by norm_num))
    refine this.congr (ae_of_all _ fun y => ?_)
    simp only [Real.norm_eq_abs]
    exact Even.pow_abs (by decide) _
  have hq : 0 < √p := Real.sqrt_pos.2 hp
  have a1 := h.mean m hm hA
  have a2 := h.second m hm hA
  have a4 := h.fourth m hm hA
  set a := ∫ y, T m y ∂iidLaw κ m
  set c := ∫ y, T m y ^ 2 ∂iidLaw κ m
  have j0 : Integrable (fun y => Complex.exp ((t * T m y : ℝ) * Complex.I)) (iidLaw κ m) :=
    Integrable.of_bound (by have := h.meas m; exact Measurable.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun y => by rw [Complex.norm_exp_ofReal_mul_I])
  have j1 : Integrable (fun y => 1 + ((t * T m y : ℝ) : ℂ) * Complex.I) (iidLaw κ m) :=
    (integrable_const _).add ((i1.const_mul t).ofReal.mul_const _)
  have j2 : Integrable (fun y => ((t * T m y : ℝ) : ℂ) ^ 2 / 2) (iidLaw κ m) := by
    have : Integrable (fun y => ((t ^ 2 * T m y ^ 2 : ℝ) : ℂ) / 2) (iidLaw κ m) :=
      (i2.const_mul (t ^ 2)).ofReal.div_const 2
    refine this.congr (ae_of_all _ fun y => ?_)
    push_cast; ring
  have e1 : ∫ y, (1 + ((t * T m y : ℝ) : ℂ) * Complex.I - ((t * T m y : ℝ) : ℂ) ^ 2 / 2)
      ∂iidLaw κ m = 1 + (t * a : ℝ) * Complex.I - (t ^ 2 * c / 2 : ℝ) := by
    rw [integral_sub j1 j2, integral_add (integrable_const _)
      ((i1.const_mul t).ofReal.mul_const _), integral_mul_const, integral_complex_ofReal,
      integral_const_mul]
    have : ∫ y, ((t * T m y : ℝ) : ℂ) ^ 2 / 2 ∂iidLaw κ m = ((t ^ 2 * c / 2 : ℝ) : ℂ) := by
      rw [← integral_const_mul, ← integral_div, ← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      push_cast; ring
    rw [this]; simp [a]
  have b1 : ‖∫ y, Complex.exp ((t * T m y : ℝ) * Complex.I) ∂iidLaw κ m -
      (1 + (t * a : ℝ) * Complex.I - (t ^ 2 * c / 2 : ℝ))‖ ≤
        4 * |t| ^ 3 * (√p * (p * s + e) + C * p ^ 2 / √p) := by
    have e3 := integral_sub j0 (j1.sub j2)
    simp only [Pi.sub_apply] at e3
    rw [← e1, ← e3]
    refine (norm_integral_le_of_norm_le (((i2.const_mul (√p)).add (i4.div_const (√p))).const_mul
      (4 * |t| ^ 3)) (ae_of_all _ fun y => ?_)).trans ?_
    · refine (exp_taylor _).trans ?_
      rw [abs_mul, mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (cube_le _ hq) (by positivity)
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (integral_add (i2.const_mul _) (i4.div_const _)).le.trans ?_
      rw [integral_const_mul, integral_div]
      have := (abs_le.1 a2).2
      gcongr; linarith
  have b2 := exp_quad (show 0 ≤ p * s * t ^ 2 / 2 by positivity)
  have b3 : ‖(1 + (t * a : ℝ) * Complex.I - (t ^ 2 * c / 2 : ℝ) : ℂ) -
      ((Real.exp (-(p * s * t ^ 2 / 2)) : ℝ) : ℂ)‖ ≤ |t| * e + t ^ 2 / 2 * e +
        (p * s * t ^ 2 / 2) ^ 2 / 2 := by
    have e2 : (1 + (t * a : ℝ) * Complex.I - (t ^ 2 * c / 2 : ℝ) : ℂ) -
        ((Real.exp (-(p * s * t ^ 2 / 2)) : ℝ) : ℂ) = (t * a : ℝ) * Complex.I +
          ((-(t ^ 2 / 2 * (c - p * s)) : ℝ) : ℂ) +
            ((-(Real.exp (-(p * s * t ^ 2 / 2)) - (1 - p * s * t ^ 2 / 2)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [e2]
    refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_)
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      gcongr
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
      gcongr
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]; exact b2
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add b1 b3).trans
    (le_of_eq (by ring)))

/-! ## The number of bins in a flat interval with a bump -/

/-- The number of bins in a flat interval, centred and scaled. -/
def pinT (n : ℕ) (p e₁ : ℝ) (m : ℕ) (Y : Fin m → ℝ) : ℝ := (pinNo n p Y - e₁ * √(n * p)) / √n

/-- **One flat interval.** -/
theorem pin_nearly {N : ℕ → ℕ} {e₁ : ℝ} (hN : StrictMono N) (hP : PinLaw N s e₁ C) (hs : 0 < s)
    (hp : 0 < p) (hp1 : p ≤ 1) (hκ : ∀ᶠ j in atTop, IsProbabilityMeasure (flatLaw (N j) p))
    (hA : 0 < A) (he : 0 < e) : ∀ᶠ j in atTop, Nearly (N j) (flatLaw (N j) p) (pinT (N j) p e₁) p s
      (|C| + 1 + 2 * e₁ ^ 2) (8 * (4 * |C| + e₁ ^ 4)) A e := by
  set L : ℝ := 1 + (s + e₁ ^ 2) * A + 2 * |e₁| with hL
  have hL0 : 0 < L := by positivity
  set η : ℝ := e / (4 * L) with hη
  have h0 : 0 < η := by positivity
  have hη4 : η * L = e / 4 := by rw [hη]; field_simp
  have hroot : Tendsto (fun j => √(N j : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN.tendsto_atTop)
  filter_upwards [hκ, hP.moments p A η hp hp1 h0, hP.fourth p hp hp1,
    hroot.eventually_ge_atTop (A / p), hroot.eventually_ge_atTop (1 / η),
    hroot.eventually_ge_atTop (|e₁| * A / (√p * η)), hroot.eventually_gt_atTop 0]
    with j hκ h1 h4 r1 r2 r3 r4
  set n := N j
  set κ := flatLaw n p
  set q := √(n : ℝ)
  have hq2 : q ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hn : (0 : ℝ) < n := by rw [← hq2]; positivity
  have hsp : 0 < √p := Real.sqrt_pos.2 hp
  have hsp2 : √p ^ 2 = p := Real.sq_sqrt hp.le
  have hsp1 : √p ≤ 1 := Real.sqrt_le_one.2 hp1
  have enp : √(n * p) = q * √p := Real.sqrt_mul hn.le p
  have eT (m : ℕ) (Y : Fin m → ℝ) : pinT n p e₁ m Y = (pinNo n p Y : ℝ) / q - e₁ * √p := by
    rw [pinT, enp, show √(n : ℝ) = q from rfl]; field_simp
  have hcast : Measurable fun k : ℕ => (k : ℝ) := measurable_of_countable _
  have mM (m : ℕ) : Measurable fun Y : Fin m → ℝ => (pinNo n p Y : ℝ) :=
    hcast.comp (hP.meas n m p hp)
  have hle (m : ℕ) (Y : Fin m → ℝ) : (pinNo n p Y : ℝ) ≤ 2 * m := by exact_mod_cast pinNo_le n p Y
  have ip (m k : ℕ) : Integrable (fun Y : Fin m → ℝ => (pinNo n p Y : ℝ) ^ k) (iidLaw κ m) :=
    Integrable.of_bound ((mM m).pow_const k).aestronglyMeasurable ((2 * m : ℝ) ^ k)
      (ae_of_all _ fun Y => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hle m Y) k)
  have i1 (m : ℕ) : Integrable (fun Y : Fin m → ℝ => (pinNo n p Y : ℝ)) (iidLaw κ m) := by
    simpa using ip m 1
  -- the mean and the second moment
  have mean (m : ℕ) : ∫ Y, pinT n p e₁ m Y ∂iidLaw κ m =
      (∫ Y, (pinNo n p Y : ℝ) ∂iidLaw κ m) / q - e₁ * √p := by
    simp only [eT]
    rw [integral_sub ((i1 m).div_const _) (integrable_const _), integral_div]; simp
  have second (m : ℕ) : ∫ Y, pinT n p e₁ m Y ^ 2 ∂iidLaw κ m =
      (∫ Y, (pinNo n p Y : ℝ) ^ 2 ∂iidLaw κ m) / n -
        2 * e₁ * √p * ((∫ Y, (pinNo n p Y : ℝ) ∂iidLaw κ m) / q) + e₁ ^ 2 * p := by
    have e : (fun Y : Fin m → ℝ => pinT n p e₁ m Y ^ 2) = fun Y => (pinNo n p Y : ℝ) ^ 2 / n -
        2 * e₁ * √p * ((pinNo n p Y : ℝ) / q) + e₁ ^ 2 * p := by
      funext Y; rw [eT, sub_sq, mul_pow, hsp2, div_pow, hq2]; ring
    have i : Integrable (fun Y : Fin m → ℝ => (pinNo n p Y : ℝ) ^ 2 / n -
        2 * e₁ * √p * ((pinNo n p Y : ℝ) / q)) (iidLaw κ m) :=
      ((ip m 2).div_const _).sub (((i1 m).div_const _).const_mul _)
    rw [e, integral_add i (integrable_const _), integral_sub ((ip m 2).div_const _)
      (((i1 m).div_const _).const_mul _), integral_div, integral_const_mul, integral_div]
    simp
  -- the root of the number of observations
  have good (m : ℕ) (hm : m ≤ n) (hA' : |(m : ℝ) - n * p| ≤ A * q) :
      |(∫ Y, (pinNo n p Y : ℝ) ∂iidLaw κ m) / q - e₁ * √p| ≤ 2 * η ∧
      |(∫ Y, (pinNo n p Y : ℝ) ^ 2 ∂iidLaw κ m) / n - (s + e₁ ^ 2) * p| ≤
        η + (s + e₁ ^ 2) * A * η := by
    obtain ⟨k1, k2⟩ := h1 m hA'
    have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
    have hmq : √(m : ℝ) ≤ q := Real.sqrt_le_sqrt hm'
    have c1 : |√(m : ℝ) - q * √p| * (√p * q) ≤ A * q := by
      refine le_trans ?_ hA'
      have e : (m : ℝ) - n * p = (√(m : ℝ) - q * √p) * (√(m : ℝ) + q * √p) := by
        have h5 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
        calc (m : ℝ) - n * p = √(m : ℝ) ^ 2 - q ^ 2 * √p ^ 2 := by rw [h5, hq2, hsp2]
          _ = _ := by ring
      rw [e, abs_mul, abs_of_nonneg (show 0 ≤ √(m : ℝ) + q * √p by positivity)]
      gcongr
      linarith [Real.sqrt_nonneg (m : ℝ), mul_comm q √p]
    have c2 : |e₁| * |√(m : ℝ) - q * √p| ≤ η * q := by
      rw [div_le_iff₀ (by positivity)] at r3
      have : |√(m : ℝ) - q * √p| * √p ≤ A := by
        refine le_of_mul_le_mul_right ?_ r4
        linarith
      have h5 : |e₁| * |√(m : ℝ) - q * √p| * √p ≤ η * q * √p := by
        calc _ = |e₁| * (|√(m : ℝ) - q * √p| * √p) := by ring
          _ ≤ |e₁| * A := by gcongr
          _ ≤ _ := by linarith
      exact le_of_mul_le_mul_right h5 hsp
    have c3 : 1 ≤ η * q := by rwa [div_le_iff₀ h0, mul_comm] at r2
    constructor
    · have e : (∫ Y, (pinNo n p Y : ℝ) ∂iidLaw κ m) / q - e₁ * √p =
          ((∫ Y, (pinNo n p Y : ℝ) ∂iidLaw κ m - e₁ * √m) + e₁ * (√(m : ℝ) - q * √p)) / q := by
        field_simp; ring
      rw [e, abs_div, abs_of_pos r4, div_le_iff₀ r4]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have : η * √(m : ℝ) ≤ η * q := by gcongr
      linarith
    · have e : (∫ Y, (pinNo n p Y : ℝ) ^ 2 ∂iidLaw κ m) / n - (s + e₁ ^ 2) * p =
          ((∫ Y, (pinNo n p Y : ℝ) ^ 2 ∂iidLaw κ m - (s + e₁ ^ 2) * m) +
            (s + e₁ ^ 2) * (m - n * p)) / n := by
        field_simp; ring
      rw [e, abs_div, abs_of_pos hn, div_le_iff₀ hn]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (show 0 ≤ s + e₁ ^ 2 by positivity)]
      have d1 : η * (m : ℝ) ≤ η * n := by gcongr
      have d2 : (s + e₁ ^ 2) * |(m : ℝ) - n * p| ≤ (s + e₁ ^ 2) * (A * (η * q * q)) := by
        gcongr
        refine hA'.trans ?_
        gcongr
        exact le_mul_of_one_le_left r4.le c3
      have d3 : (s + e₁ ^ 2) * (A * (η * q * q)) = (s + e₁ ^ 2) * A * η * n := by rw [← hq2]; ring
      linarith
  have fourth4 (m : ℕ) (hm : m ≤ n) : (∫ Y, (pinNo n p Y : ℝ) ^ 4 ∂iidLaw κ m) ≤ |C| * m ^ 2 :=
    (h4 m).trans (by gcongr; exact le_abs_self C)
  refine ⟨fun m => ?_, ⟨2 * n / q + |e₁| * √p, fun m hm Y => ?_⟩, fun m hm => ?_,
    fun m hm hA' => ?_, fun m hm hA' => ?_, fun m hm hA' => ?_⟩
  · simp only [funext (eT m)]
    exact ((mM m).div_const _).sub_const _
  · have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
    rw [eT]
    refine (abs_sub _ _).trans (add_le_add ?_ (by rw [abs_mul, abs_of_pos hsp]))
    rw [abs_of_nonneg (by positivity)]
    gcongr
    exact (hle m Y).trans (by linarith)
  · have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
    have k (Y : Fin m → ℝ) : pinT n p e₁ m Y ^ 2 ≤
        (pinNo n p Y : ℝ) ^ 4 / n ^ 2 + (1 + 2 * e₁ ^ 2) := by
      rw [eT]
      have k1 : ((pinNo n p Y : ℝ) / q) ^ 4 = (pinNo n p Y : ℝ) ^ 4 / n ^ 2 := by
        rw [← hq2]; ring
      rw [← k1]
      set x := (pinNo n p Y : ℝ) / q
      have k2 : (e₁ * √p) ^ 2 ≤ e₁ ^ 2 := by
        rw [mul_pow, hsp2]; exact mul_le_of_le_one_right (sq_nonneg _) hp1
      nlinarith [sq_nonneg (x + e₁ * √p), sq_nonneg (x ^ 2 - 1)]
    refine (integral_mono_of_nonneg (ae_of_all _ fun Y => sq_nonneg _)
      (((ip m 4).div_const _).add (integrable_const _)) (ae_of_all _ k)).trans ?_
    refine (integral_add ((ip m 4).div_const _) (integrable_const _)).le.trans ?_
    rw [integral_div]
    have k3 : (∫ Y, (pinNo n p Y : ℝ) ^ 4 ∂iidLaw κ m) / n ^ 2 ≤ |C| := by
      rw [div_le_iff₀ (by positivity)]
      exact (fourth4 m hm).trans (by gcongr)
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  · rw [mean]
    have := (good m hm hA').1
    have : 1 ≤ L := by rw [hL]; have : 0 ≤ (s + e₁ ^ 2) * A := by positivity
                       linarith [abs_nonneg e₁]
    nlinarith
  · rw [second]
    obtain ⟨g1, g2⟩ := good m hm hA'
    set x := (∫ Y, (pinNo n p Y : ℝ) ∂iidLaw κ m) / q
    set y := (∫ Y, (pinNo n p Y : ℝ) ^ 2 ∂iidLaw κ m) / n
    have e2 : y - 2 * e₁ * √p * x + e₁ ^ 2 * p - p * s =
        (y - (s + e₁ ^ 2) * p) + -(2 * e₁ * √p * (x - e₁ * √p)) := by
      have : e₁ ^ 2 * p = e₁ ^ 2 * √p ^ 2 := by rw [hsp2]
      linarith
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    have k1 : |-(2 * e₁ * √p * (x - e₁ * √p))| ≤ 2 * |e₁| * 1 * (2 * η) := by
      rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hsp]
      gcongr
    have k2 : η * L = η + (s + e₁ ^ 2) * A * η + 2 * |e₁| * η := by rw [hL]; ring
    have k3 : 0 ≤ (s + e₁ ^ 2) * A * η := by positivity
    linarith
  · have hm2 : (m : ℝ) ≤ 2 * (n * p) := by
      have k1 := (abs_le.1 hA').2
      rw [div_le_iff₀ hp] at r1
      have : A * q ≤ n * p := by
        calc A * q ≤ q * p * q := by gcongr
          _ = n * p := by rw [← hq2]; ring
      linarith
    have k (Y : Fin m → ℝ) : pinT n p e₁ m Y ^ 4 ≤
        8 * ((pinNo n p Y : ℝ) ^ 4 / n ^ 2) + 8 * (e₁ ^ 4 * p ^ 2) := by
      rw [eT]
      have k1 : ((pinNo n p Y : ℝ) / q) ^ 4 = (pinNo n p Y : ℝ) ^ 4 / n ^ 2 := by
        rw [← hq2]; ring
      have k2 : e₁ ^ 4 * p ^ 2 = (e₁ * √p) ^ 4 := by
        rw [mul_pow, show √p ^ 4 = (√p ^ 2) ^ 2 by ring, hsp2]
      rw [← k1, k2]
      set x := (pinNo n p Y : ℝ) / q
      set y := e₁ * √p
      have k3 : (x - y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x + y)]
      have k4 : ((x - y) ^ 2) ^ 2 ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) k3 2
      nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
    refine (integral_mono_of_nonneg (ae_of_all _ fun Y => by positivity)
      ((((ip m 4).div_const _).const_mul 8).add (integrable_const _)) (ae_of_all _ k)).trans ?_
    refine (integral_add (((ip m 4).div_const _).const_mul 8) (integrable_const _)).le.trans ?_
    rw [integral_const_mul, integral_div]
    have k3 : (∫ Y, (pinNo n p Y : ℝ) ^ 4 ∂iidLaw κ m) / n ^ 2 ≤ |C| * (4 * p ^ 2) := by
      rw [div_le_iff₀ (by positivity)]
      refine (fourth4 m hm).trans ?_
      calc _ ≤ |C| * (2 * (n * p)) ^ 2 := by gcongr
        _ = _ := by ring
    simp only [integral_const, probReal_univ, one_smul]
    linarith

end TwoNormal.Law
