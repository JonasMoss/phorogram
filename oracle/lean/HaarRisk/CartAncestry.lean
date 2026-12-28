module
public import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! See oracle/notes/cart-ancestry.md. Contact comparison, bridge transfers and
the product test for independent scores. The range estimate, the window
construction and the simulation are outside these statements. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Ancestry

/-- Work in fractions of the parent length and divide heights by its square.
Here d is the displacement of the winner from the middle, t the displacement
of a challenger from the winner, v and w their contrast denominators.
The winner inequality is multiplied through by the denominators. -/
theorem contact {A M v w d t z Δ : ℝ}
    (hA : A ≤ 0.867) (hM : A - 0.0401 ≤ M) (hpos : 0 ≤ M)
    (hv : 0 < v) (hv1 : v ≤ 1)
    (hx : v^2 = 1 - 4*d^2) (hy : w^2 = 1 - 4*(d+t)^2)
    (hwin : z ≤ t*Δ - A*(w^2-v^2) + M*(w-v)) :
    z ≤ (Δ + 8*A*d - 4*M*d/v)*t + 1.82*t^2 := by
  have hs : w-v ≤ -(4*d*t)/v - 2*t^2 := by
    apply (mul_le_mul_iff_of_pos_right hv).mp
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hv.ne']
    nlinarith [sq_nonneg (w-v), mul_nonneg (sub_nonneg.mpr hv1) (sq_nonneg t)]
  have hc : 4*A - 2*M ≤ 1.82 := by linarith
  have he : w^2-v^2 = -8*d*t - 4*t^2 := by nlinarith
  rw [he] at hwin
  have hh : 4*M*d/v*t = -(M*(-(4*d*t)/v)) := by ring
  rw [sub_mul, hh]
  linarith [mul_le_mul_of_nonneg_left hs hpos, mul_le_mul_of_nonneg_right hc (sq_nonneg t)]

/-- If two endpoint scores are at most B, so is every score with
numerator below the chord and denominator above the corresponding chord.
The score bound is stated after multiplying by the positive denominator. -/
theorem bridge_chord {B t u v a b n d : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : u ≤ B * a) (hv : v ≤ B * b)
    (hn : n ≤ (1-t)*u + t*v) (hd : (1-t)*a + t*b ≤ d) : n ≤ B*d := by
  have h := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht')
  linarith [mul_le_mul_of_nonneg_left hv ht, mul_le_mul_of_nonneg_left hd hB]

/-- Lower bound on the noise payment when a negative score wins.
z is the signed score before multiplication by the square root of length.
w is the signal component and o is the witnessed absolute contrast. -/
theorem bridge_negative {l z w o : ℝ} (hl : 0 ≤ l) (ho : 0 ≤ o)
    (hw : 1.5*l ≤ w) (hz : z ≤ -o) :
    l*(o+1.5*l)^2 ≤ l*(z-w)^2 := by
  apply mul_le_mul_of_nonneg_left _ hl
  rw [← neg_sq (z-w)]
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- The unresolved positive case with no descendant credit. -/
theorem bridge_positive {l z w o a : ℝ} (hl : 0 ≤ l)
    (hw : w ≤ a*l/2) (hz : o ≤ z) :
    l*(max 0 (o-a*l/2))^2 ≤ l*(z-w)^2 := by
  apply mul_le_mul_of_nonneg_left _ hl
  rcases le_total (o-a*l/2) 0 with h | h
  · rw [max_eq_left h, zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact sq_nonneg _
  · rw [max_eq_right h]
    exact pow_le_pow_left₀ h (by linarith) 2

/-- Transfer the paired score pointwise. The allowance e can be taken
to be 8 times the indicator of a missed excursion. L is the density of
the Brownian law relative to the shifted law. -/
theorem bridge_pair {L x m y e : ℝ} (hL : 0 ≤ L)
    (hd : -8 ≤ x - m) (hu : x - m ≤ 8) (hs : x ≤ y + e) :
    min (0.84 * (x - m)) (1.20 * (x - m)) ≤
      L * (y - m) + (L * e + 8 * (max (0.84 - L) 0 + max (L - 1.20) 0)) := by
  have hs' := mul_le_mul_of_nonneg_left hs hL
  have hp : 0 ≤ max (0.84 - L) 0 := le_max_right _ _
  have hn : 0 ≤ max (L - 1.20) 0 := le_max_right _ _
  rcases le_total 0 (x - m) with h | h
  · apply (min_le_left _ _).trans
    have a := mul_le_mul_of_nonneg_right (le_max_left (0.84 - L) 0) h
    have b := mul_le_mul_of_nonneg_left hu hp
    linarith
  · apply (min_le_right _ _).trans
    have a := mul_le_mul_of_nonneg_right (le_max_left (L - 1.20) 0) (neg_nonneg.mpr h)
    have b := mul_le_mul_of_nonneg_left hd hn
    linarith

/-- A separate direct transfer, centered at the equal-bin cost. -/
theorem bridge_direct {L x y e : ℝ} (hL : 0 ≤ L) (hs : x ≤ y + e) :
    x - 0.1 * (x - 3)^2 ≤
      L * y + (L * e + 2.5 * (L - 1)^2 + 3 * (1 - L)) := by
  linarith [mul_le_mul_of_nonneg_left hs hL, sq_nonneg (x - 3 + 5 * (L - 1))]

open ProbabilityTheory MeasureTheory

/-- Use a tangent at t = 0.54 to bound the standard normal stop-loss
integral. The two tails use different thresholds. -/
theorem bridge_normal_tail {k a b c : ℝ} (hk : a ≤ k) (ha : 0 < a)
    (hb : b ≤ a^2/2 - 0.54^2/2) (hc : 0 ≤ c)
    (he : 1 ≤ 2.5 * c * Real.exp b) :
    (∫ t : ℝ in Set.Ioi 0,
      t * (Real.exp (-((k+t)^2 / 2)) / Real.sqrt (2*Real.pi))) ≤
        c / (a+0.54)^2 := by
  have hpi : 2.5 ≤ Real.sqrt (2*Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.pi_gt_d2]
  have hd : Real.exp (-b) / Real.sqrt (2*Real.pi) ≤ c := by
    rw [Real.exp_neg, div_le_iff₀ (by positivity), inv_le_iff_one_le_mul₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hpi (show 0 ≤ c * Real.exp b by positivity)]
  have hval : (∫ t : ℝ in Set.Ioi 0, t * Real.exp (-((a+0.54)*t))) = (1/(a+0.54))^2 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (by norm_num : (0:ℝ) < (1:ℕ) + 1) (by positivity : (0:ℝ) < (a+0.54))
    rw [Real.Gamma_nat_eq_factorial] at h
    norm_num [Real.rpow_ofNat] at h ⊢
    exact h
  have hi : IntegrableOn (fun t : ℝ => t * Real.exp (-((a+0.54)*t))) (Set.Ioi 0) :=
    .of_integral_ne_zero (by rw [hval]; positivity)
  apply le_trans _ (le_of_eq (show (∫ t : ℝ in Set.Ioi 0,
    c * (t * Real.exp (-((a+0.54)*t)))) = c / (a+0.54)^2 by
    rw [integral_const_mul, hval, div_pow, one_pow, ← mul_div_assoc, mul_one]))
  apply integral_mono_of_nonneg _ (hi.const_mul _)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    change t * _ ≤ c * (t * _)
    have he : -((k+t)^2 / 2) ≤ -b + -((a+0.54)*t) := by
      linarith [sq_nonneg (t-0.54), mul_le_mul_of_nonneg_right hk ht'.le,
        pow_le_pow_left₀ ha.le hk 2]
    rw [mul_left_comm (c:ℝ)]
    apply mul_le_mul_of_nonneg_left _ ht'.le
    have hm := Real.exp_le_exp.mpr he
    rw [Real.exp_add] at hm
    exact (div_le_div_of_nonneg_right hm (by positivity)).trans
      (by rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hd (by positivity))
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    change 0 ≤ t * _
    positivity

/-- Bound both tails by normal positive parts. The upper tail uses
the shifted normal coordinate z-σ and a factor L for the change of law. -/
theorem bridge_likelihood {σ z L k₁ k₂ : ℝ} (hs : 0 < σ)
    (hL : L = Real.exp (σ*z - σ^2/2))
    (h₁ : k₁ = (-Real.log 0.84 - σ^2/2)/σ)
    (h₂ : k₂ = (Real.log 1.20 - σ^2/2)/σ) :
    max (0.84 - L) 0 ≤ 0.84 * σ * max (-z-k₁) 0 ∧
    max (L - 1.20) 0 ≤ L * σ * max (z-σ-k₂) 0 := by
  have hpos : 0 < L := hL.symm ▸ Real.exp_pos _
  have e₁ : 0.84 * Real.exp (-(σ*(-z-k₁))) = L := by
    conv_lhs => lhs; rw [← Real.exp_log (by norm_num : (0:ℝ) < 0.84)]
    rw [← Real.exp_add, hL]
    congr 1
    linarith [(eq_div_iff hs.ne').mp h₁]
  have e₂ : L * Real.exp (-(σ*(z-σ-k₂))) = 1.20 := by
    rw [hL, ← Real.exp_add]
    conv_rhs => rw [← Real.exp_log (by norm_num : (0:ℝ) < 1.20)]
    congr 1
    linarith [(eq_div_iff hs.ne').mp h₂]
  have aux (a b t : ℝ) (ha : 0 < a) (he : a * Real.exp (-(σ*t)) = b) :
      max (a-b) 0 ≤ a*σ*max t 0 := by
    apply max_le _ (by positivity)
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(σ*t))) ha.le
    linarith [mul_le_mul_of_nonneg_left (le_max_left t 0) (mul_pos ha hs).le]
  exact ⟨aux _ _ _ (by norm_num) e₁, aux _ _ _ hpos e₂⟩

/-- Both thresholds after the changes of normal density. -/
theorem bridge_thresholds {σ : ℝ} (hs : 0 < σ) (hv : σ^2 = 3080/1024^2) :
    σ < 0.0542 ∧ 3.189 ≤ (-Real.log 0.84 - σ^2/2)/σ ∧
      3.336 ≤ (Real.log 1.20 - σ^2/2)/σ := by
  have hu : σ < 0.0542 := by nlinarith
  have hn : 0.17432 ≤ -Real.log 0.84 := by
    rw [← Real.log_inv, Real.le_log_iff_exp_le (by norm_num)]
    apply le_trans (Real.exp_bound' (by norm_num) (by norm_num) (n := 6) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hp : 0.18228 ≤ Real.log 1.20 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    apply le_trans (Real.exp_bound' (by norm_num) (by norm_num) (n := 6) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial]
  refine ⟨hu, (le_div_iff₀ hs).mpr ?_, (le_div_iff₀ hs).mpr ?_⟩ <;> linarith

/-- After reflection on each cell and the union bound. -/
theorem bridge_excursion :
    8 * (770*1024) * Real.exp (-(2*1024)) < 0.000001 := by
  have h : (10:ℝ)^13 ≤ Real.exp (2*1024) := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left h (by norm_num))
  norm_num

/-- Numerical budgets after the likelihood-tail reductions. The
excursion allowance here is weakened to one millionth. -/
theorem bridge_budgets :
    8 * 0.0542 * (0.84 * (0.00287 / 3.729^2) + 0.00178 / 3.876^2) + 0.000001 < (0.000128 : ℝ) ∧
    2.5 * (Real.exp (3080/1024^2) - 1) + 0.000001 < (0.007366 : ℝ) := by
  constructor
  · norm_num
  · have h := Real.exp_bound_div_one_sub_of_interval
      (show (0:ℝ) ≤ 3080/1024^2 by norm_num) (by norm_num)
    linarith

/-- Integrate either pointwise comparison. Here g is the target times
the likelihood ratio and r includes all error terms. -/
theorem bridge_transfer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g r : Ω → ℝ} {δ : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hr : Integrable r μ)
    (h : ∀ᵐ ω ∂μ, f ω ≤ g ω + r ω) (herr : ∫ ω, r ω ∂μ ≤ δ) :
    (∫ ω, f ω ∂μ) - δ ≤ ∫ ω, g ω ∂μ := by
  have ht := integral_mono_ae hf (hg.add hr) h
  rw [integral_add' hg hr] at ht
  linarith

/-- Normal positive-part identities, including the shift under the
likelihood. State the standard normal law by its continuous test
integrals, using the same convention for nonintegrable functions
on both sides. -/
theorem bridge_normal_parts {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L Z : Ω → ℝ} {σ : ℝ} (k₁ k₂ : ℝ)
    (hl : ∀ᵐ ω ∂μ, L ω = Real.exp (σ * Z ω - σ^2/2))
    (hz : ∀ f : ℝ → ℝ, Continuous f → (∫ ω, f (Z ω) ∂μ) =
      ∫ t : ℝ, f t * (Real.exp (-(t^2/2)) / Real.sqrt (2*Real.pi))) :
    ((∫ ω, max (-Z ω - k₁) 0 ∂μ) =
      ∫ t : ℝ in Set.Ioi 0, t * (Real.exp (-((k₁+t)^2 / 2)) / Real.sqrt (2*Real.pi))) ∧
    ((∫ ω, L ω * max (Z ω - σ - k₂) 0 ∂μ) =
      ∫ t : ℝ in Set.Ioi 0, t * (Real.exp (-((k₂+t)^2 / 2)) / Real.sqrt (2*Real.pi))) := by
  have clip (k : ℝ) :
      (∫ t : ℝ, max t 0 * (Real.exp (-((k+t)^2/2)) / Real.sqrt (2*Real.pi))) =
      ∫ t : ℝ in Set.Ioi 0, t * (Real.exp (-((k+t)^2/2)) / Real.sqrt (2*Real.pi)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi 0) (by
      intro x hx
      rw [max_eq_right (le_of_not_gt hx), zero_mul])]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [max_eq_left (le_of_lt hx)]
  constructor
  · rw [hz (fun x => max (-x-k₁) 0) (by fun_prop), ← integral_neg_eq_self,
      ← integral_add_right_eq_self _ k₁, ← clip]
    apply integral_congr_ae
    filter_upwards with t
    simp only [neg_neg, add_sub_cancel_left, neg_sq, add_comm t k₁]
  · calc
      _ = ∫ ω, Real.exp (σ * Z ω - σ^2/2) * max (Z ω - σ - k₂) 0 ∂μ := by
        apply integral_congr_ae
        filter_upwards [hl] with ω hω
        rw [hω]
      _ = _ := by
        rw [hz (fun x => Real.exp (σ*x-σ^2/2) * max (x-σ-k₂) 0) (by fun_prop),
          ← integral_add_right_eq_self _ (k₂+σ), ← clip]
        apply integral_congr_ae
        filter_upwards with t
        rw [show t + (k₂ + σ) - σ - k₂ = t by ring]
        rw [mul_comm (Real.exp _), mul_assoc, ← mul_div_assoc, ← Real.exp_add]
        ring_nf

/-- The paired part of (C), including the numerical allowance, given
the pathwise comparison with exceptional contribution e and the
lognormal likelihood formula under the shifted path law. -/
theorem bridge_pair_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y M L Z e : Ω → ℝ} {σ k₁ k₂ : ℝ}
    (hs : 0 < σ) (hv : σ^2 = 3080/1024^2)
    (h₁ : k₁ = (-Real.log 0.84 - σ^2/2)/σ)
    (h₂ : k₂ = (Real.log 1.20 - σ^2/2)/σ)
    (h : ∀ᵐ ω ∂μ, L ω = Real.exp (σ * Z ω - σ^2/2) ∧
      -8 ≤ X ω - M ω ∧ X ω - M ω ≤ 8 ∧ X ω ≤ Y ω + e ω)
    (he : (∫ ω, L ω * e ω ∂μ) ≤ 0.000001)
    (hz : ∀ f : ℝ → ℝ, Continuous f → (∫ ω, f (Z ω) ∂μ) =
      ∫ t : ℝ, f t * (Real.exp (-(t^2/2)) / Real.sqrt (2*Real.pi)))
    (ie : Integrable (fun ω => L ω * e ω) μ)
    (in₁ : Integrable (fun ω => max (-Z ω - k₁) 0) μ)
    (in₂ : Integrable (fun ω => L ω * max (Z ω - σ - k₂) 0) μ)
    (if₁ : Integrable (fun ω => min (0.84 * (X ω - M ω)) (1.20 * (X ω - M ω))) μ)
    (ig : Integrable (fun ω => L ω * (Y ω - M ω)) μ) :
    (∫ ω, min (0.84 * (X ω - M ω)) (1.20 * (X ω - M ω)) ∂μ) - 0.000128 ≤
      ∫ ω, L ω * (Y ω - M ω) ∂μ := by
  have ⟨hn, hp⟩ := bridge_normal_parts k₁ k₂ (h.mono (fun _ hw => hw.1)) hz
  have ir := ie.add (((in₁.const_mul (0.84*σ)).add (in₂.const_mul σ)).const_mul (8:ℝ))
  refine bridge_transfer if₁ ig ir ?_ ?_
  · filter_upwards [h] with ω hω
    obtain ⟨hL, hd, hu, hx⟩ := hω
    have hl : 0 ≤ L ω := by rw [hL]; positivity
    have ⟨hlo, hhi⟩ := bridge_likelihood hs hL h₁ h₂
    apply (bridge_pair hl hd hu hx).trans
    simp only [Pi.add_apply]
    linarith
  · obtain ⟨hu, hlow, hhigh⟩ := bridge_thresholds hs hv
    rw [← h₁] at hlow
    rw [← h₂] at hhigh
    rw [integral_add' ie (((in₁.const_mul (0.84*σ)).add (in₂.const_mul σ)).const_mul (8:ℝ)),
      integral_const_mul, integral_add' (in₁.const_mul _) (in₂.const_mul _),
      integral_const_mul, integral_const_mul, hn, hp]
    have hnexp : 1 ≤ 2.5 * 0.00287 * Real.exp 4.939 := by
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (Real.sum_le_exp_of_nonneg (by norm_num) 14) (by norm_num))
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hpexp : 1 ≤ 2.5 * 0.00178 * Real.exp 5.418 := by
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (Real.sum_le_exp_of_nonneg (by norm_num) 14) (by norm_num))
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hn' := mul_le_mul_of_nonneg_left
      (bridge_normal_tail hlow (by norm_num) (by norm_num) (by norm_num) hnexp)
      (show 0 ≤ 0.84*σ by positivity)
    have hp' := mul_le_mul_of_nonneg_left
      (bridge_normal_tail hhigh (by norm_num) (by norm_num) (by norm_num) hpexp) hs.le
    linarith

/-- The two likelihood moments from the same standard normal law.
Translation of the Gaussian density handles both exponential moments. -/
theorem bridge_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L Z : Ω → ℝ} {σ : ℝ}
    (hl : ∀ᵐ ω ∂μ, L ω = Real.exp (σ * Z ω - σ^2/2))
    (hz : ∀ f : ℝ → ℝ, Continuous f → (∫ ω, f (Z ω) ∂μ) =
      ∫ t : ℝ, f t * (Real.exp (-(t^2/2)) / Real.sqrt (2*Real.pi))) :
    (∫ ω, L ω ∂μ) = 1 ∧ (∫ ω, (L ω - 1)^2 ∂μ) = Real.exp (σ^2) - 1 := by
  have base := hz (fun _ => 1) (by fun_prop)
  simp only [one_mul, integral_const, probReal_univ, one_smul] at base
  have shifted (a : ℝ) : (∫ ω, Real.exp (a * Z ω - a^2/2) ∂μ) = 1 := by
    rw [hz (fun x => Real.exp (a*x-a^2/2)) (by fun_prop),
      ← integral_add_right_eq_self _ a, base]
    apply integral_congr_ae
    filter_upwards with t
    rw [← mul_div_assoc, ← Real.exp_add]
    ring_nf
  have mean : (∫ ω, L ω ∂μ) = 1 := (integral_congr_ae hl).trans (shifted σ)
  have second : (∫ ω, L ω ^ 2 ∂μ) = Real.exp (σ^2) := by
    calc
      _ = ∫ ω, Real.exp (σ^2) * Real.exp (2*σ*Z ω - (2*σ)^2/2) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hl] with ω h
        rw [h, sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]
        ring_nf
      _ = _ := by rw [integral_const_mul, shifted, mul_one]
  have il : Integrable L μ := .of_integral_ne_zero (by rw [mean]; norm_num)
  have iq : Integrable (fun ω => L ω ^ 2) μ := .of_integral_ne_zero (by rw [second]; positivity)
  refine ⟨mean, ?_⟩
  calc
    _ = ∫ ω, L ω ^ 2 + 1 - 2 * L ω ∂μ := by
      apply integral_congr_ae
      filter_upwards with ω
      ring
    _ = _ := by
      have iplus : Integrable (fun ω => L ω ^ 2 + 1) μ := iq.add (integrable_const _)
      rw [integral_sub iplus (il.const_mul (2:ℝ)),
        integral_add iq (integrable_const _), integral_const, probReal_univ, one_smul,
        integral_const_mul, mean, second]
      ring

/-- Direct part of (C) under the pathwise comparison, the first two
likelihood moments and the missed excursion bound. -/
theorem bridge_direct_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y L e : Ω → ℝ}
    (h : ∀ᵐ ω ∂μ, 0 ≤ L ω ∧ X ω ≤ Y ω + e ω)
    (he : (∫ ω, L ω * e ω ∂μ) ≤ 0.000001)
    (hl : (∫ ω, L ω ∂μ) = 1)
    (hm : (∫ ω, (L ω - 1)^2 ∂μ) = Real.exp (3080/1024^2) - 1)
    (ie : Integrable (fun ω => L ω * e ω) μ)
    (il : Integrable L μ) (im : Integrable (fun ω => (L ω - 1)^2) μ)
    (if₁ : Integrable (fun ω => X ω - 0.1 * (X ω - 3)^2) μ)
    (ig : Integrable (fun ω => L ω * Y ω) μ) :
    (∫ ω, X ω - 0.1 * (X ω - 3)^2 ∂μ) - 0.007366 ≤ ∫ ω, L ω * Y ω ∂μ := by
  have ic : Integrable (fun _ : Ω => (1:ℝ)) μ := integrable_const _
  have ir := (ie.add (im.const_mul (2.5:ℝ))).add ((ic.sub il).const_mul (3:ℝ))
  refine bridge_transfer if₁ ig ir ?_ ?_
  · filter_upwards [h] with ω hω
    exact bridge_direct hω.1 hω.2
  · rw [integral_add' (ie.add (im.const_mul (2.5:ℝ))) ((ic.sub il).const_mul (3:ℝ)),
      integral_add' ie (im.const_mul _), integral_const_mul, integral_const_mul,
      integral_sub' ic il, integral_const, probReal_univ, one_smul, hl, hm]
    linarith [bridge_budgets.2]

/-- A test at any prespecified positive null threshold. No Gaussian or
asymptotic approximation for the distribution of the sample average. -/
theorem product_test_at {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    {q c B : ℝ} (hc : 0 < c) (hq : 0 < q) (hind : iIndepFun X μ)
    (hm : ∀ i, Measurable (X i)) (hb : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ B)
    (hnull : ∀ i, ∫ ω, X i ω ∂μ ≤ q) :
    μ.real {ω | c * q ^ Fintype.card ι ≤ ∏ i, X i ω} ≤ 1/c := by
  let F := fun ω => ∏ i, X i ω
  have hF (ω) : 0 ≤ F ω := Finset.prod_nonneg fun i _ => (hb i ω).1
  have hI : Integrable F μ := by
    have hmeas : Measurable F := Finset.measurable_fun_prod _ (fun i _ => hm i)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (∏ _i : ι, B)
      (ae_of_all μ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF ω)]
    exact Finset.prod_le_prod₀ (fun i _ => (hb i ω).1) (fun i _ => (hb i ω).2)
  have hp : ∫ ω, F ω ∂μ ≤ q ^ Fintype.card ι := by
    unfold F
    rw [hind.integral_fun_prod_eq_prod_integral (fun i => (hm i).aestronglyMeasurable)]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (f := fun i => ∫ ω, X i ω ∂μ) (g := fun _ => q)
      (fun i _ => integral_nonneg fun ω => (hb i ω).1) (fun i _ => hnull i)
  have h := (mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hF) hI
    (c * q ^ Fintype.card ι)).trans hp
  apply (mul_le_mul_iff_right₀ (show 0 < c * q ^ Fintype.card ι by positivity)).mp
  exact h.trans (by field_simp; exact le_rfl)

/-- Original 0.001 test for the fixed mesh. -/
theorem product_test {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    {q : ℝ} (hq : 0 < q) (hind : iIndepFun X μ)
    (hm : ∀ i, Measurable (X i)) (hb : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 8)
    (hnull : ∀ i, ∫ ω, X i ω ∂μ ≤ q) :
    μ.real {ω | 1000 * q ^ Fintype.card ι ≤ ∏ i, X i ω} ≤ 1/1000 := by
  exact product_test_at (by norm_num) hq hind hm hb hnull

/-- Balance plus the price of stopping the parent bound the change of
slope to one child. Here z is the change divided by the sibling length. -/
theorem box_slope {p z : ℝ} (hl : 1/4 ≤ p) (hu : p ≤ 3/4)
    (hnoise : p * (1-p) * z^2 ≤ 4) : z^2 ≤ 64/3 := by
  have hm : 3/16 ≤ p * (1-p) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg z)]

/-- A positive quadratic in the scaled Poincaré comparison. -/
theorem box_quadratic (x : ℝ) :
    0 < 0.154*x^2 - 0.435*x + 0.31 := by
  linarith [sq_nonneg (308*x - 435)]

/-- Coarse boundary term in the mesh gradient estimate. -/
theorem box_boundary {s p c : ℝ} (hl : 1/8 ≤ s) (hu : s ≤ 3/7) :
    (p + c*(s-1/32))^2 ≤ (28/3)*s*p^2 + c^2*s/2 := by
  have hs : 0 < s - 3/28 := by linarith
  have hq : (s-1/32)^2 ≤ (s - 3/28)/2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  apply (mul_le_mul_iff_of_pos_left hs).mp
  have ht := mul_le_mul_of_nonneg_left hq (mul_nonneg (sq_nonneg c) (by linarith))
  linarith [sq_nonneg ((s - 3/28)*p - (3/28)*c*(s-1/32))]

/-- The numerical conversion after the product Poincaré inequality. -/
theorem box_budgets :
    4*(128/(3/7) + 2*(64/3) + 4*(64/3)*(8/3)*(3/7)*(1-(1/32)/(3/7))^3) /
        (4.6*1024*256) = (19007725/13674479616 : ℝ) ∧
    4*(4*(64/3)*(8/3)*(1/2)*(1-(1/32)/(1/2))^3)/(4.6*1024*256) = (1875/6029312 : ℝ) ∧
    (0.18:ℝ)*Real.sqrt (19007725/13674479616) + 0.0000005 < 0.00672 ∧
    (0.18:ℝ)*Real.sqrt (1875/6029312) + 0.0000005 < 0.00318 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 19007725/13674479616 by norm_num)]
  · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1875/6029312 by norm_num)]

/-- A quadratic lower bound accounting for the change of slope at zero.
X and M are the two observed scores, x and U their one-sided bounds.
The constant a bounds the mean of U from above, u denotes that mean. -/
theorem box_minorant {X M x U a u δ : ℝ}
    (hx : x ≤ X) (hm : M ≤ U) (ha : u ≤ a) (hδ : 0 < δ) :
    min (0.84*(x-a)) (1.20*(x-a)) - 1.02*(U-u)
        - 0.18/(2*δ)*((U-u)^2+δ^2) ≤ min (0.84*(X-M)) (1.20*(X-M)) := by
  have hp : 0.18*(U-u) ≤ 0.18/(2*δ)*((U-u)^2+δ^2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith [sq_nonneg (U-u-δ)]
  have hn : -0.18*(U-u) ≤ 0.18/(2*δ)*((U-u)^2+δ^2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith [sq_nonneg (U-u+δ)]
  apply le_min
  · linarith [min_le_left (0.84*(x-a)) (1.20*(x-a))]
  · linarith [min_le_right (0.84*(x-a)) (1.20*(x-a))]

/-- Conditional mean comparison on one region of the mesh variables.
The variance estimate and the one-sided certificates are inputs. -/
theorem box_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X M U : Ω → ℝ} {x a u δ : ℝ}
    (h : ∀ᵐ ω ∂μ, x ≤ X ω ∧ M ω ≤ U ω)
    (hu : (∫ ω, U ω ∂μ) = u) (ha : u ≤ a) (hδ : 0 < δ)
    (hv : (∫ ω, (U ω-u)^2 ∂μ) ≤ δ^2)
    (iu : Integrable U μ) (iv : Integrable (fun ω => (U ω-u)^2) μ)
    (if₁ : Integrable (fun ω => min (0.84*(X ω-M ω)) (1.20*(X ω-M ω))) μ) :
    min (0.84*(x-a)) (1.20*(x-a)) - 0.18*δ ≤
      ∫ ω, min (0.84*(X ω-M ω)) (1.20*(X ω-M ω)) ∂μ := by
  have ic (b : ℝ) : Integrable (fun _ : Ω => b) μ := integrable_const _
  have ie : Integrable (fun ω => U ω-u) μ := iu.sub (ic u)
  have ip : Integrable (fun ω => (U ω-u)^2 + δ^2) μ := iv.add (ic _)
  have im : Integrable (fun ω => min (0.84*(x-a)) (1.20*(x-a)) - 1.02*(U ω-u)) μ :=
    (ic _).sub (ie.const_mul _)
  have hi := integral_mono_ae (im.sub (ip.const_mul (0.18/(2*δ)))) if₁
    (h.mono (fun _ hw => box_minorant hw.1 hw.2 ha hδ))
  rw [integral_sub' im (ip.const_mul _), integral_sub (ic _) (ie.const_mul _),
    integral_const_mul, integral_const_mul, integral_sub iu (ic _), integral_add iv (ic _),
    hu] at hi
  simp only [integral_const, probReal_univ, one_smul, sub_self, mul_zero, sub_zero] at hi
  have he : 0.18/(2*δ)*((∫ ω, (U ω-u)^2 ∂μ) + δ^2) ≤ 0.18*δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  linarith

/-! See oracle/notes/cart-ancestry.md, "Why a bound for every set of vertices fails". -/

/-- The mesh floor after charging each kink at most once per tile. -/
theorem adverse_mesh {r L : ℝ} (hr : r = 127/1024) (hL : 16 ≤ L) :
    0.0139*L < 0.169^2*(L - (L/(2*r)+1)/8) := by
  rw [hr]
  norm_num
  linarith

/-- Conditional price arithmetic. The hypotheses bound the bad mass,
the expected extra charge on bottom nodes and the mesh price. -/
theorem adverse_means {e x y m f : ℝ}
    (he : e ≤ 0.000002) (hm : 0.0139*(1-e) ≤ m)
    (hx : x ≤ 0.00001 + 0.01/4 + 8*e) (hy : y ≤ 0.00001 + 0.01/4 + 8*e)
    (hf : f ≤ 1.20*(x-m)) :
    f < -0.0135 ∧ y-m < -0.0113 := by
  constructor <;> linarith

/-! See oracle/notes/cart-ancestry.md, "Integrating out unexposed cells". -/

/-- A cell polygon P has true internal vertices, two extrapolations and
slope bound K. Compare it with a convex demand b by testing W instead.
The chord hypothesis needs to hold only along segments of this polygon. -/
theorem cell_support {h K : ℝ} (hh : 0 ≤ h) {P W b : ℝ → ℝ}
    (below : ∀ t ∈ Set.Icc 0 h, P t ≤ W t)
    (slopes : ∀ t ∈ Set.Icc 0 h, P 0 - K*t ≤ P t ∧ P h - K*(h-t) ≤ P t)
    (left : ∃ t ∈ Set.Icc 0 h, P 0 = W t + K*t)
    (right : ∃ t ∈ Set.Icc 0 h, P h = W t + K*(h-t))
    (chords : ∀ t ∈ Set.Icc 0 h, ∃ u ∈ Set.Icc 0 h, ∃ v ∈ Set.Icc 0 h,
       ∃ s ∈ Set.Icc (0:ℝ) 1,
       (u = 0 ∨ P u = W u) ∧ (v = h ∨ P v = W v) ∧
       P t = (1-s)*P u + s*P v ∧ b t ≤ (1-s)*b u + s*b v) :
    (∀ t ∈ Set.Icc 0 h, b t ≤ P t) ↔
    (∀ t ∈ Set.Icc 0 h, b t ≤ W t ∧ b 0 - K*t ≤ W t ∧ b h - K*(h-t) ≤ W t) := by
  constructor
  · intro hp t ht
    have hl := hp 0 ⟨le_rfl, hh⟩
    have hr := hp h ⟨hh, le_rfl⟩
    obtain ⟨hl', hr'⟩ := slopes t ht
    exact ⟨(hp t ht).trans (below t ht), by linarith [below t ht], by linarith [below t ht]⟩
  · intro hw t ht
    obtain ⟨i, hi, hl⟩ := left
    obtain ⟨j, hj, hr⟩ := right
    obtain ⟨u, hu, v, hv, s, hs, hu', hv', hp, hb⟩ := chords t ht
    have lu : b u ≤ P u := by
      rcases hu' with rfl | he
      · linarith [(hw i hi).2.1]
      · exact (hw u hu).1.trans_eq he.symm
    have lv : b v ≤ P v := by
      rcases hv' with rfl | he
      · linarith [(hw j hj).2.2]
      · exact (hw v hv).1.trans_eq he.symm
    rw [hp]
    exact hb.trans (add_le_add (mul_le_mul_of_nonneg_left lu (sub_nonneg.mpr hs.2))
      (mul_le_mul_of_nonneg_left lv hs.1))

/-- The small slope tolerance in the bridge contact test cannot move a
supporting point beyond the indicated distance after increasing curvature. -/
theorem wedge_near {d x y p : ℝ}
    (htest : x + p*d - 1.82*d^2 - 0.00000001*|d| ≤ y)
    (hmin : y ≤ x + p*d - 1.86*d^2) : |d| ≤ 0.00000025 := by
  by_contra! hn
  have hd : 0 < |d| := by linarith
  nlinarith [sq_abs d, mul_pos hd (sub_pos.mpr hn)]

/-! See oracle/notes/cart-ancestry.md, "A finite quadrature for the remaining grid heights". -/

/-- Bound the linear term after expanding a reflection factor at a panel center. -/
theorem panel_radius {x d u r : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d)
    (ht : |d-x| ≤ 12+12/32) (hs : d*(x-1/2) < 24)
    (hu : |u| ≤ 12/32) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    |d-x+u-2*d*r| < 18 := by
  have hd' : d < 15 := by
    by_contra! hn
    have h := (abs_le.mp ht).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ x-1/2 by linarith)]
  have hsum : d+x < 18-12/32 := by
    have h := (sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2)
    nlinarith
  rw [abs_lt]
  constructor
  · linarith [(abs_le.mp hu).1, mul_le_of_le_one_right hd hr.2]
  · linarith [(abs_le.mp hu).2, mul_nonneg hd hr.1]

/-- Positive quadrature and integration agree on a polynomial value p.
Given relative error bounds at both functionals, rescale the quadrature
to obtain a lower integral with controlled loss. -/
theorem panel_lower {i q p e r : ℝ}
    (hi : 0 ≤ i) (he : 0 ≤ e) (he' : e < 1) (hr : r = (1-e)/(1+e))
    (ip : (1-e)*i ≤ p) (pi : p ≤ (1+e)*i)
    (qp : (1-e)*q ≤ p) (pq : p ≤ (1+e)*q) :
    (1-4*e)*i ≤ r*q ∧ r*q ≤ i := by
  have ht : 0 < 1+e := by linarith
  have hr' : r*(1+e) = 1-e := by rw [hr, div_mul_cancel₀ _ ht.ne']
  have he₁ : 0 < 1-e := by linarith
  have hr₀ : 0 ≤ r := by rw [hr]; exact (div_pos he₁ ht).le
  have hr₁ : 1-2*e ≤ r := by nlinarith
  have hq : r*i ≤ q := by
    apply (mul_le_mul_iff_left₀ ht).mp
    linarith [congrArg (fun a : ℝ => a*i) hr']
  constructor
  · have h : 1-4*e ≤ r*r := by nlinarith [sq_nonneg (r-1)]
    nlinarith [mul_le_mul_of_nonneg_right h hi, mul_le_mul_of_nonneg_left hq hr₀]
  · apply (mul_le_mul_iff_left₀ ht).mp
    linarith [congrArg (fun a : ℝ => a*q) hr']

/-! See oracle/notes/cart-ancestry.md, "Can the contact tolerance add vertices?". -/

/-- An approximate contact between two known vertices can clear their chord
only by a small parabola. L and R are the two support slopes in Z coordinates. -/
theorem tilt_chord {a b u x v L R β ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : L - R ≤ ε)
    (hl : x - L*a + β*a^2 ≤ u) (hr : x + R*b + β*b^2 ≤ v) :
    (a+b)*x ≤ b*u + a*v + (ε-β*(a+b))*a*b := by
  linarith [mul_le_mul_of_nonneg_left hl hb, mul_le_mul_of_nonneg_left hr ha,
    mul_le_mul_of_nonneg_right he (mul_nonneg ha hb)]

/-- The sharp squared height scale and the numerical value needed for a
gap of duration d. -/
theorem tilt_gap {d : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ 0.00000001-0.04*d) :
    (0.00000001-0.04*d)*Real.sqrt d < 0.000000000002 := by
  have hp : 0 ≤ (0.00000001-3*0.04*d)^2 * (4*0.00000001-3*0.04*d) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hu : ((0.00000001-0.04*d)*Real.sqrt d)^2 < (0.000000000002:ℝ)^2 := by
    rw [mul_pow, Real.sq_sqrt hd]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hu

/-! See oracle/notes/cart-ancestry.md, "Updating a CART comparison". -/

/-- A vertex offers its own score and both possible extrapolated scores.
Bounding them all is exactly the clipped demand at this vertex. -/
theorem join_offers {c a b d u v w x k l r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) :
    max ((u-x)/a) (max ((v-k*l-x)/b) ((w-k*r-x)/d)) ≤ c ↔
    max (u-c*a) (max (v-c*b-k*l) (w-c*d-k*r)) ≤ x := by
  simp only [max_le_iff, div_le_iff₀ ha, div_le_iff₀ hb, div_le_iff₀ hd]
  exact and_congr (by constructor <;> intro h <;> linarith)
    (and_congr (by constructor <;> intro h <;> linarith)
      (by constructor <;> intro h <;> linarith))

/-- Complete the square in the product of two entrance densities at the
intersection of lines of slopes p and q. The middle gap is x. -/
theorem join_wedge {a b x p q : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (x+p*a)^2/a + (x-q*b)^2/b =
      (p*a+q*b)^2/(a+b) + (x-(q-p)*a*b/(a+b))^2 / (a*b/(a+b)) := by
  have hab : 0 < a+b := by positivity
  field_simp
  ring

/-! See oracle/notes/cart-ancestry.md, "Pricing all coverings from single tiles". -/

/-- The paired transform pays for levels between x and m at an additional
rate of 0.36 when x is the smaller price. -/
theorem cover_layers {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) :
    min (0.84*(x-m)) (1.20*(x-m)) =
      0.84*((∫ t, (Set.Ico 0 x).indicator 1 t) - (∫ t, (Set.Ico 0 m).indicator 1 t))
        - 0.36*(∫ t, (Set.Ico x m).indicator 1 t) := by
  simp only [integral_indicator_one measurableSet_Ico, Real.volume_real_Ico,
    sub_zero, max_eq_left hx, max_eq_left hm]
  rcases le_total x m with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right (by linarith)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left (by linarith)]
    ring

/-- Given two marginal upper bounds u,s, bound the expected contribution
at a threshold. The intersection probability b needs no independence. -/
theorem cover_tail {x m b u s : ℝ}
    (hx : x ≤ u) (hm : m ≤ s) (bx : b ≤ x) (bm : b ≤ m) :
    0.84*(1-u-s) - 0.36*min u s ≤ 0.84*(1-x-m) - 0.36*b := by
  linarith [le_min (bx.trans hx) (bm.trans hm)]

/-- A mixture of conditional bounds can use a smaller overlap penalty
than the bound from the mixed tails. -/
theorem cover_overlap {ι : Type*} (I : Finset ι) {w u s : ι → ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    ∑ i ∈ I, w i * min (u i) (s i) ≤
      min (∑ i ∈ I, w i * u i) (∑ i ∈ I, w i * s i) :=
  le_min (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (min_le_left _ _) (hw i hi))
    (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (min_le_right _ _) (hw i hi))

/-! See oracle/notes/cart-ancestry.md, "A selected parent with continuous children". -/

/-- A high witnessed score forces a high price even without the children.
The score and the drift are in units of node length. -/
theorem tile_witness {z t r : ℝ} (ht : t ≤ Real.sqrt 3)
    (hr : r ≤ 1) (hz : Real.sqrt 3 + 2*Real.sqrt (1-r) ≤ z) :
    1-r ≤ (z-t)^2/4 := by
  have h : 2*Real.sqrt (1-r) ≤ z-t := by linarith
  have h' := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1-r)] at h'
  linarith

/-- The reverse certificate on a mesh winner for which both children
are at the cutoff. -/
theorem tile_reward {z t r : ℝ} (ht : t ≤ z) (hr : r ≤ 1)
    (hz : z ≤ t + 2*Real.sqrt (1-r)) :
    (z-t)^2/4 ≤ 1-r := by
  have h := pow_le_pow_left₀ (sub_nonneg.mpr ht)
    (show z-t ≤ 2*Real.sqrt (1-r) by linarith) 2
  rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1-r)] at h
  linarith

/-- In child stop units the common baseline is min(8,p²/2+2).
Only child savings above the individual threshold need to be debited. -/
theorem tile_prune {p x y : ℝ} :
    min 8 (p^2/2+2) - min 8 (p^2/2+2-x-y) ≤
      max 0 (x-max 0 (p^2/4-3)) + max 0 (y-max 0 (p^2/4-3)) := by
  rcases le_total (p^2/4-3) 0 with h | h
  · rw [max_eq_left h, sub_zero, sub_zero, min_eq_right (show p^2/2+2 ≤ 8 by linarith)]
    have hx := le_max_left (0:ℝ) x
    have hy := le_max_left (0:ℝ) y
    have hx' := le_max_right (0:ℝ) x
    have hy' := le_max_right (0:ℝ) y
    rcases min_choice (8:ℝ) (p^2/2+2-x-y) with e | e <;> rw [e] <;> linarith
  · rw [max_eq_right h, min_eq_left (show 8 ≤ p^2/2+2 by linarith)]
    have hx := le_max_left (0:ℝ) (x-(p^2/4-3))
    have hy := le_max_left (0:ℝ) (y-(p^2/4-3))
    have hx' := le_max_right (0:ℝ) (x-(p^2/4-3))
    have hy' := le_max_right (0:ℝ) (y-(p^2/4-3))
    rcases min_choice (8:ℝ) (p^2/2+2-x-y) with e | e <;> rw [e] <;> linarith

/-- The mesh credit m is available below the common baseline b.
The total continuous debit is at most u. -/
theorem tile_pair {b x y m u : ℝ} (hx : b-x ≤ u) (hy : m ≤ b-y)
    (hm : 0 ≤ m) (hu : 0 ≤ u) :
    0.84*m - 1.20*u ≤ min (0.84*(x-y)) (1.20*(x-y)) :=
  le_min (by linarith) (by linarith)

/-! See oracle/notes/cart-ancestry.md, "Short nodes at adaptive locations". -/

/-- The moving interval narrows away from its center. z is a lower
bound on relative displacement and a is the semicircle factor. -/
theorem tube_width {z a ε : ℝ} (he : 0 ≤ ε)
    (ha : a^2 ≤ 1-4*z^2) :
    a+ε ≤ (1+ε)*(1-2*z^2/(1+ε)) := by
  have h : 0 < 1+ε := by positivity
  rw [mul_sub, mul_one, mul_div_cancel₀ _ h.ne']
  nlinarith [sq_nonneg (1-a)]

/-- A polynomial lower bound for the inverse squared width. -/
theorem tube_inverse {v : ℝ} (hv : 0 ≤ v) (hu : v < 1) :
    1+2*v+3*v^2 ≤ 1/(1-v)^2 := by
  apply (le_div_iff₀ (by positivity : 0 < (1-v)^2)).mpr
  linarith [mul_nonneg (pow_nonneg hv 3) (show 0 ≤ 4-3*v by linarith)]

/-- The integrated tail estimate uses z = w(0)/w(r).
The inequality precedes multiplication by exp(-b) and the prefactor. -/
theorem tube_tail {z b u : ℝ} (hb : 1 ≤ b) (hz : 1+u ≤ z) :
    z * Real.exp (-b*(z^2-1)) ≤ Real.exp (-(2*b-1)*u) := by
  calc
    _ ≤ Real.exp (z-1) * Real.exp (-b*(z^2-1)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (z-1)]
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h : 0 ≤ 2*b-1 := by linarith
      linarith [mul_le_mul_of_nonneg_left hz h,
        mul_nonneg (show 0 ≤ b by linarith) (sq_nonneg (z-1))]

/-! See oracle/notes/cart-ancestry.md, "Charging short nodes on the signed tree". -/

/-- In units of cubed length, a positive split with both children stopped
costs at least the stated floor. m is a lower witness for the winning
absolute score z, with both scores divided by length. -/
theorem signed_positive {m z d : ℝ} (hm : 0 ≤ m) (hz : m ≤ z)
    (hd : d ≤ Real.sqrt 3) :
    1 + (max 0 (m-Real.sqrt 3))^2 ≤ 4-d^2 + (z-d)^2 := by
  have hz' := le_trans hm hz
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h : (max 0 (m-Real.sqrt 3))^2 ≤ (z-Real.sqrt 3)^2 := by
    rcases le_total (m-Real.sqrt 3) 0 with h | h
    · rw [max_eq_left h, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [max_eq_right h]
      exact pow_le_pow_left₀ h (by linarith) 2
  linarith [mul_le_mul_of_nonneg_left hd hz']

/-- On a negative switch, even the noise alone pays this floor. -/
theorem signed_negative {m z : ℝ} (hm : 0 ≤ m) (hz : m ≤ z) :
    1 + (max 0 (m-Real.sqrt 3))^2 ≤ (z+1.5)^2 := by
  have h : max 0 (m-Real.sqrt 3) ≤ z :=
    max_le (hm.trans hz) (by linarith [Real.sqrt_nonneg (3:ℝ)])
  linarith [pow_le_pow_left₀ (le_max_left _ _) h 2, hm.trans hz]

/-- Removing a common stop option and adding both child deficits.
g is the bias gain and n is the split noise. -/
theorem signed_debit {b g n x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    b - min b (b-g+n-x-y) ≤ max 0 (g-n) + x + y := by
  rcases min_choice b (b-g+n-x-y) with h | h <;> rw [h]
  · linarith [le_max_left (0:ℝ) (g-n)]
  · linarith [le_max_right (0:ℝ) (g-n)]

/-- A polynomial majorant after substituting the inverse squared width. -/
theorem signed_integrand {x : ℝ} (hx : 0 ≤ x) :
    1 / (1+x)^2 ≤ 1-2*x+3*x^2 := by
  rw [div_le_iff₀ (by positivity : 0 < (1+x)^2)]
  linarith [pow_nonneg hx 3, pow_nonneg hx 4]

/-! See oracle/notes/cart-ancestry.md, "A common radius for the winner searches". -/

/-- The right-hand winner beats a challenger t closer to the midpoint.
X,Y are their positive denominators and u,v the corresponding noise
numerators. -/
theorem radius_score {X Y u v t d : ℝ} (hx : 0 < X) (hy : X ≤ Y)
    (hg : Y^2-X^2 = (2*d-t)*t)
    (hw : (v+2*Real.sqrt 3*Y^2)/Y ≤ (u+2*Real.sqrt 3*X^2)/X) :
    Real.sqrt 3*(2*d-t)*t ≤ (Y/X)*u-v := by
  have h := (div_le_div_iff₀ (hx.trans_le hy) hx).mp hw
  rw [div_mul_eq_mul_div, le_sub_iff_add_le, le_div_iff₀ hx]
  linarith [congrArg (fun z => Real.sqrt 3*X*z) hg,
    mul_nonneg (show 0 ≤ Real.sqrt 3*X by positivity) (sq_nonneg (Y-X))]

/-- L and R are the distances to the endpoints, e is the increase in
the ratio of denominators. These are the two slope coefficients. -/
theorem radius_slopes {L R t e : ℝ} (hl : 0 < L) (hr : 0 < R)
    (ht : 0 ≤ t) (he : 0 ≤ e) (hb : L ≤ 3*R)
    (hg : L*R*(1+e)^2 = (L-t)*(R+t)) :
    0 ≤ (t+e*L)/(L+R) ∧ (t+e*L)/(L+R)*R ≤ t/2 ∧
    0 ≤ (t-e*R)/(L+R) ∧ (t-e*R)/(L+R)*L ≤ 3*t/4 := by
  have h : 2*e*L*R ≤ t*(L-R) := by
    linarith [mul_nonneg (mul_pos hl hr).le (sq_nonneg e), sq_nonneg t]
  have hp : 0 ≤ t-e*R := by
    apply nonneg_of_mul_nonneg_right _ hl
    linarith [mul_nonneg ht hr.le, mul_nonneg ht hl.le]
  refine ⟨by positivity, ?_, by positivity, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < L+R)]
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < L+R)]
    linarith [mul_le_mul_of_nonneg_left hb ht, mul_nonneg he (mul_pos hl hr).le]

end OracleCount.Cart.Ancestry
