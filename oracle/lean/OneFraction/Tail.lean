import OneFraction.Couple
import Penalised.FastExtreme
import Mathlib.Tactic

/-! # The tail of a binomial number is thinner than that of a normal variable, up to a factor -/
open MeasureTheory ProbabilityTheory Set Filter Real
noncomputable section
namespace OracleCount.OneFraction
open TwoNormal

local notation "γ" => gaussianReal 0 1

theorem bin_exp {q c t : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hc' : c ≤ 1) (ht : |t| ≤ c) (N : ℕ) :
    binMean q N (fun a => exp (t*((a:ℝ) - N*q))) ≤ exp ((1+c)/2*t^2*(N*(q*(1-q)))) := by
  have hc : 0 ≤ c := (abs_nonneg t).trans ht
  have one : (1-q)*exp (-(t*q)) + q*exp (t*(1-q)) ≤ exp ((1+c)/2*t^2*(q*(1-q))) := by
    have k (s : ℝ) (h : |s| ≤ |t|) : exp s ≤ 1 + s + (1+c)*s^2/2 := by
      have := Penalised.Extreme.exp_cost (c := c) ((le_abs_self s).trans (h.trans ht)) hc hc'
      linarith
    have a := k (-(t*q)) (by rw [abs_neg, abs_mul, abs_of_nonneg h0]; exact mul_le_of_le_one_right (abs_nonneg _) h1)
    have b := k (t*(1-q)) (by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h1)]; exact mul_le_of_le_one_right (abs_nonneg _) (by linarith))
    have a' := mul_le_mul_of_nonneg_left a (sub_nonneg.2 h1)
    have b' := mul_le_mul_of_nonneg_left b h0
    have e := add_one_le_exp ((1+c)/2*t^2*(q*(1-q)))
    nlinarith
  induction N with
  | zero => simp [binMean]
  | succ N ih =>
    have e1 : (fun a : ℕ => exp (t*((a:ℝ) - (N+1:ℕ)*q))) = fun a : ℕ => exp (-(t*q)) • exp (t*((a:ℝ)-N*q)) := by
      funext a; rw [smul_eq_mul, ← exp_add]; congr 1; push_cast; ring
    have e2 : (fun a : ℕ => exp (t*(((a+1:ℕ):ℝ) - (N+1:ℕ)*q))) =
        fun a : ℕ => exp (t*(1-q)) • exp (t*((a:ℝ)-N*q)) := by
      funext a; rw [smul_eq_mul, ← exp_add]; congr 1; push_cast; ring
    rw [binMean_succ, e2, e1, binMean_smul, binMean_smul]
    simp only [smul_eq_mul]
    calc _ = ((1-q)*exp (-(t*q)) + q*exp (t*(1-q)))*binMean q N (fun a => exp (t*((a:ℝ) - N*q))) := by ring
      _ ≤ exp ((1+c)/2*t^2*(q*(1-q)))*exp ((1+c)/2*t^2*(N*(q*(1-q)))) := by
        refine mul_le_mul one ih ?_ (exp_pos _).le
        rw [← binMean_const (E := ℝ) q N 0]
        exact binMean_mono h0 h1 N fun a _ => (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; push_cast; ring

/-- Bernstein's bound. -/
theorem bin_tail {q c w : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hc' : c ≤ 1) {N : ℕ} (hV : 0 < N*(q*(1-q)))
    (hw : 0 ≤ w) (hwc : w ≤ c*(N*(q*(1-q)))) :
    binMean q N (fun a => if w ≤ |(a:ℝ) - N*q| then (1:ℝ) else 0) ≤
      2*exp (-((1-c)*w^2/(2*(N*(q*(1-q)))))) := by
  set V := N*(q*(1-q))
  set t := w/V
  have t0 : 0 ≤ t := by positivity
  have t1 : t ≤ c := by rw [div_le_iff₀ hV]; exact hwc
  have a := bin_exp h0 h1 hc' (by rwa [abs_of_nonneg t0]) N
  have b := bin_exp h0 h1 hc' (t := -t) (by rwa [abs_neg, abs_of_nonneg t0]) N
  have k := binMean_mono h0 h1 N (f := fun a => if w ≤ |(a:ℝ) - N*q| then (1:ℝ) else 0)
    (g := fun a => exp (-(t*w)) • (exp (t*((a:ℝ) - N*q)) + exp (-t*((a:ℝ) - N*q)))) fun a _ => by
      rw [smul_eq_mul, mul_add, ← exp_add, ← exp_add]
      split_ifs with h
      · rcases le_abs.1 h with h | h
        · have := one_le_exp (show 0 ≤ -(t*w) + t*((a:ℝ) - N*q) by nlinarith)
          linarith [exp_pos (-(t*w) + -t*((a:ℝ) - N*q))]
        · have := one_le_exp (show 0 ≤ -(t*w) + -t*((a:ℝ) - N*q) by nlinarith)
          linarith [exp_pos (-(t*w) + t*((a:ℝ) - N*q))]
      · positivity
  refine k.trans ?_
  rw [binMean_smul, binMean_add, smul_eq_mul]
  rw [neg_sq] at b
  have e : exp (-(t*w))*exp ((1+c)/2*t^2*V) = exp (-((1-c)*w^2/(2*V))) := by
    rw [← exp_add]; congr 1; simp only [t]; field_simp; ring
  rw [← e]
  nlinarith [exp_pos (-(t*w))]

theorem normal_tail : ∃ p : ℝ, 0 < p ∧ ∀ s : ℝ, 0 ≤ s → p * exp (-((√s+1)^2)/2) ≤ (γ).real {z | s < z^2} := by
  refine ⟨(√(2*π))⁻¹, by positivity, fun s hs => ?_⟩
  have h : ∫ x in Ioo (√s) (√s+1), (√(2*π))⁻¹ * exp (-((√s+1)^2)/2) ≤
      ∫ x in Ioo (√s) (√s+1), gaussianPDFReal 0 1 x := by
    refine setIntegral_mono_on (integrableOn_const (measure_Ioo_lt_top.ne))
      (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Ioo fun x hx => ?_
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    have := sqrt_nonneg s
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    nlinarith [hx.1, hx.2]
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith)] at h
  have h2 : ∫ x in Ioo (√s) (√s+1), gaussianPDFReal 0 1 x = (γ).real (Ioo (√s) (√s+1)) := by
    rw [Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal]
    exact integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _
  rw [h2] at h
  refine le_trans (le_of_eq ?_) (h.trans (measureReal_mono fun z hz => ?_))
  · rw [smul_eq_mul]; ring
  · exact (sqrt_lt' (lt_of_le_of_lt (sqrt_nonneg s) hz.1)).1 hz.1

/-- From some A on, the bound of `bin_tail` is below the normal tail. -/
theorem tail_order {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : ∃ A : ℝ, 0 < A ∧ ∀ s ≥ A,
    2*exp (-((1-δ/2)*(s/(1-δ))/2)) ≤ (γ).real {z | s < z^2} := by
  obtain ⟨p, hp, h⟩ := normal_tail
  let L := |log (2/p)|
  have L0 : 0 ≤ L := abs_nonneg _
  let r₀ := 4/δ*(3/2+L)
  have r1 : 1 ≤ r₀ := by
    have : 1 ≤ 4/δ := by rw [le_div_iff₀ h0]; linarith
    change 1 ≤ 4/δ*(3/2+L); nlinarith
  refine ⟨r₀^2, by positivity, fun s hs => (?_ : _ ≤ _).trans (h s ((sq_nonneg _).trans hs))⟩
  have s0 : 0 ≤ s := (sq_nonneg _).trans hs
  set r := √s
  have hr : r₀ ≤ r := le_sqrt_of_sq_le hs
  have e : r^2 = s := sq_sqrt s0
  have k1 : (1+δ/2)*s ≤ (1-δ/2)*(s/(1-δ)) := by
    rw [mul_div_assoc', le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg s0 (sq_nonneg δ)]
  have k2 : 3/2+L ≤ δ/4*r := by
    have := mul_le_mul_of_nonneg_left hr (show 0 ≤ δ/4 by positivity)
    refine le_trans (le_of_eq ?_) this
    simp only [r₀]; field_simp
  have k3 : r + 1/2 + L ≤ δ/4*r^2 := by nlinarith
  have k4 (x : ℝ) : 2*exp x = p*exp (log (2/p) + x) := by
    rw [exp_add, exp_log (by positivity)]; field_simp
  rw [k4]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hp.le
  have := le_abs_self (log (2/p))
  change log (2/p) ≤ L at this
  nlinarith
end OracleCount.OneFraction
