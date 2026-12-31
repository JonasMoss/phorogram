module

public import SharpCount.Flat
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! # The gain of a walk with negative drift, after a charge for every move

Stage 1 of the lower bound for the constant c, see section 4 of `oracle/notes/constant-c.md`,
Proposition 9. The walk with steps x is kept in [0, h]: `lev` is its height and `push` is what is cut
off at the top. A 0-1 sequence j earns the steps where it is 1 and pays h/2 for each of its jumps.
Then it earns at most the sum of the pushes (`earn_le`), for every j and every path. For normal
steps with variance δ and mean -μδ the mean sum of m pushes is at most m δ μ/(exp(2μh)-1)
(`push_mean`). The walk is treated directly. There is no Brownian motion and no Itô formula. -/

open MeasureTheory ProbabilityTheory Set
@[expose] public section
noncomputable section
namespace OracleCount.SmallConstant
open SharpRisk SharpCount.Mesh

/-- The walk kept in [0, h]. -/
def lev (h : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => max 0 (min h (lev h x k + x k))

/-- What is cut off at the top in step k. -/
def push (h : ℝ) (x : ℕ → ℝ) (k : ℕ) : ℝ := max 0 (lev h x k + x k - h)

variable {h : ℝ} {x : ℕ → ℝ}

theorem lev_nonneg (h : ℝ) (x : ℕ → ℝ) : ∀ k, 0 ≤ lev h x k
  | 0 => le_rfl
  | _+1 => le_max_left _ _

theorem lev_le (hh : 0 ≤ h) (x : ℕ → ℝ) : ∀ k, lev h x k ≤ h
  | 0 => hh
  | _+1 => max_le hh (min_le_left _ _)

theorem push_nonneg (h : ℝ) (x : ℕ → ℝ) (k : ℕ) : 0 ≤ push h x k := le_max_left _ _

/-- **The gain of every 0-1 sequence**, on every path. The sequence starts at 0, and the charge at
the end is there if it ends at 1. -/
theorem earn_le {l : ℝ} (hl : 0 ≤ l) (x : ℕ → ℝ) {j : ℕ → ℝ} (h0 : j 0 = 0)
    (hj : ∀ k, j k = 0 ∨ j k = 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, j (k+1) * x k - l * (∑ k ∈ Finset.range m, |j (k+1) - j k| + j m) ≤
      ∑ k ∈ Finset.range m, push (2*l) x k := by
  suffices H : ∑ k ∈ Finset.range m, j (k+1) * x k - l * ∑ k ∈ Finset.range m, |j (k+1) - j k| ≤
      ∑ k ∈ Finset.range m, push (2*l) x k + j m * (lev (2*l) x m - l) by
    have h1 := lev_le (by linarith : 0 ≤ 2*l) x m
    rcases hj m with h2 | h2 <;> rw [h2] at H ⊢ <;> linarith
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    have h1 := lev_nonneg (2*l) x m
    have h2 := lev_le (by linarith : 0 ≤ 2*l) x m
    have h3 := push_nonneg (2*l) x m
    have h4 : lev (2*l) x m + x m ≤ lev (2*l) x (m+1) + push (2*l) x m := by
      rw [lev, push]
      rcases le_total (lev (2*l) x m + x m) (2*l) with h | h
      · rw [min_eq_right h]; linarith [le_max_right 0 (lev (2*l) x m + x m),
          le_max_left 0 (lev (2*l) x m + x m - 2*l)]
      · rw [min_eq_left h]; linarith [le_max_right 0 (2*l),
          le_max_right 0 (lev (2*l) x m + x m - 2*l)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    rcases hj m with a | a <;> rcases hj (m+1) with b | b <;> rw [a] at ih ⊢ <;> rw [b] <;>
      norm_num <;> linarith

/-! ### The mean -/

/-- The potential, times 2μ. -/
def pot (μ y : ℝ) : ℝ := Real.exp (2*μ*y) - 1 - 2*μ*y

theorem pot_nonneg (μ y : ℝ) : 0 ≤ pot μ y := by
  have := Real.add_one_le_exp (2*μ*y)
  unfold pot; linarith

/-- One step: what is pushed off is paid by the potential. -/
theorem pot_step (μ : ℝ) (hh : 0 ≤ h) (x : ℕ → ℝ) (k : ℕ) :
    pot μ (lev h x (k+1)) + 2*μ*(Real.exp (2*μ*h) - 1) * push h x k ≤
      pot μ (lev h x k + x k) := by
  rw [lev, push]
  set y := lev h x k + x k
  rcases le_total y h with h1 | h1
  · rw [min_eq_right h1, max_eq_left (by linarith : y - h ≤ 0), mul_zero, add_zero]
    rcases le_total 0 y with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2]
      have := pot_nonneg μ y
      simpa [pot] using this
  · rw [min_eq_left h1, max_eq_right hh, max_eq_right (by linarith : 0 ≤ y - h)]
    have h2 : Real.exp (2*μ*y) = Real.exp (2*μ*h) * Real.exp (2*μ*(y-h)) := by
      rw [← Real.exp_add]; ring_nf
    have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*μ*(y-h)))
      (Real.exp_pos (2*μ*h)).le
    unfold pot
    rw [h2]
    linarith

/-- The steps of a walk with variance δ and drift -μδ. -/
def drop (δ μ : ℝ) (g : ℕ → ℝ) (k : ℕ) : ℝ := √δ * g k - μ*δ

theorem lev_sig (δ μ h : ℝ) (k : ℕ) :
    Measurable[sig (Iio k)] fun g => lev h (drop δ μ g) k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have h1 : Measurable[sig (Iio (k+1))] fun g => lev h (drop δ μ g) k :=
      ih.mono (sig_mono fun l hl => mem_Iio.2 ((mem_Iio.1 hl).trans (Nat.lt_succ_self k))) le_rfl
    have h2 : Measurable[sig (Iio (k+1))] fun g : ℕ → ℝ => g k := sig_eval (mem_Iio.2 k.lt_succ_self)
    have h3 : Measurable fun p : ℝ × ℝ => max 0 (min h (p.1 + (√δ * p.2 - μ*δ))) := by fun_prop
    exact h3.comp (h1.prodMk h2)

theorem lev_meas (δ μ h : ℝ) (k : ℕ) : Measurable fun g => lev h (drop δ μ g) k :=
  (lev_sig δ μ h k).mono (sig_le _) le_rfl

theorem lev_indep (δ μ h : ℝ) (k : ℕ) :
    IndepFun (fun g => lev h (drop δ μ g) k) (fun g : ℕ → ℝ => g k) gaussLaw := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have h1 := sig_indep (S := Iio k) (T := {k}) (by simp) (lev_sig δ μ h k hs)
    (sig_eval (mem_singleton k) ht)
  have h2 := congrArg ENNReal.ofReal h1
  rwa [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ofReal_measureReal,
    ofReal_measureReal] at h2

theorem eval_law (k : ℕ) : gaussLaw.map (fun g : ℕ → ℝ => g k) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval (fun _ : ℕ => gaussianReal 0 1) k

theorem eval_int {F : ℝ → ℝ} (k : ℕ) (hF : Integrable F (gaussianReal 0 1)) :
    Integrable (fun g : ℕ → ℝ => F (g k)) gaussLaw ∧
      ∫ g, F (g k) ∂gaussLaw = ∫ z, F z ∂gaussianReal 0 1 := by
  rw [← eval_law k] at hF
  refine ⟨hF.comp_measurable (measurable_pi_apply k), ?_⟩
  conv_rhs => rw [← eval_law k]
  exact (integral_map (measurable_pi_apply k).aemeasurable hF.aestronglyMeasurable).symm

/-- The mean of the potential grows by the same amount in every step. -/
theorem pot_mean {δ μ : ℝ} (hδ : 0 < δ) (hh : 0 ≤ h) (hμ : 0 < μ) (k : ℕ) :
    Integrable (fun g => pot μ (lev h (drop δ μ g) k + drop δ μ g k) -
        pot μ (lev h (drop δ μ g) k)) gaussLaw ∧
      ∫ g, (pot μ (lev h (drop δ μ g) k + drop δ μ g k) - pot μ (lev h (drop δ μ g) k))
        ∂gaussLaw = 2*μ^2*δ := by
  let a : ℝ := 2*μ*√δ
  let F : ℝ → ℝ := fun z => Real.exp (-(2*μ^2*δ)) * Real.exp (a*z) - 1
  have e1 : Integrable (fun z : ℝ => Real.exp (a*z)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal a
  have e2 : ∫ z, Real.exp (a*z) ∂gaussianReal 0 1 = Real.exp (2*μ^2*δ) := by
    have h1 := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) a
    simp only [mgf, id] at h1
    rw [h1]
    congr 1
    simp only [a, NNReal.coe_one, zero_mul, zero_add, one_mul, mul_pow, Real.sq_sqrt hδ.le]
    ring
  have hF : Integrable F (gaussianReal 0 1) := (e1.const_mul _).sub (integrable_const _)
  have hF0 : ∫ z, F z ∂gaussianReal 0 1 = 0 := by
    simp only [F]
    rw [integral_sub (e1.const_mul _) (integrable_const _), integral_const_mul, e2, ← Real.exp_add]
    simp
  have hz : Integrable (fun z : ℝ => z) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
    exact this
  obtain ⟨i1, m1⟩ := eval_int k hF
  obtain ⟨i2, m2⟩ := eval_int k hz
  rw [hF0] at m1
  rw [integral_id_gaussianReal] at m2
  have hY : Measurable fun g => Real.exp (2*μ*lev h (drop δ μ g) k) :=
    (((lev_meas δ μ h k).const_mul _)).exp
  have iY : Integrable (fun g => Real.exp (2*μ*lev h (drop δ μ g) k)) gaussLaw :=
    Integrable.of_bound hY.aestronglyMeasurable (Real.exp (2*μ*h)) (ae_of_all _ fun g => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (lev_le hh _ k) (by positivity)))
  have hi : IndepFun (fun g => Real.exp (2*μ*lev h (drop δ μ g) k))
      (fun g : ℕ → ℝ => F (g k)) gaussLaw :=
    (lev_indep δ μ h k).comp (φ := fun y => Real.exp (2*μ*y)) (ψ := F) (by fun_prop)
      (by simp only [F]; fun_prop)
  have i3 := hi.integrable_mul iY i1
  have m3 := hi.integral_mul_eq_mul_integral iY.aestronglyMeasurable i1.aestronglyMeasurable
  rw [m1, mul_zero] at m3
  have e (g : ℕ → ℝ) : pot μ (lev h (drop δ μ g) k + drop δ μ g k) - pot μ (lev h (drop δ μ g) k) =
      Real.exp (2*μ*lev h (drop δ μ g) k) * F (g k) + (2*μ^2*δ - 2*μ*√δ * g k) := by
    have h1 : Real.exp (2*μ*(lev h (drop δ μ g) k + drop δ μ g k)) =
        Real.exp (2*μ*lev h (drop δ μ g) k) * (Real.exp (-(2*μ^2*δ)) * Real.exp (a*g k)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [drop, a]; ring
    simp only [pot, F]
    rw [h1, drop]; ring
  have i4 : Integrable (fun g : ℕ → ℝ => 2*μ^2*δ - 2*μ*√δ * g k) gaussLaw :=
    (integrable_const _).sub (i2.const_mul _)
  simp only [e]
  refine ⟨i3.add i4, ?_⟩
  have h5 := integral_add i3 i4
  simp only [Pi.mul_apply] at h5 m3
  have h6 := integral_sub (integrable_const (μ := gaussLaw) (2*μ^2*δ)) (i2.const_mul (2*μ*√δ))
  have h7 := integral_const_mul (μ := gaussLaw) (2*μ*√δ) fun g : ℕ → ℝ => g k
  rw [m2] at h7
  rw [h7] at h6
  rw [h5, m3, h6]
  simp

theorem push_meas (δ μ h : ℝ) (k : ℕ) : Measurable fun g => push h (drop δ μ g) k := by
  have := lev_meas δ μ h k
  unfold push drop
  fun_prop

/-- **The mean of the pushes.** -/
theorem push_mean {δ μ : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hμ : 0 < μ) (m : ℕ) :
    ∫⁻ g, ENNReal.ofReal (∑ k ∈ Finset.range m, push h (drop δ μ g) k) ∂gaussLaw ≤
      ENNReal.ofReal (m * δ * (μ / (Real.exp (2*μ*h) - 1))) := by
  have hD : 0 < Real.exp (2*μ*h) - 1 := by
    have := Real.add_one_lt_exp (show 2*μ*h ≠ 0 by positivity)
    have : 0 < 2*μ*h := by positivity
    linarith
  let S := fun g => ∑ k ∈ Finset.range m, (pot μ (lev h (drop δ μ g) k + drop δ μ g k) -
        pot μ (lev h (drop δ μ g) k))
  have iS : Integrable S gaussLaw := integrable_finsetSum _ fun k _ => (pot_mean hδ hh.le hμ k).1
  have mS : ∫ g, S g ∂gaussLaw = m * (2*μ^2*δ) := by
    simp only [S]
    rw [integral_finsetSum _ fun k _ => (pot_mean hδ hh.le hμ k).1]
    simp only [fun k => (pot_mean (h := h) hδ hh.le hμ k).2, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  have key (g : ℕ → ℝ) : ∑ k ∈ Finset.range m, push h (drop δ μ g) k ≤
      (2*μ*(Real.exp (2*μ*h) - 1))⁻¹ * S g := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), Finset.sum_mul]
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range m) =>
      pot_step (h := h) μ hh.le (drop δ μ g) k
    have h2 := Finset.sum_range_sub (fun k => pot μ (lev h (drop δ μ g) k)) m
    have h3 : pot μ (lev h (drop δ μ g) 0) = 0 := by simp [lev, pot]
    rw [h3, sub_zero] at h2
    have h4 := pot_nonneg μ (lev h (drop δ μ g) m)
    simp only [S, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h1 h2 ⊢
    have h5 : ∑ k ∈ Finset.range m, push h (drop δ μ g) k * (2*μ*(Real.exp (2*μ*h) - 1)) =
        ∑ k ∈ Finset.range m, 2*μ*(Real.exp (2*μ*h) - 1) * push h (drop δ μ g) k :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    linarith
  have h6 : (fun _ => (0:ℝ)) ≤ᵐ[gaussLaw] fun g => (2*μ*(Real.exp (2*μ*h) - 1))⁻¹ * S g :=
    ae_of_all _ fun g => (Finset.sum_nonneg fun k _ => push_nonneg h _ k).trans (key g)
  refine (lintegral_mono fun g => ENNReal.ofReal_le_ofReal (key g)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (iS.const_mul _) h6, integral_const_mul, mS]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp

end OracleCount.SmallConstant
