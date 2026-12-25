module

public import TameBins.CriticalMain
import Mathlib.Tactic

/-!
# One formula for the number and the contents of the bins, as a statement

`d x` is the distance to `0` or to the nearest pole (`Sparse.Ends.gap`), `θ = d |f'| / f`, and `ρ` is
the profile. The formula is `N k n = n ∫ f ρ_k(n d f) θ^(1/3)`, with `k = 0` for all occupied bins.
The integrand is also `n^(2/3) (f |f'|)^(1/3) λ^(1/3) ρ_k(λ)` with `λ = n d f` (`dens_eq`), so it is
at most `C n^(2/3) (f |f'|)^(1/3)` everywhere.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Total
open TameBins.Profile TameBins.Sparse.Ends

variable {ρ : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {n k : ℕ} {x : ℝ} {S : Set ℝ}

/-- `n d f`. -/
def level (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := n * (gap f x * f x)

/-- The mean number of bins with `k` observations per unit of length, for `k = 0` of all bins. -/
def dens (ρ : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (n k : ℕ) (x : ℝ) : ℝ :=
  n * (f x * ρ k (level f n x) * order f (gap f) x ^ (1 / 3 : ℝ))

/-- **The formula** `N k n = n ∫ f ρ_k(n d f) θ^(1/3)`. -/
def mean (ρ : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (n k : ℕ) : ℝ := ∫ x, dens ρ f n k x

/-- The formula is finite and positive, and it is right to first order for the number of bins and,
in total variation, for the numbers of bins with `1, 2, ...` observations. -/
def Holds (ρ : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  (∀ᶠ n in atTop, (∀ k, Integrable (dens ρ f n k)) ∧ 0 < mean ρ f n 0 ∧
    HasSum (fun k => mean ρ f n (k + 1)) (mean ρ f n 0)) ∧
  ∀ ε : ℝ, 0 < ε → Likely f D fun n c => |(c.length : ℝ) / mean ρ f n 0 - 1| ≤ ε ∧
    (∑' k, |(c.count (k + 1) : ℝ) - mean ρ f n (k + 1)|) / mean ρ f n 0 ≤ ε

/-- **One formula for all densities in the class.** A profile exists (`Profile.profile_goal`). -/
def TotalLaw : Prop := ∀ ρ, IsProfile ρ → ∀ f D, Shape f → LogShape f → IsDomain f D →
  (∃ x, deriv f x ≠ 0) → Holds ρ f D

/-! ### The integrand -/

theorem gap_nonneg (f : ℝ → ℝ) (x : ℝ) : 0 ≤ gap f x := Metric.infDist_nonneg

theorem level_nonneg (hf : Density f) (n : ℕ) (x : ℝ) : 0 ≤ level f n x :=
  mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (gap_nonneg f x) (hf.nonneg x))

theorem rate_nonneg (hf : Density f) (x : ℝ) : 0 ≤ rate f x :=
  Real.rpow_nonneg (mul_nonneg (hf.nonneg x) (abs_nonneg _)) _

theorem order_nonneg (hf : Density f) (x : ℝ) : 0 ≤ order f (gap f) x :=
  div_nonneg (mul_nonneg (gap_nonneg f x) (abs_nonneg _)) (hf.nonneg x)

/-- `n f θ^(1/3) = n^(2/3) (f |f'|)^(1/3) (n d f)^(1/3)`. -/
theorem base_eq (hf : Density f) (n : ℕ) (x : ℝ) : n * (f x * order f (gap f) x ^ (1 / 3 : ℝ)) =
    (n : ℝ) ^ (2 / 3 : ℝ) * rate f x * level f n x ^ (1 / 3 : ℝ) := by
  have h0 := hf.nonneg x
  have h1 := gap_nonneg f x
  have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have cube : ∀ y : ℝ, 0 ≤ y → (y ^ (1 / 3 : ℝ)) ^ 3 = y := fun y hy => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  have h3 : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = n ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2, ← Real.rpow_natCast]; norm_num
  refine (pow_left_inj₀ (mul_nonneg h2 (mul_nonneg h0 (Real.rpow_nonneg (order_nonneg hf x) _)))
    (mul_nonneg (mul_nonneg (by positivity) (rate_nonneg hf x))
      (Real.rpow_nonneg (level_nonneg hf n x) _)) three_ne_zero).1 ?_
  simp only [mul_pow]
  rw [cube _ (order_nonneg hf x), cube _ (level_nonneg hf n x), h3, rate,
    cube _ (mul_nonneg h0 (abs_nonneg _)), order, level]
  rcases h0.eq_or_lt with h4 | h4
  · rw [← h4]; simp
  · field_simp

theorem dens_eq (hf : Density f) (n k : ℕ) (x : ℝ) : dens ρ f n k x =
    (n : ℝ) ^ (2 / 3 : ℝ) * rate f x * (level f n x ^ (1 / 3 : ℝ) * ρ k (level f n x)) := by
  rw [← mul_assoc, ← base_eq hf, dens]; ring

theorem dens_nonneg (hρ : IsProfile ρ) (hf : Density f) (n k : ℕ) (x : ℝ) :
    0 ≤ dens ρ f n k x := by
  rw [dens_eq hf]
  have h1 := rate_nonneg hf x
  rcases (level_nonneg hf n x).eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by norm_num)]; simp
  · have := (hρ.mem k _ h).1
    positivity

theorem dens_sum (hρ : IsProfile ρ) (hf : Density f) (n : ℕ) (x : ℝ) :
    HasSum (fun k => dens ρ f n (k + 1) x) (dens ρ f n 0 x) := by
  simp only [dens_eq hf]
  rcases (level_nonneg hf n x).eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by norm_num)]; simp
  · exact ((hρ.sum _ h).mul_left _).mul_left _

theorem dens_le (hρ : IsProfile ρ) (hf : Density f) (n k : ℕ) (x : ℝ) :
    dens ρ f n k x ≤ dens ρ f n 0 x := by
  rcases k with - | k
  · exact le_rfl
  · exact le_hasSum (dens_sum hρ hf n x) k fun j _ => dens_nonneg hρ hf n (j + 1) x

/-- The integrand is at most `n f θ^(1/3)`. -/
theorem dens_le_mass (hρ : IsProfile ρ) (hf : Density f) (n k : ℕ) (x : ℝ) :
    dens ρ f n k x ≤ n * (f x * order f (gap f) x ^ (1 / 3 : ℝ)) := by
  rw [base_eq hf, dens_eq hf]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (rate_nonneg hf x))
  rcases (level_nonneg hf n x).eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by norm_num)]; simp
  · exact mul_le_of_le_one_right (by positivity) (hρ.mem k _ h).2

/-- **The integrand is at most a multiple of `n^(2/3) (f |f'|)^(1/3)`.** -/
theorem exists_dens_le (hρ : IsProfile ρ) : ∃ C : ℝ, 0 < C ∧ (∀ k, ∀ lam : ℝ, 0 < lam →
    ρ k lam ≤ C * lam ^ (-(1 / 3) : ℝ)) ∧ ∀ f, Density f → ∀ (n k : ℕ) (x : ℝ),
      dens ρ f n k x ≤ C * ((n : ℝ) ^ (2 / 3 : ℝ) * rate f x) := by
  obtain ⟨C, hC⟩ := hρ.large
  have h0 : ∀ k, ∀ lam : ℝ, 0 < lam → ρ k lam ≤ (|C| + 1) * lam ^ (-(1 / 3) : ℝ) :=
    fun k lam h => ((Laws.le_all hρ k h).trans (hC lam h)).trans
      (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity))
  refine ⟨|C| + 1, by positivity, h0, fun f hf n k x => ?_⟩
  rw [dens_eq hf, mul_comm (|C| + 1)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (rate_nonneg hf x))
  rcases (level_nonneg hf n x).eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by norm_num)]; simp; positivity
  · refine (mul_le_mul_of_nonneg_left (h0 k _ h) (by positivity)).trans (le_of_eq ?_)
    rw [mul_left_comm, ← Real.rpow_add h]; norm_num

/-! ### Measurability and integrals -/

theorem measurable_level (hf : Density f) (n : ℕ) : Measurable (level f n) :=
  ((Metric.continuous_infDist_pt _).measurable.mul hf.meas).const_mul _

theorem measurable_rate (hf : Density f) : Measurable (rate f) :=
  (hf.meas.mul (measurable_deriv f).abs).pow_const _

theorem measurable_dens (hρ : IsProfile ρ) (hf : Density f) (n k : ℕ) :
    Measurable (dens ρ f n k) := by
  classical
  have h1 : Measurable ((Ioi (0 : ℝ)).piecewise (ρ k) fun _ => 0) :=
    (hρ.cont k).measurable_piecewise continuousOn_const measurableSet_Ioi
  have h2 : dens ρ f n k = fun x => (n : ℝ) ^ (2 / 3 : ℝ) * rate f x *
      (level f n x ^ (1 / 3 : ℝ) * (Ioi (0 : ℝ)).piecewise (ρ k) (fun _ => 0) (level f n x)) := by
    funext x
    rw [dens_eq hf]
    rcases (level_nonneg hf n x).eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by norm_num)]; simp
    · rw [piecewise_eq_of_mem _ _ _ h]
  rw [h2]
  have h3 := measurable_level hf n
  exact ((measurable_rate hf).const_mul _).mul ((h3.pow_const _).mul (h1.comp h3))

theorem integrable_dens (hρ : IsProfile ρ) (hf : Density f) (h : Integrable (dens ρ f n 0))
    (k : ℕ) : Integrable (dens ρ f n k) :=
  h.mono' (measurable_dens hρ hf n k).aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_of_nonneg (dens_nonneg hρ hf n k x)]; exact dens_le hρ hf n k x)

theorem mean_nonneg (hρ : IsProfile ρ) (hf : Density f) (n k : ℕ) : 0 ≤ mean ρ f n k :=
  integral_nonneg (dens_nonneg hρ hf n k)

theorem mean_sum (hρ : IsProfile ρ) (hf : Density f) (h : Integrable (dens ρ f n 0)) :
    HasSum (fun k => mean ρ f n (k + 1)) (mean ρ f n 0) := by
  refine hasSum_integral_of_dominated_convergence (fun k => dens ρ f n (k + 1))
    (fun k => (measurable_dens hρ hf n _).aestronglyMeasurable) (fun k => .of_forall fun x => ?_)
    (.of_forall fun x => (dens_sum hρ hf n x).summable) ?_ (.of_forall fun x => dens_sum hρ hf n x)
  · exact (Real.norm_of_nonneg (dens_nonneg hρ hf n _ x)).le
  · exact h.congr (.of_forall fun x => (dens_sum hρ hf n x).tsum_eq.symm)

/-- Where `(f |f'|)^(1/3)` is integrable the formula gives `O(n^(2/3))` bins. -/
theorem mild_mean (hρ : IsProfile ρ) (hf : Density f) (hS : IntegrableOn (rate f) S) :
    (∀ n k, IntegrableOn (dens ρ f n k) S) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ n k : ℕ,
      ∫ x in S, dens ρ f n k x ≤ C * (n : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨C, hC, -, h⟩ := exists_dens_le hρ
  have h1 : ∀ n k, IntegrableOn (dens ρ f n k) S := fun n k =>
    ((hS.const_mul _).const_mul C).mono' (measurable_dens hρ hf n k).aestronglyMeasurable
      (.of_forall fun x => by
        rw [Real.norm_of_nonneg (dens_nonneg hρ hf n k x)]; exact h f hf n k x)
  refine ⟨h1, C * ∫ x in S, rate f x,
    mul_nonneg hC.le (integral_nonneg fun x => rate_nonneg hf x), fun n k => ?_⟩
  refine (integral_mono (h1 n k) ((hS.const_mul _).const_mul C) (h f hf n k)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_const_mul]; ring

end TameBins.Total
