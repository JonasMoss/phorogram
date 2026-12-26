module

public import RegularSecond.Spline.Bil
public import GeneralPilot.Cosine
public import Mathlib.NumberTheory.ZetaValues

/-! # Almost orthogonality of the oscillating factors

$\sum_{m\in S}|\int\psi\,\mathsf b(mt)dt|^2\le\|\psi\|^2$ for every finite set S of positive integers. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot (unitVol cosine)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Spline

variable {ψ : ℝ → ℝ}

theorem wav_hasSum (t : ℝ) :
    HasSum (fun k : ℕ => 1 / (k:ℝ) ^ 2 * cos (2 * π * k * t)) (-(2 * π ^ 2) * wav t) := by
  have h := hasSum_one_div_nat_pow_mul_cos one_ne_zero
    (x := Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  convert h using 1
  · ext k
    congr 1
    have : 2 * π * k * t = 2 * π * k * Int.fract t + ((k * ⌊t⌋ : ℤ) : ℝ) * (2 * π) := by
      push_cast; nth_rw 1 [← Int.fract_add_floor t]; ring
    rw [this, cos_add_int_mul_two_pi]
  · have h2 : _root_.bernoulli 2 = 1 / 6 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_two]; norm_num
    rw [Polynomial.bernoulli]
    simp [Finset.sum_range_succ, Polynomial.eval_monomial, h2, _root_.bernoulli_one, wav, saw]
    ring

/-- Bessel's inequality for cosines. -/
theorem bessel (hψ : MemLp ψ 2 unitVol) (F : Finset ℕ) :
    ∑ k ∈ F, (∫ x, cosine k x * ψ x ∂unitVol) ^ 2 ≤ ∫ x, ψ x ^ 2 ∂unitVol := by
  classical
  let w : ℕ → ℝ := fun k => if k ∈ F then 1 else 0
  have hw (k : ℕ) : w k ∈ Icc (0:ℝ) 1 := by simp only [w]; split_ifs <;> simp
  have h := GeneralPilot.Series.contraction (m := F.sup id) GeneralPilot.cosine_cont
    GeneralPilot.cosine_ortho hw hψ
  rw [GeneralPilot.Series.apply_eq GeneralPilot.cosine_cont hψ,
    GeneralPilot.Series.energy GeneralPilot.cosine_cont GeneralPilot.cosine_ortho,
    GeneralPilot.unitVol_int] at h
  refine le_trans (le_of_eq ?_) h
  have hs : F ⊆ Finset.range (F.sup id + 1) := fun k hk =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  rw [← Finset.sum_subset hs fun k _ hk => by simp [w, hk]]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp [w, hk, GeneralPilot.Series.coef, GeneralPilot.unitVol_int]

theorem cos_mul_int (hψ : MemLp ψ 2 unitVol) (a : ℝ) :
    Integrable (fun t => ψ t * cos (a * t)) unitVol := by
  refine (l2_int hψ).mono (hψ.aestronglyMeasurable.mul (by fun_prop)) (.of_forall fun t => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

theorem wave_hasSum (hψ : MemLp ψ 2 unitVol) (m : ℕ) :
    HasSum (fun k : ℕ => 1 / (k:ℝ) ^ 2 * ∫ t, ψ t * cos (2 * π * (k * m) * t) ∂unitVol)
      (-(2 * π ^ 2) * ∫ t, ψ t * wav (m * t) ∂unitVol) := by
  have h2 : Summable fun k : ℕ => 1 / (k:ℝ) ^ 2 := Real.summable_one_div_nat_pow.mpr one_lt_two
  have h := hasSum_integral_of_dominated_convergence (μ := unitVol)
    (F := fun (k : ℕ) t => 1 / (k:ℝ) ^ 2 * (ψ t * cos (2 * π * (k * m) * t)))
    (f := fun t => -(2 * π ^ 2) * (ψ t * wav (m * t)))
    (fun k t => 1 / (k:ℝ) ^ 2 * ‖ψ t‖)
    (fun k => ((cos_mul_int hψ _).const_mul _).aestronglyMeasurable)
    (fun k => .of_forall fun t => by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (k:ℝ) ^ 2)]
      gcongr
      exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact abs_cos_le_one _))
    (.of_forall fun t => h2.mul_right _)
    (by simp_rw [tsum_mul_right]; exact (l2_int hψ).norm.const_mul _)
    (.of_forall fun t => by
      convert (wav_hasSum (m * t)).mul_left (ψ t) using 1
      · ext k; rw [show 2 * π * (k * m) * t = 2 * π * k * (m * t) by ring]; ring
      · ring)
  simpa only [integral_const_mul] using h

/-- **Almost orthogonality.** -/
theorem wave_sum (hψ : MemLp ψ 2 unitVol) (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m) :
    ∑ m ∈ S, (∫ t, ψ t * wav (m * t) ∂unitVol) ^ 2 ≤ ∫ t, ψ t ^ 2 ∂unitVol := by
  set T : ℕ → ℝ := fun m => ∫ t, ψ t * wav (m * t) ∂unitVol
  set c : ℕ → ℕ → ℝ := fun k m => ∫ t, ψ t * cos (2 * π * (k * m) * t) ∂unitVol
  set P := ∫ t, ψ t ^ 2 ∂unitVol
  set Q := ∑ m ∈ S, T m ^ 2
  have hP : 0 ≤ P := integral_nonneg fun _ => sq_nonneg _
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : HasSum (fun k : ℕ => 1 / (k:ℝ) ^ 2 * ∑ m ∈ S, T m * c k m) (-(2 * π ^ 2) * Q) := by
    have := hasSum_sum fun m (_ : m ∈ S) => (wave_hasSum hψ m).mul_left (T m)
    convert this using 1
    · ext k; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by simp only [c]; ring
    · simp only [Q, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by simp only [T]; ring
  have h2 (k : ℕ) : |∑ m ∈ S, T m * c k m| ≤ √Q * √P ∨ k = 0 := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exact .inr hk
    left
    have h3 : ∑ m ∈ S, c k m ^ 2 ≤ P := by
      have hinj : Set.InjOn (fun m => 2 * k * m) S := fun a _ b _ hab =>
        Nat.eq_of_mul_eq_mul_left (by positivity) hab
      have := bessel hψ (S.image fun m => 2 * k * m)
      rw [Finset.sum_image hinj] at this
      refine (Finset.sum_le_sum fun m hm => ?_).trans this
      have e : ∫ x, cosine (2 * k * m) x * ψ x ∂unitVol = √2 * c k m := by
        simp only [c]
        rw [← integral_const_mul]
        congr 1; ext x
        have : 2 * k * m ≠ 0 := by have := hS m hm; positivity
        rw [cosine, ite_eq_right this]
        push_cast
        rw [show 2 * (k:ℝ) * m * π * x = 2 * π * (k * m) * x by ring]; ring
      rw [e, mul_pow, sq_sqrt (by norm_num)]
      nlinarith [sq_nonneg (c k m)]
    rw [← sqrt_mul hQ]
    refine abs_le_sqrt ((Finset.sum_mul_sq_le_sq_mul_sq S T (c k)).trans ?_)
    gcongr
  have h4 : 2 * π ^ 2 * Q ≤ π ^ 2 / 6 * (√Q * √P) := by
    have h5 := (hasSum_zeta_two).mul_right (√Q * √P)
    have h6 := h1.norm_le_of_bounded h5 fun k => ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg hQ] at h6
      exact h6
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      rcases h2 k with h | h
      · gcongr
      · simp [h]
  have h7 : √Q * √Q = Q := mul_self_sqrt hQ
  have h8 : √P * √P = P := mul_self_sqrt hP
  have hpi : 0 < π ^ 2 := by positivity
  have h9 : 12 * Q ≤ √Q * √P := by
    by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_left hc hpi]
  nlinarith [sq_nonneg (√Q - √P)]

end OracleCount.RegularSecond.Spline
