module

public import TameBins.FlatStable
public import TameBins.FlatLaw
public import LineCount.Events
import Mathlib.Tactic

/-!
# The number of up-crossings for all lines at once, and conditioning on the interval

`tube_all`: one variable `W` with bounded mean controls the up-crossings over every line, with a
polynomial factor in its distance to the diagonal. `split_integral`, `split_ae`: what holds in mean,
or almost surely, for uniform samples of every size holds for the observations in the interval.
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace TameBins.FlatPiece
open OracleCount (iidLaw inside sub slice slice_meas sub_meas uniformLaw)

/-- **All lines at once.** -/
theorem tube_all : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∃ W : ∀ k, (Fin k → ℝ) → ℝ,
    (∀ k, Measurable (W k) ∧ (∀ Y, 0 ≤ W k Y) ∧ Integrable (W k) (iidLaw uniformLaw k) ∧
      ∫ Y, W k Y ∂iidLaw uniformLaw k ≤ C) ∧
    ∀ k, k ≤ n → ∀ᵐ Y ∂iidLaw uniformLaw k, ∀ c d R : ℝ, 1 ≤ R → |c| ≤ R*√n → |c+d-k| ≤ R*√n →
      (ups (line c d) Y (Ioc 0 1) : ℝ)^4 ≤ (2*R)^5 * n^2 * W k Y := by
  obtain ⟨C, hC, H⟩ := tube_moment
  refine ⟨1 + 2*C, by positivity, fun n hn => ?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hsn : 0 < √(n:ℝ) := Real.sqrt_pos.2 hn0
  have key (k : ℕ) : ∃ W : (Fin k → ℝ) → ℝ, (Measurable W ∧ (∀ Y, 0 ≤ W Y) ∧
      Integrable W (iidLaw uniformLaw k) ∧ ∫ Y, W Y ∂iidLaw uniformLaw k ≤ 1 + 2*C) ∧ (k ≤ n →
      ∀ᵐ Y ∂iidLaw uniformLaw k, ∀ c d R : ℝ, 1 ≤ R → |c| ≤ R*√n → |c+d-k| ≤ R*√n →
        (ups (line c d) Y (Ioc 0 1) : ℝ)^4 ≤ (2*R)^5 * n^2 * W Y) := by
    by_cases hk : 0 < k ∧ k ≤ n
    swap
    · refine ⟨fun _ => 1, ⟨measurable_const, fun _ => zero_le_one, integrable_const _, ?_⟩,
        fun hkn => ae_of_all _ fun Y c d R hR _ _ => ?_⟩
      · simp only [integral_const, probReal_univ, one_smul]; linarith
      · obtain rfl : k = 0 := by omega
        have := ups_le (line c d) Y (Ioc 0 1)
        rw [Nat.le_zero.1 this]; simp; positivity
    obtain ⟨hk, hkn⟩ := hk
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk
    have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hkn
    have hsk : 0 < √(k:ℝ) := Real.sqrt_pos.2 hk0
    let r (j : ℕ) : ℝ := 2^j * √n/√k
    have hr (j) : 1 ≤ r j := by
      rw [le_div_iff₀ hsk, one_mul]
      calc √(k:ℝ) ≤ √n := Real.sqrt_le_sqrt hkn'
        _ ≤ 2^j * √n := le_mul_of_one_le_left hsn.le (one_le_pow₀ one_le_two)
    have hrk (j) : r j * √k = 2^j * √n := by simp only [r]; field_simp
    choose S s1 s2 s3 s4 s5 using fun j => H k (r j) (hr j)
    have s4' (j) : ∫ Y, S j Y^4 ∂iidLaw uniformLaw k ≤ C * (2^j)^4 * n^2 := by
      refine (s4 j).trans_eq ?_
      have h1 : √(k:ℝ)^4 = (k:ℝ)^2 := by
        rw [show 4 = 2*2 by norm_num, pow_mul, Real.sq_sqrt hk0.le]
      have h2 : √(n:ℝ)^4 = (n:ℝ)^2 := by
        rw [show 4 = 2*2 by norm_num, pow_mul, Real.sq_sqrt hn0.le]
      have h3 : (r j * √k)^4 = (2^j * √n)^4 := by rw [hrk]
      rw [mul_pow, mul_pow, h1, h2] at h3
      linear_combination C * h3
    let c (j : ℕ) : ℝ := (1/2)^j / ((2^j)^4 * n^2)
    have hc (j) : 0 < c j := by positivity
    have hi (j) : Integrable (fun Y => c j * S j Y^4) (iidLaw uniformLaw k) := (s3 j).const_mul _
    refine ⟨fun Y => 1 + ∑ j ∈ Finset.range (n+1), c j * S j Y^4, ⟨?_, fun Y => ?_, ?_, ?_⟩,
      fun _ => ?_⟩
    · exact measurable_const.add (Finset.measurable_fun_sum _ fun j _ => ((s1 j).pow_const 4).const_mul _)
    · exact add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => mul_nonneg (hc j).le
        (pow_nonneg (s2 j Y) 4))
    · exact (integrable_const _).add (integrable_finsetSum _ fun j _ => hi j)
    · rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => hi j),
        integral_finsetSum _ fun j _ => hi j]
      simp only [integral_const, probReal_univ, one_smul, integral_const_mul]
      have h1 (j) : c j * ∫ Y, S j Y^4 ∂iidLaw uniformLaw k ≤ C * (1/2)^j := by
        refine (mul_le_mul_of_nonneg_left (s4' j) (hc j).le).trans_eq ?_
        simp only [c]; field_simp
      have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (n+1)) => h1 j
      rw [← Finset.mul_sum] at h2
      have h3 : ∑ j ∈ Finset.range (n+1), ((1:ℝ)/2)^j ≤ 2 := sum_geometric_two_le _
      have := mul_le_mul_of_nonneg_left h3 hC
      linarith
    filter_upwards [ae_all_iff.2 s5] with Y hY c' d R hR h1 h2
    have hsum : 0 ≤ ∑ j ∈ Finset.range (n+1), c j * S j Y^4 := Finset.sum_nonneg fun j _ =>
      mul_nonneg (hc j).le (pow_nonneg (s2 j Y) 4)
    rcases le_or_gt (n:ℝ) R with hRn | hRn
    · have h3 : (ups (line c' d) Y (Ioc 0 1) : ℝ) ≤ n := by exact_mod_cast (ups_le _ _ _).trans hkn
      have h4 : (n:ℝ)^2 ≤ (2*R)^5 := by
        calc (n:ℝ)^2 ≤ (2*R)^2 := by gcongr; linarith
          _ ≤ (2*R)^5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc (ups (line c' d) Y (Ioc 0 1) : ℝ)^4 ≤ (n:ℝ)^4 := by gcongr
        _ = (n:ℝ)^2 * n^2 * 1 := by ring
        _ ≤ (2*R)^5 * n^2 * (1 + ∑ j ∈ Finset.range (n+1), c j * S j Y^4) := by
          gcongr; linarith
    obtain ⟨j, j1, j2⟩ := exists_nat_pow_near hR one_lt_two
    have hjn : j < n := by
      have : (2:ℝ)^j < 2^n := (j1.trans_lt hRn).trans (by exact_mod_cast Nat.lt_two_pow_self)
      exact (pow_lt_pow_iff_right₀ one_lt_two).1 this
    have h3 : (ups (line c' d) Y (Ioc 0 1) : ℝ) ≤ S (j+1) Y := by
      have h4 : R*√n ≤ r (j+1) * √k := by rw [hrk]; gcongr
      exact hY (j+1) c' d (h1.trans h4) (h2.trans h4)
    have h5 : c (j+1) * S (j+1) Y^4 ≤ ∑ j ∈ Finset.range (n+1), c j * S j Y^4 :=
      Finset.single_le_sum (f := fun j => c j * S j Y^4) (fun j _ => mul_nonneg (hc j).le
        (pow_nonneg (s2 j Y) 4)) (Finset.mem_range.2 (by omega))
    have h6 : (2:ℝ)^(j+1) ≤ 2*R := by rw [pow_succ]; linarith
    calc (ups (line c' d) Y (Ioc 0 1) : ℝ)^4 ≤ S (j+1) Y^4 := by gcongr
      _ = (2^(j+1))^5 * n^2 * (c (j+1) * S (j+1) Y^4) := by
        simp only [c]
        rw [one_div, inv_pow]; field_simp
      _ ≤ (2*R)^5 * n^2 * (1 + ∑ j ∈ Finset.range (n+1), c j * S j Y^4) := by
        have := mul_nonneg (hc (j+1)).le (pow_nonneg (s2 (j+1) Y) 4)
        gcongr; linarith
  choose W h1 h2 using key
  exact ⟨W, h1, h2⟩

/-! ### Conditioning -/

variable {n : ℕ} {μ κ : Measure ℝ} {S : Set ℝ} {u w b : ℝ}

/-- A bound for the mean, given the number of observations, is a bound for the mean. -/
theorem split_integral [IsProbabilityMeasure μ] [IsProbabilityMeasure κ] (hS : MeasurableSet S)
    (hR : Restricts n μ κ S u w) {V : ∀ k, (Fin k → ℝ) → ℝ} (hV : ∀ k, Integrable (V k) (iidLaw κ k))
    (hb : ∀ k, (∫ y, V k y ∂iidLaw κ k) ≤ b) :
    Integrable (fun X : Fin n → ℝ => V _ (sub u w (inside X S) X)) (iidLaw μ n) ∧
      (∫ X : Fin n → ℝ, V _ (sub u w (inside X S) X) ∂iidLaw μ n) ≤ b := by
  let F (A : Finset (Fin n)) (X : Fin n → ℝ) := V _ (sub u w A X)
  have h1 (X : Fin n → ℝ) : V _ (sub u w (inside X S) X) = ∑ A, (slice S A).indicator (F A) X :=
    OracleCount.slice_sum S F X
  have h2 (X : Fin n → ℝ) : b = ∑ A, (slice S A).indicator (fun _ => b) X :=
    OracleCount.slice_sum S (fun _ _ => b) X
  have hS (A) : MeasurableSet (slice (n := n) S A) := slice_meas hS A
  have e (A : Finset (Fin n)) : ((iidLaw μ n).restrict (slice S A)).map (sub u w A) =
    (iidLaw μ n (slice S A)) • iidLaw κ A.card := hR A
  have hm (A : Finset (Fin n)) :
      Integrable (V A.card) (((iidLaw μ n).restrict (slice S A)).map (sub u w A)) := by
    rw [e A]
    exact (hV _).smul_measure (measure_ne_top _ _)
  have hi (A) : IntegrableOn (F A) (slice S A) (iidLaw μ n) := (hm A).comp_measurable (sub_meas u w A)
  have hv (A) : (∫ X in slice S A, F A X ∂iidLaw μ n) =
      (iidLaw μ n).real (slice S A) * ∫ y, V A.card y ∂iidLaw κ A.card := by
    have h3 := integral_map (sub_meas u w A).aemeasurable (hm A).aestronglyMeasurable
    rw [e A, integral_smul_measure] at h3
    exact h3.symm
  have hb' : b = ∫ X : Fin n → ℝ, b ∂iidLaw μ n := by simp
  simp_rw [h1]
  refine ⟨integrable_finsetSum _ fun A _ => (integrable_indicator_iff (hS A)).mpr (hi A), ?_⟩
  rw [hb', integral_congr_ae (ae_of_all _ h2)]
  rw [integral_finsetSum _ fun A _ => (integrable_indicator_iff (hS A)).mpr (hi A),
    integral_finsetSum _ fun A _ => (integrable_const b).indicator (hS A)]
  refine Finset.sum_le_sum fun A _ => ?_
  rw [integral_indicator (hS A), hv, integral_indicator (hS A), setIntegral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hb _) measureReal_nonneg

theorem split_ae [IsProbabilityMeasure μ] (hS : MeasurableSet S) (hR : Restricts n μ κ S u w)
    {p : ∀ k, (Fin k → ℝ) → Prop} (h : ∀ k, k ≤ n → ∀ᵐ y ∂iidLaw κ k, p k y) :
    ∀ᵐ X ∂iidLaw μ n, p _ (sub u w (inside X S) X) := by
  have key : ∀ A : Finset (Fin n), ∀ᵐ X ∂iidLaw μ n, X ∈ slice S A → p _ (sub u w A X) := by
    intro A
    refine (ae_restrict_iff' (slice_meas hS A)).mp ?_
    refine ae_of_ae_map (sub_meas u w A).aemeasurable ?_
    have e : ((iidLaw μ n).restrict (slice S A)).map (sub u w A) =
      (iidLaw μ n (slice S A)) • iidLaw κ A.card := hR A
    rw [e]
    exact Measure.ae_smul_measure (h _ (by simpa using A.card_le_univ)) _
  filter_upwards [ae_all_iff.mpr key] with X hX using hX _ rfl

end TameBins.FlatPiece
