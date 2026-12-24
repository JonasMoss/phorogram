module

public import FrequencyRule.Choice
public import FrequencyRule.Score

/-! # The errors of the comparison are small in mean

One random variable S with bounded mean controls the errors for all candidates at once. For the
candidate m the errors are at most C (θ S + m/(θ n^{1/3})), for every θ in (0,1]. As the mean of the
selected m is o(n^{1/3}), they do not matter. No split into the values of m is needed. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FrequencyRule
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ} {n m : ℕ}

theorem freq_pos (j : ℕ) : 1 ≤ 2^j := Nat.one_le_two_pow

/-- All quantities in terms of b = (n^{1/3}/m)^{1/4}. -/
theorem scale_facts (hn : 1 ≤ n) (hm : 1 ≤ m) (h : (m:ℝ) ≤ cbrt n) :
    ∃ b : ℝ, 1 ≤ b ∧ ratio n m = b ^ 4 ∧ maxBin n m = b / cbrt n ∧ (m:ℝ) = cbrt n / b ^ 4 := by
  have hT := zero_lt_one.trans_le (cbrt_ge_one hn)
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have h1 : 1 ≤ ratio n m := (one_le_div hm0).mpr h
  have h2 : ratio n m = (ratio n m ^ (1/4:ℝ)) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  refine ⟨ratio n m ^ (1/4:ℝ), Real.one_le_rpow h1 (by norm_num), h2, rfl, ?_⟩
  rw [← h2, ratio]; field_simp

/-- The roots of m/n^{1/3} over the candidates have a bounded sum. -/
theorem weight_sum (hn : 1 ≤ n) :
    ∑ j : Fin (cosLevels n), √(((2^(j:ℕ) : ℕ):ℝ) / cbrt n) ≤ 4 := by
  have hT := zero_lt_one.trans_le (cbrt_ge_one hn)
  have h1 : ((2^top n : ℕ):ℝ) ≤ cbrt n := top_le hn
  set r := √(1/2:ℝ)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr : r ≤ 3/4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h2 (j : ℕ) (hj : j ∈ Finset.range (top n + 1)) :
      √(((2^j : ℕ):ℝ) / cbrt n) ≤ r ^ (top n - j) := by
    have hj' : j ≤ top n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine Real.sqrt_le_iff.mpr ⟨pow_nonneg hr0 _, ?_⟩
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num), div_le_iff₀ hT]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (by positivity))
    push_cast
    rw [← Nat.sub_add_cancel hj', pow_add, Nat.add_sub_cancel, ← mul_assoc, ← mul_pow]
    norm_num
  change ∑ j : Fin (top n + 1), √(((2^(j:ℕ) : ℕ):ℝ) / cbrt n) ≤ 4
  rw [Fin.sum_univ_eq_sum_range fun j => √(((2^j : ℕ):ℝ) / cbrt n)]
  refine (Finset.sum_le_sum h2).trans ?_
  rw [show ∑ j ∈ Finset.range (top n + 1), r ^ (top n - j) =
    ∑ j ∈ Finset.range (top n + 1), r ^ j from Finset.sum_range_reflect (fun k => r ^ k) (top n + 1)]
  have h3 := geom_sum_mul r (top n + 1)
  have h4 := pow_nonneg hr0 (top n + 1)
  have h5 : 0 ≤ ∑ i ∈ Finset.range (top n + 1), r ^ i := by positivity
  nlinarith

private theorem term_one {b v θ : ℝ} (hb : 1 ≤ b) (hv : 0 ≤ v) (hθ : 0 < θ) :
    v / b ^ 7 ≤ θ * (1/b^2 * (1 + v^2)) + 1/b^4/θ := by
  have hb0 : 0 < b := by linarith
  have h1 : 0 ≤ (θ * v / b^5 - 1/b^2) ^ 2 / θ := by positivity
  have h2 : (θ * v / b^5 - 1/b^2) ^ 2 / θ = θ * (v^2 / b^10) - 2 * (v / b^7) + 1/b^4/θ := by
    field_simp; ring
  have h3 : v^2 / b^10 ≤ 1/b^2 * (1 + v^2) := by
    rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div₀ (by positivity) (by linarith) (by positivity)
      (pow_le_pow_right₀ hb (by norm_num))
  have h4 := mul_le_mul_of_nonneg_left h3 hθ.le
  have h5 : 0 ≤ v / b^7 := by positivity
  rw [h2] at h1
  linarith

private theorem term_two {b v u θ : ℝ} (hb : 1 ≤ b) (_ : 0 ≤ v) (hu : u ^ 2 = b * v)
    (hθ : 0 < θ) (hu0 : 0 ≤ u) : u / b ^ 4 ≤ θ * (1/b^2 * (1 + v^2)) + 1/b^4/θ := by
  have hb0 : 0 < b := by linarith
  have h1 : 0 ≤ (θ * u - 1) ^ 2 / θ / b^4 := by positivity
  have h2 : (θ * u - 1) ^ 2 / θ / b^4 = θ * (u^2 / b^4) - 2 * (u / b^4) + 1/b^4/θ := by
    field_simp; ring
  have h3 : u^2 / b^4 ≤ 1/b^2 * (1 + v^2) := by
    rw [hu, div_mul_eq_mul_div, one_mul, show b * v / b^4 = v / b^3 by field_simp]
    exact div_le_div₀ (by positivity) (by nlinarith [sq_nonneg (v-1)]) (by positivity)
      (pow_le_pow_right₀ hb (by norm_num))
  have h4 := mul_le_mul_of_nonneg_left h3 hθ.le
  have h5 : 0 ≤ u / b^4 := by positivity
  rw [h2] at h1
  linarith

/-- **One bound for the errors of all candidates.** -/
theorem exists_errors (h : H1Density f) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    ∃ S : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ S X) ∧ Integrable S (sampleLaw f n) ∧
      ∫ X, S X ∂sampleLaw f n ≤ C ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ j : Fin (cosLevels n), ∃ (D : ℝ → ℝ) (V : ℝ),
        ErrBound f X (maxBin n (2^(j:ℕ))) D ∧ MemLp D 2 unitVol ∧
        ∫ x in (0:ℝ)..1, D x ^ 2 ≤ V ∧ ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
          cbrt n ^ 2 * lowErr f X (2^(j:ℕ)) (maxBin n (2^(j:ℕ))) V ≤
            C * (θ * S X + ((2^(j:ℕ) : ℕ):ℝ) / cbrt n / θ) +
              2 * (cbrt n ^ 2 * sqDist (linPilot (cosKer (2^(j:ℕ))) X) f) ∧
          cbrt n ^ 2 * ((2 * ∫ x in (0:ℝ)..1, |deriv f x| * D x) / ratio n (2^(j:ℕ))) ≤
            C * (θ * S X + ((2^(j:ℕ) : ℕ):ℝ) / cbrt n / θ) := by
  have hp := sampleLaw_prob h
  obtain ⟨C, hC, H⟩ := exists_window h
  set G := ∫ x in (0:ℝ)..1, deriv f x ^ 2
  have hG : 0 ≤ G := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  refine ⟨4 * (1 + C) + 16 * Real.pi^2 * (1 + G), by positivity, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hT := zero_lt_one.trans_le (cbrt_ge_one hn1)
  have hcube := cbrt_cube n
  have hm (j : Fin (cosLevels n)) := freq_pos (j:ℕ)
  have hj (j : Fin (cosLevels n)) := freq_le hn1 j
  choose b hb1 hbr hbw hbm using fun j => scale_facts hn1 (hm j) (hj j)
  choose V D hVD using fun j : Fin (cosLevels n) => H n hn (maxBin n (2^(j:ℕ)))
    (inv_le_maxBin hn1 (hm j) (hj j)) (maxBin_le_one hn1 (hm j) (hj j))
  have hb0 (j) : 0 < b j := zero_lt_one.trans_le (hb1 j)
  let v (j : Fin (cosLevels n)) (X : Fin n → ℝ) : ℝ := cbrt n ^ 4 / b j * V j X
  have hv0 (j X) : 0 ≤ v j X :=
    mul_nonneg (div_nonneg (by positivity) (hb0 j).le) ((hVD j).V_nonneg X)
  have hz (j : Fin (cosLevels n)) : ((2^(j:ℕ) : ℕ):ℝ) / cbrt n = 1 / b j ^ 4 := by
    rw [hbm j]; have := hb0 j; field_simp
  have hw (j : Fin (cosLevels n)) : 1 / b j ^ 2 = √(((2^(j:ℕ) : ℕ):ℝ) / cbrt n) := by
    rw [hz, eq_comm, Real.sqrt_eq_iff_mul_self_eq (by have := hb0 j; positivity)
      (by have := hb0 j; positivity)]
    have := hb0 j; field_simp
  have hvi (j) : Integrable (fun X => 1 / b j ^ 2 * (1 + v j X ^ 2)) (sampleLaw f n) := by
    refine ((integrable_const _).add ?_).const_mul _
    simp only [v, mul_pow]
    exact (hVD j).int.const_mul _
  have hve (j) : ∫ X, 1 / b j ^ 2 * (1 + v j X ^ 2) ∂sampleLaw f n ≤ 1 / b j ^ 2 * (1 + C) := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hi : Integrable (fun X => v j X ^ 2) (sampleLaw f n) := by
      simp only [v, mul_pow]; exact (hVD j).int.const_mul _
    rw [integral_add (integrable_const _) hi]
    simp only [v, mul_pow, integral_const, probReal_univ, one_smul]
    rw [integral_const_mul]
    refine add_le_add_right ((mul_le_mul_of_nonneg_left (hVD j).mean (by positivity)).trans_eq ?_) 1
    rw [hbw j, hcube]
    have := hb0 j; field_simp
  refine ⟨fun X => ∑ j, 1 / b j ^ 2 * (1 + v j X ^ 2), fun X => Finset.sum_nonneg fun j _ => by
    positivity, integrable_finsetSum _ fun j _ => hvi j, ?_, ?_⟩
  · rw [integral_finsetSum _ fun j _ => hvi j]
    refine (Finset.sum_le_sum fun j _ => hve j).trans ?_
    rw [← Finset.sum_mul, Finset.sum_congr rfl fun j _ => hw j]
    have := mul_le_mul_of_nonneg_right (weight_sum hn1) (by positivity : 0 ≤ 1 + C)
    have : 0 ≤ 16 * Real.pi^2 * (1 + G) := by positivity
    linarith
  filter_upwards [ae_all_iff.mpr fun j => (hVD j).near] with X hX j
  refine ⟨D j X, V j X, hX j, (hVD j).memLp X, (hVD j).sq_le X, fun θ hθ hθ1 => ?_⟩
  set S := ∑ j, 1 / b j ^ 2 * (1 + v j X ^ 2)
  have hS : 1 / b j ^ 2 * (1 + v j X ^ 2) ≤ S :=
    Finset.single_le_sum (f := fun j => 1 / b j ^ 2 * (1 + v j X ^ 2))
      (fun i _ => by positivity) (Finset.mem_univ j)
  have hS' := mul_le_mul_of_nonneg_left hS hθ.le
  have hbj := hb0 j
  have hVj := (hVD j).V_nonneg X
  have t1 := term_one (hb1 j) (hv0 j X) hθ
  rw [hz j]
  set E := θ * S + 1 / b j ^ 4 / θ
  have hzE : 1 / b j ^ 4 ≤ E := by
    have h1 : 1 / b j ^ 4 ≤ 1 / b j ^ 4 / θ := (le_div_iff₀ hθ).mpr
      (mul_le_of_le_one_right (by positivity) hθ1)
    have h2 : 0 ≤ θ * S := mul_nonneg hθ.le ((by positivity : (0:ℝ) ≤ _).trans hS)
    linarith
  have hE0 : 0 ≤ E := (by positivity : (0:ℝ) ≤ 1 / b j ^ 4).trans hzE
  have t2 : v j X / b j ^ 7 ≤ E := t1.trans (by simp only [E]; linarith)
  constructor
  · have e1 : cbrt n ^ 2 * lowErr f X (2^(j:ℕ)) (maxBin n (2^(j:ℕ))) (V j X) =
        16 * Real.pi^2 * (v j X / b j ^ 7 + G * (1 / b j ^ 4)) +
          2 * (cbrt n ^ 2 * sqDist (linPilot (cosKer (2^(j:ℕ))) X) f) := by
      rw [lowErr, hbw j, hbm j]
      simp only [v, G]
      field_simp
      ring
    rw [e1]
    refine add_le_add_left ?_ _
    have t3 := mul_le_mul_of_nonneg_left hzE hG
    have t4 : v j X / b j ^ 7 + G * (1 / b j ^ 4) ≤ (1 + G) * E := by linarith
    have t5 := mul_le_mul_of_nonneg_left t4 (by positivity : 0 ≤ 16 * Real.pi^2)
    have t6 : 0 ≤ 4 * (1 + C) * E := by positivity
    linarith
  · have hu : (cbrt n ^ 2 * √(V j X)) ^ 2 = b j * v j X := by
      rw [mul_pow, Real.sq_sqrt hVj]; simp only [v]; field_simp
    have t3 := term_two (hb1 j) (hv0 j X) hu hθ (by positivity)
    have t4 : cbrt n ^ 2 * √(V j X) / b j ^ 4 ≤ E := t3.trans (by simp only [E]; linarith)
    rw [hbr j]
    have t5 : cbrt n ^ 2 * ((2 * ∫ x in (0:ℝ)..1, |deriv f x| * D j X x) / b j ^ 4) ≤
        C * (cbrt n ^ 2 * √(V j X) / b j ^ 4) := by
      have := div_le_div_of_nonneg_right ((hVD j).slope_le X) (by positivity : 0 ≤ b j ^ 4)
      refine (mul_le_mul_of_nonneg_left this (sq_nonneg _)).trans_eq ?_
      ring
    have t6 := mul_le_mul_of_nonneg_left t4 hC.le
    have t7 : 0 ≤ (4 + 3 * C + 16 * Real.pi^2 * (1 + G)) * E := by positivity
    linarith

end OracleCount.FrequencyRule
