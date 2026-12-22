module

public import Count.Mass

/-! Select the initial dyadic width on the cube-root scale, then stop
when the expected number of jumps lies between one and two. -/

open OracleCount.Dyadic
@[expose] public section
namespace OracleCount

theorem upper_scales {n : ℕ} {T : ℝ} (hT : 2 ≤ T) (hn : (n:ℝ) = T^3) :
    ∃ d J : ℕ, (2:ℝ)^d ≤ 2*T ∧ (n:ℝ)*width (d+J) ≤ 2 ∧
      ∀ j ≤ J, width (d+j) ≤ 1/2 ∧ 1 ≤ (n:ℝ)*width (d+j) ∧
        Real.sqrt ((n:ℝ)*width (d+j)) ≤ T / Real.sqrt ((2:ℝ)^j) := by
  have hT' : 0 < T := by linarith
  have hn' : 4*T ≤ (n:ℝ) := by
    rw [hn]
    nlinarith [mul_nonneg (show 0 ≤ T^2 - 4 by nlinarith) hT'.le]
  have hn₀ : 0 < (n:ℝ) := by linarith
  obtain ⟨d,hd,hd'⟩ := covering_radius (by positivity : 0 < 1/(2*T))
    ((div_le_one (by positivity)).mpr (by linarith))
  obtain ⟨k,hk,hk'⟩ := covering_radius (by positivity : 0 < 1/(n:ℝ))
    ((div_le_one hn₀).mpr (by linarith))
  have hdk : d ≤ k := by
    by_contra! h
    apply (width_anti h).not_ge
    refine hk'.trans (le_trans ?_ hd)
    rw [← mul_div_assoc, div_le_div_iff₀ hn₀ (by positivity)]
    linarith
  have hd₁ : width d ≤ 1/T := hd'.trans_eq (by field_simp)
  refine ⟨d,k-d,?_,?_,?_⟩
  · rw [width, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)] at hd
    simpa using hd
  · rw [Nat.add_sub_of_le hdk, mul_comm]
    exact (le_div_iff₀ hn₀).mp (by simpa only [← mul_div_assoc, mul_one] using hk')
  intro j hj
  refine ⟨(width_anti.antitone (Nat.le_add_right d j)).trans
    (hd₁.trans (one_div_le_one_div_of_le (by norm_num) hT)), ?_, ?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hn₀).mp (hk.trans (width_anti.antitone (by omega)))
  · rw [← Real.sqrt_sq hT'.le, ← Real.sqrt_div (sq_nonneg T)]
    apply Real.sqrt_le_sqrt
    have hw : width (d+j) = width d / (2:ℝ)^j := by
      simp only [width, pow_add, div_pow, one_pow, mul_one_div]
    rw [hw, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [hn]
    exact (mul_le_mul_of_nonneg_left hd₁ (by positivity : 0 ≤ T^3)).trans_eq (by field_simp)

end OracleCount
