import FlatPrice.Light

/-! # Theorem 14, part 2: no logarithm is left

`power_flat`: let f ≥ m > 0 and V_p(f²) ≤ W with p > 2/3. Then there is a tree whose cost is at most a constant times
n^(-2/3). The constant depends only on K, p, m and W. The leaves with little mass give (log n)^(2/3) times a negative power
of n beyond n^(-2/3), and `log_absorb` bounds this. -/

open MeasureTheory Finset
noncomputable section
namespace OracleCount.PrunedTree.Flat
open Good (rest wild steep peak)
open SquareRisk (QDens)
open RoughRisk (Family rough RoughLE)

variable {f : ℝ → ℝ} {n : ℕ} {p W K m : ℝ}

/-- A power of the logarithm is less than a power of n. -/
theorem log_absorb {γ : ℝ} (hγ : 0 < γ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 2 ≤ n →
    Real.log n^(2/3:ℝ) * (Real.log n / (n:ℝ)^(2/3:ℝ))^γ ≤ D := by
  set e := 2/3 + γ with he
  have he0 : 0 < e := by positivity
  set ε := 2*γ/(3*e) with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨(1/ε)^e, by positivity, fun n hn => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1 := Real.log_le_rpow_div hn0.le hε0
  have h2 : Real.log n^e ≤ ((n:ℝ)^ε/ε)^e := Real.rpow_le_rpow hl.le h1 he0.le
  have h3 : ((n:ℝ)^ε/ε)^e = (n:ℝ)^(2/3*γ) * (1/ε)^e := by
    rw [div_eq_mul_one_div, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn0.le,
      show ε * e = 2/3*γ by rw [hε]; field_simp]
  rw [h3] at h2
  rw [Real.div_rpow hl.le (by positivity), ← Real.rpow_mul hn0.le, ← mul_div_assoc, ← Real.rpow_add hl,
    div_le_iff₀ (by positivity), mul_comm _ ((n:ℝ)^(2/3*γ))]
  exact h2

/-- If [0,1] has too little mass for a cut, then n is bounded. -/
theorem small_n (hn : 2 ≤ n) (hK : 1 ≤ K) (h : 1 < 2 * K * (Real.log n / n)) :
    (2 * K * (Real.log n / n))^(2/3:ℝ) ≤ 16 * K^2 * (1/n:ℝ)^(2/3:ℝ) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1 : Real.log n ≤ 2 * √n := by
    have := Real.log_le_rpow_div hn0.le (show (0:ℝ) < 1/2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at this; linarith
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn0
  have hs2 : √(n:ℝ) * √n = n := Real.mul_self_sqrt hn0.le
  have h2 : n < 2 * K * Real.log n := by
    rw [← mul_div_assoc, one_lt_div hn0] at h; exact h
  have h3 : √(n:ℝ) < 4 * K := by
    by_contra hc
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * K by linarith), mul_le_mul_of_nonneg_right (not_lt.mp hc) hs.le]
  have h4 : 1 ≤ 2 * K * Real.log n := by
    have : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  rw [show 2 * K * (Real.log n / n) = 2 * K * Real.log n * (1/n) by ring, Real.mul_rpow (by positivity) (by positivity)]
  gcongr
  calc (2 * K * Real.log n)^(2/3:ℝ) ≤ (2 * K * Real.log n)^(1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h4 (by norm_num)
    _ = 2 * K * Real.log n := Real.rpow_one _
    _ ≤ 2 * K * (2 * (4 * K)) := by gcongr; linarith
    _ = _ := by ring

/-- **The cost of the tree of part 2.** -/
theorem power_flat (hp : 2/3 < p) (hW : 0 ≤ W) (hm0 : 0 < m) (hK : 1 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f, QDens f →
    RoughLE (SquareRisk.sq f) p W → (∀ x ∈ Set.Ioc (0:ℝ) 1, m ≤ f x) → ∀ n : ℕ, 2 ≤ n →
      ∃ T, IsTree n T ∧ Massive K f n T ∧ bias f T + ∑ i ∈ T, noise f n i ≤ C * (1/n:ℝ)^(2/3:ℝ) := by
  classical
  have hγ : 0 < 3*p/2 - 1 := by linarith
  obtain ⟨D, hD0, hD⟩ := log_absorb hγ
  set V := W^(2/(3*p)) with hVd
  have hV0 : 0 ≤ V := by positivity
  have hA0 : 0 < 3*p-2 := by linarith
  have hp0 : 0 < p := by linarith
  set c := m^2/(8*K) with hcd
  have hc0 : 0 < c := by positivity
  refine ⟨V + 2 * (2*K)^(2/3:ℝ) * (2 * W * c^(1-3*p/2) * D) + 32 * K^2 * V + V^(3/2:ℝ) + 4 * (3*p/(3*p-2) * (1+V)),
    by positivity, fun f h hf hm n hn => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hs : (0:ℝ) < 1/n := by positivity
  have hV := Good.rough_power hp hf
  rw [← hVd] at hV
  set r := (1/n:ℝ)^(2/3:ℝ) with hrd
  have hr0 : 0 < r := by positivity
  have hnr : 1/(n:ℝ) ≤ r := by
    rw [hrd]; nth_rewrite 1 [← Real.rpow_one (1/(n:ℝ))]
    exact Real.rpow_le_rpow_of_exponent_ge hs ((div_le_one hn0).mpr hn1) (by norm_num)
  set μ := 2 * K * (Real.log n / n) with hμd
  have hμ : 0 < μ := by positivity
  have hT := grow_tree (μ := μ) (s := 1/(n:ℝ)) (f := f) (n := n)
  refine ⟨grow μ (1/(n:ℝ)) f n, hT, fun i hi => ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (cut_of_mem hi).2.1 hn0.le)
    rw [hμd]; field_simp
  have h1 := grow_bias h hV (show 0 < n by omega) hs hμ.le
  have h2 := grow_price (μ := μ) h (show 0 < n by omega) (le_refl (Nat.log 2 (n^2)))
  have h3 := Good.peak_integral (J := Nat.log 2 (n^2)) hp hf
  rw [← hVd] at h3
  set L := (leaves (grow μ (1/(n:ℝ)) f n)).filter fun q => mass f q < μ
  have hL : L ⊆ leaves (grow μ (1/(n:ℝ)) f n) := filter_subset _ _
  have h4 := light_sum (n := n) h hp hf hm0 hm hs hμ (R := L.erase (0,0)) (erase_subset_erase _ hL)
    fun q hq => (mem_filter.mp (mem_erase.mp hq).2).2
  have e1 : μ^(2/3:ℝ) = (2*K)^(2/3:ℝ) * Real.log n^(2/3:ℝ) * r := by
    rw [hμd, show 2 * K * (Real.log n / n) = 2 * K * Real.log n * (1/n) by ring, Real.mul_rpow (by positivity) hs.le,
      Real.mul_rpow (by positivity) hl.le]
  have e2 : (m^2 * (1/n:ℝ)^(1/3:ℝ) / (4*μ))^(1-3*p/2) =
      c^(1-3*p/2) * (Real.log n / (n:ℝ)^(2/3:ℝ))^(3*p/2-1) := by
    have e3 : m^2 * (1/n:ℝ)^(1/3:ℝ) / (4*μ) = c * (Real.log n / (n:ℝ)^(2/3:ℝ))⁻¹ := by
      have e4 : (n:ℝ) = (n:ℝ)^(1/3:ℝ) * (n:ℝ)^(2/3:ℝ) := by rw [← Real.rpow_add hn0]; norm_num
      have e5 : (1/n:ℝ)^(1/3:ℝ) = ((n:ℝ)^(1/3:ℝ))⁻¹ := by rw [one_div, Real.inv_rpow hn0.le]
      have e6 : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
      have e7 : (0:ℝ) < (n:ℝ)^(2/3:ℝ) := by positivity
      rw [e5, hμd, hcd]
      generalize (n:ℝ)^(1/3:ℝ) = a at *
      generalize (n:ℝ)^(2/3:ℝ) = b at *
      rw [e4]; field_simp; norm_num
    rw [e3, Real.mul_rpow hc0.le (by positivity), Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_sub]
  have h5 : μ^(2/3:ℝ) * ∑ q ∈ L.erase (0,0), wild f q^(1/3:ℝ) ≤ (2*K)^(2/3:ℝ) * (2 * W * c^(1-3*p/2) * D) * r := by
    rw [e2] at h4
    calc _ ≤ (2*K)^(2/3:ℝ) * Real.log n^(2/3:ℝ) * r *
          (2 * W * (c^(1-3*p/2) * (Real.log n / (n:ℝ)^(2/3:ℝ))^(3*p/2-1))) := by rw [e1]; gcongr
      _ = (2*K)^(2/3:ℝ) * (2 * W * c^(1-3*p/2) *
          (Real.log n^(2/3:ℝ) * (Real.log n / (n:ℝ)^(2/3:ℝ))^(3*p/2-1))) * r := by ring
      _ ≤ _ := by gcongr; exact hD n hn
  have h6 : μ^(2/3:ℝ) * ∑ q ∈ L, wild f q^(1/3:ℝ) ≤
      (2*K)^(2/3:ℝ) * (2 * W * c^(1-3*p/2) * D) * r + 16 * K^2 * r * V := by
    by_cases hz : (0,0) ∈ L
    · have h7 : μ^(2/3:ℝ) ≤ 16 * K^2 * r := by
        refine small_n hn hK ?_
        have := (mem_filter.mp hz).2
        rwa [mass_top h.mass] at this
      have h8 : wild f (0,0)^(1/3:ℝ) ≤ V := by
        have := leaves_rough hT hV (singleton_subset_iff.mpr (hL hz))
        rwa [sum_singleton] at this
      have h9 : 0 ≤ wild f (0,0)^(1/3:ℝ) := Real.rpow_nonneg (wild_nonneg _) _
      rw [← add_sum_erase _ _ hz, mul_add, add_comm]
      exact add_le_add h5 (by gcongr)
    · rw [erase_eq_of_notMem hz] at h5
      have : 0 ≤ 16 * K^2 * r * V := by positivity
      linarith
  calc _ ≤ (r * V + 2 * ((2*K)^(2/3:ℝ) * (2 * W * c^(1-3*p/2) * D) * r + 16 * K^2 * r * V) + r * V^(3/2:ℝ)) +
        4 * r * (3*p/(3*p-2) * (1+V)) := by
        refine add_le_add (h1.trans ?_) (h2.trans (by gcongr))
        rw [mul_assoc 2]
        gcongr
    _ = _ := by ring

/-- From a tree to the mean loss, for part 2. -/
theorem absorb_power_flat (hn : 2 ≤ n) {lam c F U C : ℝ} (hlam : 0 ≤ lam) (hU : 0 ≤ U) (hF : F ≤ 1 + U)
    (h : c ≤ C * (1/n:ℝ)^(2/3:ℝ)) :
    5 * lam * c + 5 * lam / n + 16 / n^2 * (1 + F) ≤ (5 * lam * (C + 1) + 16 * (2 + U)) * (1/n:ℝ)^(2/3:ℝ) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0:ℝ) < n := by linarith
  have hs : (0:ℝ) < 1/n := by positivity
  set r := (1/n:ℝ)^(2/3:ℝ) with hrd
  have hnr : 1/(n:ℝ) ≤ r := by
    rw [hrd]; nth_rewrite 1 [← Real.rpow_one (1/(n:ℝ))]
    exact Real.rpow_le_rpow_of_exponent_ge hs ((div_le_one hn0).mpr hn1) (by norm_num)
  have h2 : 16 / (n:ℝ)^2 ≤ 16 * (1/n) := by
    rw [mul_one_div]; gcongr; exact le_self_pow₀ hn1 (by norm_num)
  calc _ ≤ 5 * lam * (C * r) + 5 * lam * r + 16 * r * (2 + U) := by
        refine add_le_add (add_le_add (by gcongr) ?_) ?_
        · rw [div_eq_mul_one_div]; gcongr
        · calc _ ≤ 16 / (n:ℝ)^2 * (2 + U) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ ≤ _ := by gcongr; exact h2.trans (by gcongr)
    _ = _ := by ring

end OracleCount.PrunedTree.Flat
