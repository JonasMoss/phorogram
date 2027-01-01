module

public import LineCount.Window
import Mathlib.Tactic

/-! # Count errors relative to the length

For a density bounded by 2 on [0,1] and k observations, the squared count errors times k over the
length are bounded by C k^{1/3} in mean, for all intervals of length at least k^{-2/3}/2 at once.
The proof sums fourth moments over dyadic windows. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineCount
open GeneralPilot SharpRisk SharpCount
variable {φ γ : ℝ → ℝ}

theorem prim_two (hD : Dens φ γ) (hφ : ∀ x ∈ Icc (0:ℝ) 1, φ x ≤ 2) {l r : ℝ} (hl : 0 ≤ l)
    (hlr : l ≤ r) (hr : r ≤ 1) : prim φ r - prim φ l ≤ 2*(r-l) := by
  rw [prim_sub hD.cont]
  have h1 := intervalIntegral.integral_mono_on (g := fun _ => (2:ℝ)) hlr
    (hD.cont.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const
    fun x hx => hφ x ⟨hl.trans hx.1, hx.2.trans hr⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith

/-- The bound for all intervals of length at least 1/R. For R much smaller than k^{2/3} it is much less
than k^{1/3}. -/
theorem modulus_long : ∃ C : ℝ, 0 < C ∧ ∀ (φ γ : ℝ → ℝ), Dens φ γ → (∀ x ∈ Icc (0:ℝ) 1, φ x ≤ 2) →
    ∀ k : ℕ, 2 ≤ cube k → ∀ R : ℝ, 1 ≤ R → R ≤ 2*cube k^2 → ∃ Z : (Fin k → ℝ) → ℝ,
      (∀ᵐ Y ∂iidLaw (densLaw φ) k, 0 ≤ Z Y) ∧ Integrable Z (iidLaw (densLaw φ) k) ∧
      (∫ Y, Z Y ∂iidLaw (densLaw φ) k) ≤ C*√R ∧
      ∀ᵐ Y ∂iidLaw (densLaw φ) k, ∀ l r, 0 ≤ l → r ≤ 1 → 1/R ≤ r-l →
        k*massErr φ Y l r^2 ≤ Z Y*(r-l) := by
  obtain ⟨M, hM, hpair⟩ := window_pairs
  obtain ⟨M', hM', hsup⟩ := sup_stat
  refine ⟨8*M'+1+M*2^12, by positivity, fun φ γ hD hφ k hk R hR1 hR => ?_⟩
  have := hD.prob
  set T := cube k
  have hT : 0 < T := by linarith
  set σ := √R
  have hσ1 : 1 ≤ σ := Real.one_le_sqrt.mpr hR1
  have hσ : 0 < σ := by linarith
  have hσR : σ^2 = R := Real.sq_sqrt (by linarith)
  have hkT : (k:ℝ) = T^3 := (cube_pow k).symm
  have hk2 : 2 ≤ k := by
    have : (2:ℝ) ≤ k := by rw [hkT]; nlinarith [pow_le_pow_left₀ (by norm_num) hk 3]
    exact_mod_cast this
  -- the scales
  have hex : ∃ J : ℕ, R < 2^(J+3) := by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt R (show (1:ℝ) < 2 by norm_num)
    exact ⟨J, hJ.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))⟩
  classical
  let J := Nat.find hex
  have hJ1 (j : ℕ) (hj : j < J) : (2:ℝ)^(j+3) ≤ R := not_lt.mp (Nat.find_min hex hj)
  have hJ2 (j : ℕ) (hj : (2:ℝ)^(j+3) ≤ R) : j < J := by
    by_contra! h
    exact ((Nat.find_spec hex).trans_le (pow_le_pow_right₀ (by norm_num)
      (by omega : J+3 ≤ j+3))).not_ge hj
  let H (j : ℕ) : ℝ := 1/2^(j+3)
  have hH (j : ℕ) : 0 < H j := by positivity
  have hH8 (j : ℕ) : H j ≤ 1/8 := by
    simp only [H]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 3 ≤ j+3 by omega)
    linarith
  -- fourth moments
  have hK (j i : ℕ) (hi : i < 2^(j+3)) : ∃ K : (Fin k → ℝ) → ℝ, (∀ X, 0 ≤ K X) ∧
      Integrable K (iidLaw (densLaw φ) k) ∧
      (∫ X, K X ∂iidLaw (densLaw φ) k) ≤ M*(k*(4*H j)+1)^2 ∧
      ∀ᵐ X ∂iidLaw (densLaw φ) k, ∀ l r, i*H j ≤ l → l ≤ r → r ≤ min 1 ((i+2)*H j) →
        (k*massErr φ X l r)^4 ≤ K X := by
    have h1 : i*H j ≤ 1 := by
      simp only [H]
      rw [mul_one_div, div_le_one (by positivity)]
      exact_mod_cast hi.le
    have h0 : 0 ≤ i*H j := by have := hH j; positivity
    have h2 : i*H j ≤ min 1 ((i+2)*H j) := le_min h1 (by have := hH j; nlinarith)
    have h3 : prim φ (min 1 ((i+2)*H j)) - prim φ (i*H j) ≤ 4*H j :=
      (prim_two hD hφ h0 h2 (min_le_left _ _)).trans (by
        have := min_le_right 1 ((i+2)*H j); linarith)
    obtain ⟨K, -, k1, k2, k3, k4⟩ := hpair φ γ hD k hk2 _ _ h0 h2 (min_le_left _ _)
      (h3.trans (by linarith [hH8 j]))
    refine ⟨K, k1, k2, k3.trans ?_, k4⟩
    have := sub_nonneg.mpr (hD.mono h2)
    gcongr
  choose! K k1 k2 k3 k4 using hK
  obtain ⟨S, s1, s2, s3⟩ := hsup φ γ hD k
  let Q (Y : Fin k → ℝ) : ℝ := ∑ j ∈ Finset.range J, ∑ i ∈ Finset.range (2^(j+3)),
    K j i Y*(4*(4^(j+3))/k^2)
  have hQ0 (Y) : 0 ≤ Q Y := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i hi =>
    mul_nonneg (k1 j i (Finset.mem_range.mp hi) Y) (by positivity)
  have hki (j i) (hi : i ∈ Finset.range (2^(j+3))) := (k2 j i (Finset.mem_range.mp hi)).mul_const
    (4*(4^(j+3):ℝ)/k^2)
  have hQi : Integrable Q (iidLaw (densLaw φ) k) :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i hi => hki j i hi
  have hk0 : (0:ℝ) < k := by rw [hkT]; positivity
  have hQe : (∫ Y, Q Y ∂iidLaw (densLaw φ) k) ≤ M*2^12*R := by
    simp only [Q]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i hi => hki j i hi]
    have h1 (j) (hj : j ∈ Finset.range J) : (∫ Y, ∑ i ∈ Finset.range (2^(j+3)),
        K j i Y*(4*(4^(j+3))/k^2) ∂iidLaw (densLaw φ) k) ≤ 2^(j+3)*(M*2^8) := by
      rw [integral_finsetSum _ fun i hi => hki j i hi]
      refine (Finset.sum_le_sum fun i hi => ?_).trans_eq (b := ∑ i ∈ Finset.range (2^(j+3)),
        M*2^8) (by simp)
      rw [integral_mul_const]
      have h2 := k3 j i (Finset.mem_range.mp hi)
      have h3 : 1 ≤ k*(4*H j) := by
        have h4 := hJ1 j (Finset.mem_range.mp hj)
        simp only [H]
        rw [mul_one_div, mul_div_assoc', le_div_iff₀ (by positivity), hkT]
        nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg T)]
      have h5 : (k*(4*H j)+1)^2 ≤ (8*k*H j)^2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        linarith
      calc _ ≤ M*(8*k*H j)^2*(4*(4^(j+3))/k^2) := by
            gcongr; exact h2.trans (by gcongr)
        _ = M*2^8 := by
            simp only [H]
            rw [show (4:ℝ)^(j+3) = (2^(j+3))^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
            field_simp; norm_num
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_mul]
    have h6 : ∀ m, (∀ j < m, (2:ℝ)^(j+3) ≤ R) →
        ∑ j ∈ Finset.range m, (2:ℝ)^(j+3) ≤ 2*R := by
      intro m hm
      rcases Nat.eq_zero_or_pos m with rfl | h0
      · simp; positivity
      · have h7 : ∑ j ∈ Finset.range m, (2:ℝ)^(j+3) = 8*(2^m-1) := by
          simp_rw [pow_add, ← Finset.sum_mul]
          rw [geom_sum_eq (by norm_num)]; ring
        have h8 := hm (m-1) (by omega)
        rw [h7]
        have h9 : (2:ℝ)^m = 2*2^(m-1) := by
          rw [← pow_succ', Nat.sub_add_cancel h0]
        rw [pow_add] at h8
        linarith
    have h7 := h6 J hJ1
    calc _ ≤ 2*R*(M*2^8) := by gcongr
      _ ≤ _ := by nlinarith [mul_pos (by linarith : 0 < M) (by linarith : 0 < R)]
  have hS0 : ∀ᵐ Y ∂iidLaw (densLaw φ) k, 0 ≤ S Y := s3.mono fun Y hY =>
    (sq_nonneg _).trans (hY 0 0 le_rfl le_rfl zero_le_one)
  refine ⟨fun Y => 8*S Y/k + (σ + Q Y/σ), ?_, ((s1.const_mul 8).div_const _).add
    ((integrable_const σ).add (hQi.div_const σ)), ?_, ?_⟩
  · filter_upwards [hS0] with Y hY
    have := hQ0 Y; positivity
  · have e1 := integral_add (f := fun Y => 8*S Y/k) (g := fun Y => σ + Q Y/σ)
      ((s1.const_mul 8).div_const _) ((integrable_const σ).add (hQi.div_const σ))
    rw [e1, integral_add (integrable_const σ) (hQi.div_const σ), integral_div, integral_const_mul,
      integral_div, integral_const, probReal_univ, one_smul]
    have h1 : 8*(∫ Y, S Y ∂iidLaw (densLaw φ) k)/k ≤ 8*M' := by
      rw [div_le_iff₀ hk0]; linarith
    have h2 : (∫ Y, Q Y ∂iidLaw (densLaw φ) k)/σ ≤ M*2^12*σ := by
      rw [div_le_iff₀ hσ]; exact hQe.trans_eq (by rw [← hσR]; ring)
    have h3 : 8*M' ≤ 8*M'*σ := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  · have hall : ∀ᵐ X ∂iidLaw (densLaw φ) k, ∀ j i : ℕ, i < 2^(j+3) → ∀ l r, i*H j ≤ l → l ≤ r →
        r ≤ min 1 ((i+2)*H j) → (k*massErr φ X l r)^4 ≤ K j i X := by
      refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => ?_
      by_cases hi : i < 2^(j+3)
      · exact (k4 j i hi).mono fun X h _ => h
      · exact ae_of_all _ fun X h => (hi h).elim
    filter_upwards [s3, hall, hS0] with Y hY1 hY2 hS l r hl hr hlr
    have hlr0 : 0 < r-l := lt_of_lt_of_le (by positivity) hlr
    have hQ := hQ0 Y
    set ℓ := r-l
    rcases le_or_gt (1/8) ℓ with h8 | h8
    · have h1 := hY1 l r hl (by linarith) hr
      calc k*massErr φ Y l r^2 = (k*massErr φ Y l r)^2/k := by field_simp
        _ ≤ S Y/k := by gcongr
        _ ≤ 8*S Y/k*ℓ := by
          rw [mul_comm 8, mul_div_right_comm, mul_assoc]
          exact le_mul_of_one_le_right (by positivity) (by linarith)
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hlr0.le
    · obtain ⟨p, hp1, hp2⟩ := exists_nat_pow_near_of_lt_one (x := ℓ) (y := 1/2) hlr0
        (by linarith) (by norm_num) (by norm_num)
      have hp3 : 3 ≤ p := by
        by_contra! h
        have : (1/2:ℝ)^3 ≤ (1/2)^(p+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (by omega)
        norm_num at this
        linarith
      obtain ⟨j, rfl⟩ : ∃ j, p = j+3 := ⟨p-3, by omega⟩
      have hHj : (1/2:ℝ)^(j+3) = H j := by simp [H]
      rw [pow_succ, hHj] at hp1
      rw [hHj] at hp2
      have hj : j < J := hJ2 j (by
        have h1 := hlr.trans hp2
        simp only [H] at h1
        rwa [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul] at h1)
      have hHp := hH j
      set i := ⌊l/H j⌋₊
      have i1 : i*H j ≤ l := by
        have := Nat.floor_le (div_nonneg hl hHp.le)
        rwa [le_div_iff₀ hHp] at this
      have i2 : l < (i+1)*H j := by
        have := Nat.lt_floor_add_one (l/H j)
        rwa [div_lt_iff₀ hHp] at this
      have i3 : i < 2^(j+3) := by
        have h1 : (i:ℝ)*H j < 1 := by linarith
        simp only [H] at h1
        rw [mul_one_div, div_lt_one (by positivity)] at h1
        exact_mod_cast h1
      have h1 := hY2 j i i3 l r i1 (by linarith) (le_min hr (by linarith))
      have h2 : K j i Y*(4*(4^(j+3))/k^2) ≤ Q Y := by
        refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ i ∈ Finset.range (2^(j+3)),
          K j i Y*(4*(4^(j+3))/k^2)) (fun j _ => Finset.sum_nonneg fun i hi =>
            mul_nonneg (k1 j i (Finset.mem_range.mp hi) Y) (by positivity))
              (Finset.mem_range.mpr hj))
        exact Finset.single_le_sum (f := fun i => K j i Y*(4*(4^(j+3))/k^2)) (fun i hi =>
          mul_nonneg (k1 j i (Finset.mem_range.mp hi) Y) (by positivity)) (Finset.mem_range.mpr i3)
      set x := k*massErr φ Y l r^2/ℓ with hx
      have h3 : x^2 ≤ Q Y := by
        refine le_trans ?_ h2
        have h4 : x^2 = (k*massErr φ Y l r)^4*(1/ℓ^2)/k^2 := by rw [hx]; field_simp
        have h5 : 1/ℓ^2 ≤ 4*4^(j+3) := by
          rw [div_le_iff₀ (by positivity), show (4:ℝ)^(j+3) = (2^(j+3))^2 by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num]
          have h6 : 1 ≤ 2*2^(j+3)*ℓ := by
            have h7 : H j*2^(j+3) = 1 := by simp only [H]; field_simp
            have h8 : H j*(1/2)*(2*2^(j+3)) ≤ ℓ*(2*2^(j+3)) := by gcongr
            linarith
          nlinarith
        have h9 := k1 j i i3 Y
        calc x^2 = (k*massErr φ Y l r)^4*(1/ℓ^2)/k^2 := h4
          _ ≤ K j i Y*(4*4^(j+3))/k^2 := by gcongr
          _ = _ := by ring
      have h4 : x ≤ σ + Q Y/σ := by
        have h5 : x ≤ σ + x^2/σ := by
          have h6 : σ + x^2/σ - x = ((x-σ)^2 + σ*x)/σ := by field_simp; ring
          have h7 : 0 ≤ x := by positivity
          have : 0 ≤ ((x-σ)^2 + σ*x)/σ := by positivity
          linarith
        exact h5.trans (by gcongr)
      calc k*massErr φ Y l r^2 = x*ℓ := by rw [hx, div_mul_cancel₀ _ hlr0.ne']
        _ ≤ (σ + Q Y/σ)*ℓ := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hlr0.le

theorem modulus : ∃ C : ℝ, 0 < C ∧ ∀ (φ γ : ℝ → ℝ), Dens φ γ → (∀ x ∈ Icc (0:ℝ) 1, φ x ≤ 2) →
    ∀ k : ℕ, 2 ≤ cube k → ∃ Z : (Fin k → ℝ) → ℝ, (∀ᵐ Y ∂iidLaw (densLaw φ) k, 0 ≤ Z Y) ∧
      Integrable Z (iidLaw (densLaw φ) k) ∧ (∫ Y, Z Y ∂iidLaw (densLaw φ) k) ≤ C*cube k ∧
      ∀ᵐ Y ∂iidLaw (densLaw φ) k, ∀ l r, 0 ≤ l → r ≤ 1 → 1/(2*cube k^2) ≤ r-l →
        k*massErr φ Y l r^2 ≤ Z Y*(r-l) := by
  obtain ⟨C, hC, h⟩ := modulus_long
  refine ⟨C*2, by positivity, fun φ γ hD hφ k hk => ?_⟩
  obtain ⟨Z, z0, zi, ze, hZ⟩ := h φ γ hD hφ k hk (2*cube k^2) (by nlinarith) le_rfl
  refine ⟨Z, z0, zi, ze.trans ?_, hZ⟩
  have h1 : √(2*cube k^2) ≤ 2*cube k := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  nlinarith

end OracleCount.LineCount
