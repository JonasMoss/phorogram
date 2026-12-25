module

public import RegularSecond.Sharp.PerBump
public import RegularSecond.Sharp.Local
public import RegularSecond.Shared.BestLoss

/-! # The rate of the gain

For sample size n = m ^ 12 the bumps K ≤ j < 2K with K ≈ m are used. -/

open MeasureTheory Set Filter Real
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
namespace Layout
variable (L : Layout)

/-- What the gain needs from the masses, widths and places. -/
structure Growth (c₀ γ δ : ℝ) : Prop where
  c_pos : 0 < c₀
  γ_pos : 0 < γ
  γ_lt : γ < 1
  δ_pos : 0 < δ
  gap : ∀ i j, i < j → (L.e i : ℝ) + (j:ℝ) ^ δ ≤ L.e j
  noise : ∀ j : ℕ, c₀ * ((j:ℝ) + 1) ^ (-1 + γ) ≤ L.p j / √(L.w j)
  w_ge : ∀ j : ℕ, ((j:ℝ) + 1)⁻¹ ≤ L.w j
  p_ge : ∀ j : ℕ, c₀ * (((j:ℝ) + 1) ^ 2)⁻¹ ≤ L.p j

/-- Everything for one sample size. -/
theorem gain_at {c₀ γ δ : ℝ} (H : L.Growth c₀ γ δ) {n K g : ℕ} {m h a c₁ C : ℝ}
    {𝒢 : Set (ℝ × ℝ)} (h𝒢 : ∀ t, 0 ≤ t → (h / (1 + t * h), a / (1 + t * h)) ∈ 𝒢)
    (hnm : (n:ℝ) = m ^ 12) (hm : 200 ≤ m) (hK1 : m ≤ K) (hK2 : (K:ℝ) ≤ 2 * m)
    (hg : (g:ℝ) ≤ m ^ δ) (hr : (1/2 : ℝ) ^ g * m ^ 35 ≤ 1)
    (hp : ∀ j, K ≤ j → L.p j ≤ 1/2) (hc : 0 < c₁) (hC : 0 < C)
    (hh1 : c₁ * (m ^ 4)⁻¹ ≤ h) (hh2 : h ≤ C * (m ^ 4)⁻¹) (hm1 : 1 / c₁ ≤ m) (hm2 : C ≤ m)
    (hm3 : 1 / c₀ ≤ m) (hε : risk L.f n h a ≤ bestRisk 𝒢 L.f n + 1 / n) :
    c₀ / (4800 * √C) * (m ^ γ * (m ^ 10)⁻¹) - (7200 * C ^ 3 + 2) * (m ^ 11)⁻¹ ≤
      gain 𝒢 L.f n := by
  have m0 : 0 < m := by linarith
  have hKpos : 0 < K := by exact_mod_cast m0.trans_le hK1
  have hn0 : (0:ℝ) < n := by rw [hnm]; positivity
  have hn2 : 2 ≤ n := by
    have : (2:ℝ) ≤ n := by
      rw [hnm]
      calc (2:ℝ) ≤ m := by linarith
        _ = m ^ 1 := (pow_one m).symm
        _ ≤ m ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact_mod_cast this
  have c0 := H.c_pos
  have hh : 0 < h := lt_of_lt_of_le (by positivity) hh1
  -- size of h
  have hl : (m ^ 5)⁻¹ ≤ h := by
    refine le_trans ?_ hh1
    have : m⁻¹ ≤ c₁ := by rw [inv_le_comm₀ m0 hc, ← one_div]; exact hm1
    calc (m ^ 5)⁻¹ = m⁻¹ * (m ^ 4)⁻¹ := by rw [pow_succ', mul_inv]
      _ ≤ _ := by gcongr
  have hu : h ≤ (m ^ 3)⁻¹ := by
    refine hh2.trans ?_
    calc C * (m ^ 4)⁻¹ ≤ m * (m ^ 4)⁻¹ := by gcongr
      _ = _ := by field_simp
  have hinv : 1 / h ≤ m ^ 5 := by rw [one_div]; exact inv_le_of_inv_le₀ (by positivity) hl
  have h1 : h ≤ 1 := hu.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  -- the tiny number
  set r : ℝ := (1/2) ^ g with hrd
  have r0 : 0 < r := by positivity
  have hgap : ∀ i j, K ≤ j → i < j → L.e i + g ≤ L.e j := fun i j hj hij => by
    have h2 : m ^ δ ≤ (j:ℝ) ^ δ := by
      refine rpow_le_rpow m0.le (hK1.trans (by exact_mod_cast hj)) H.δ_pos.le
    have : (L.e i : ℝ) + g ≤ L.e j := by linarith [H.gap i j hij]
    exact_mod_cast this
  have hKr : (K:ℝ) * r ≤ m ^ 2 * r := by
    gcongr; nlinarith
  have hsm : m ^ 2 * r ≤ 1 := by
    have : m ^ 2 ≤ m ^ 35 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have flex := L.flexible hKpos (hKr.trans hsm) hgap hh h1 a
  have main := flex.gain_ge L.density (by omega : 0 < n) h𝒢 hε
  refine le_trans ?_ main
  -- the errors
  have hP : 48 * (K:ℝ) ^ 2 * r ≤ m ^ 3 * r := by
    have : 48 * (K:ℝ) ^ 2 ≤ m ^ 3 := by
      calc 48 * (K:ℝ) ^ 2 ≤ 48 * (2 * m) ^ 2 := by gcongr
        _ = 192 * m ^ 2 := by ring
        _ ≤ m * m ^ 2 := by gcongr; linarith
        _ = _ := by ring
    gcongr
  set P := 48 * (K:ℝ) ^ 2 * r
  have hP0 : 0 ≤ P := by positivity
  have err : 2 * P / h + K * r + 1 / n + (Finset.Ico K (2 * K)).card * (3 / h) * (n * P) ≤
      2 * (m ^ 11)⁻¹ := by
    have hr2 : r ≤ (m ^ 35)⁻¹ := by
      rw [le_inv_comm₀ r0 (by positivity), ← one_div, le_div_iff₀ r0]; linarith
    have q1 : 2 * P / h ≤ m ^ 9 * r := by
      calc 2 * P / h = 2 * P * (1 / h) := by ring
        _ ≤ 2 * (m ^ 3 * r) * m ^ 5 := by gcongr
        _ = 2 * (m ^ 8 * r) := by ring
        _ ≤ m * (m ^ 8 * r) := by gcongr; linarith
        _ = _ := by ring
    have q2 : (Finset.Ico K (2 * K)).card * (3 / h) * (n * P) ≤ m ^ 23 * r := by
      have : ((Finset.Ico K (2 * K)).card : ℝ) = K := by
        rw [Nat.card_Ico, show 2 * K - K = K by omega]
      rw [this, hnm]
      calc (K:ℝ) * (3 / h) * (m ^ 12 * P) = K * (3 * (1 / h)) * (m ^ 12 * P) := by ring
        _ ≤ (2 * m) * (3 * m ^ 5) * (m ^ 12 * (m ^ 3 * r)) := by gcongr
        _ = 6 * (m ^ 21 * r) := by ring
        _ ≤ m ^ 2 * (m ^ 21 * r) := by gcongr; nlinarith
        _ = _ := by ring
    have mono (k : ℕ) (hk : k ≤ 23) : m ^ k * r ≤ m ^ 23 * r := by
      gcongr; linarith
    have q3 : m ^ 23 * r ≤ (m ^ 12)⁻¹ := by
      calc m ^ 23 * r ≤ m ^ 23 * (m ^ 35)⁻¹ := by gcongr
        _ = _ := by field_simp
    have q4 : 4 * (m ^ 12)⁻¹ ≤ 2 * (m ^ 11)⁻¹ := by
      rw [show m ^ 12 = m * m ^ 11 by ring, mul_inv, ← mul_assoc]
      have : 4 * m⁻¹ ≤ 2 := by rw [← div_eq_mul_inv, div_le_iff₀ m0]; linarith
      gcongr
    have q5 : 1 / (n:ℝ) = (m ^ 12)⁻¹ := by rw [hnm, one_div]
    rw [q5]
    linarith [mono 9 (by norm_num), mono 2 (by norm_num)]
  -- the bumps
  have each : ∀ j ∈ Finset.Ico K (2 * K),
      c₀ / (2400 * √C) * (m ^ γ * (m ^ 11)⁻¹) / 2 - 3600 * C ^ 3 * (m ^ 12)⁻¹ ≤
        (∫ X, |swing L.f (L.S j) h a X| ∂sampleLaw L.f n -
          ∫ X, swing L.f (L.S j) h a X ∂sampleLaw L.f n) / 2 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hj2 : (j:ℝ) + 1 ≤ 4 * m := by
      have : (j:ℝ) + 1 ≤ 2 * K := by exact_mod_cast hj.2
      linarith
    have hj0 : (0:ℝ) < (j:ℝ) + 1 := by positivity
    have w0 := L.w_pos j
    have hw : 16 * h ≤ L.w j := by
      refine le_trans ?_ (H.w_ge j)
      rw [le_inv_comm₀ (by positivity) hj0]
      refine hj2.trans ?_
      rw [le_inv_comm₀ (by positivity) (by positivity)]
      calc 16 * h ≤ 16 * (m ^ 3)⁻¹ := by gcongr
        _ ≤ (4 * m)⁻¹ := by
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
            le_div_iff₀ (by positivity)]
          nlinarith [mul_pos m0 m0]
    have hcnt : 24 ≤ n * (h * L.p j / L.w j) := by
      have p1 : (m ^ 4)⁻¹ ≤ L.p j / L.w j := by
        have : L.p j ≤ L.p j / L.w j := le_div_self (L.p_pos j).le w0 (L.w_le j)
        refine le_trans (le_trans ?_ (H.p_ge j)) this
        have a1 : m⁻¹ ≤ c₀ := by rw [inv_le_comm₀ m0 c0, ← one_div]; exact hm3
        calc (m ^ 4)⁻¹ = m⁻¹ * (m ^ 3)⁻¹ := by rw [pow_succ', mul_inv]
          _ ≤ c₀ * (((j:ℝ) + 1) ^ 2)⁻¹ := by
            gcongr
            calc ((j:ℝ) + 1) ^ 2 ≤ (4 * m) ^ 2 := by gcongr
              _ = 16 * m ^ 2 := by ring
              _ ≤ m * m ^ 2 := by gcongr; linarith
              _ = _ := by ring
      calc (24:ℝ) ≤ m := by linarith
        _ = m ^ 1 := (pow_one m).symm
        _ ≤ m ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ = m ^ 12 * ((m ^ 5)⁻¹ * (m ^ 4)⁻¹) := by field_simp
        _ ≤ n * (h * (L.p j / L.w j)) := by rw [hnm]; gcongr
        _ = _ := by ring
    have s1 := L.abs_swing_ge (a := a) hh hn2 hw (hp j hj.1) hcnt
    have s2 := L.mean_swing_le (a := a) hh (by omega : 0 < n) (by linarith : h ≤ L.w j)
    have s3 : 7200 * h ^ 3 ≤ 7200 * C ^ 3 * (m ^ 12)⁻¹ := by
      calc 7200 * h ^ 3 ≤ 7200 * (C * (m ^ 4)⁻¹) ^ 3 := by gcongr
        _ = _ := by rw [mul_pow, inv_pow, ← pow_mul]; ring
    have s4 : √h ≤ √C * (m ^ 2)⁻¹ := by
      refine (sqrt_le_sqrt hh2).trans_eq ?_
      rw [sqrt_mul hC.le, show m ^ 4 = (m ^ 2) ^ 2 by ring, ← inv_pow, sqrt_sq (by positivity)]
    have s5 : c₀ * (m ^ γ * m⁻¹ / 4) ≤ L.p j / √(L.w j) := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ c0.le) (H.noise j)
      have b1 : (4 * m) ^ (-1 + γ) ≤ ((j:ℝ) + 1) ^ (-1 + γ) :=
        rpow_le_rpow_of_nonpos hj0 hj2 (by linarith [H.γ_lt])
      refine le_trans ?_ b1
      rw [rpow_add (by positivity), rpow_neg_one, mul_rpow (by norm_num) m0.le]
      have b2 : (1:ℝ) ≤ 4 ^ γ := one_le_rpow (by norm_num) H.γ_pos.le
      have b3 : 0 < m ^ γ := by positivity
      calc m ^ γ * m⁻¹ / 4 = (4 * m)⁻¹ * (1 * m ^ γ) := by rw [mul_inv]; ring
        _ ≤ _ := by gcongr
    have hC0 : 0 < √C := sqrt_pos.mpr hC
    have hh0 : 0 < √h := sqrt_pos.mpr hh
    have pj := L.p_pos j
    have s6 : c₀ / (2400 * √C) * (m ^ γ * (m ^ 11)⁻¹) ≤
        L.p j / √(L.w j) / (600 * (n * √h)) := by
      calc _ = c₀ * (m ^ γ * m⁻¹ / 4) / (600 * (m ^ 12 * (√C * (m ^ 2)⁻¹))) := by field_simp; ring
        _ ≤ _ := by rw [hnm]; gcongr
    linarith
  have sum1 := Finset.sum_le_sum each
  rw [Finset.sum_const, Nat.card_Ico, show 2 * K - K = K by omega, nsmul_eq_mul] at sum1
  have hC0 : 0 < √C := sqrt_pos.mpr hC
  have t1 : c₀ / (4800 * √C) * (m ^ γ * (m ^ 10)⁻¹) ≤
      K * (c₀ / (2400 * √C) * (m ^ γ * (m ^ 11)⁻¹) / 2) := by
    calc _ = m * (c₀ / (2400 * √C) * (m ^ γ * (m ^ 11)⁻¹) / 2) := by field_simp; ring
      _ ≤ _ := by gcongr
  have t2 : K * (3600 * C ^ 3 * (m ^ 12)⁻¹) ≤ 7200 * C ^ 3 * (m ^ 11)⁻¹ := by
    calc _ ≤ 2 * m * (3600 * C ^ 3 * (m ^ 12)⁻¹) := by gcongr
      _ = _ := by field_simp; ring
  rw [mul_sub] at sum1
  linarith

end Layout
end OracleCount.RegularSecond
