module

public import RegularSecond.Formula.Interface
public import RegularSecond.Select.Far

/-! # Section 1: the risk for every density in H¹[0,1]

$M(m)=m/n+(1+1/n)E(m)-\|f\|^2/n$ with $m^2E(m)\to A/12$. So near m₀ the risk is close to
`smoothRisk`, and elsewhere it exceeds the least risk by a multiple of $(m+m_0)/n$. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Formula

variable {f f' : ℝ → ℝ} {n m : ℕ}

theorem riskAt_nonneg (f : ℝ → ℝ) (n m : ℕ) : 0 ≤ riskAt f n m := risk_nonneg _ _ _ _

theorem unitRisk_le (f : ℝ → ℝ) (n : ℕ) (hm : 0 < m) : unitRisk f n ≤ riskAt f n m :=
  ciInf_le (f := fun m : {m : ℕ // 0 < m} => riskAt f n m)
    ⟨0, by rintro _ ⟨m, rfl⟩; exact riskAt_nonneg _ _ _⟩ ⟨m, hm⟩

theorem unitRisk_nonneg (f : ℝ → ℝ) (n : ℕ) : 0 ≤ unitRisk f n :=
  have : Nonempty {m : ℕ // 0 < m} := ⟨⟨1, one_pos⟩⟩
  le_ciInf fun _ => riskAt_nonneg _ _ _

/-- The risk from m ≥ d m₀ on, up to a small multiple of m₀/n. -/
theorem risk_smooth (hf : UnitH1 f f') {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, d * bestCount f' n ≤ m →
      |riskAt f n m - smoothRisk f' n m| ≤ ε * (bestCount f' n / n) := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  obtain ⟨C, hC, hb⟩ := hf.bias_upper
  set A := slopeEnergy f'
  set q := ∫ x, f x ^ 2
  have hq : 0 ≤ q := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hf.bias_limit (show 0 < ε / 2 * d ^ 2 * A / 6 by positivity))
  filter_upwards [(tendsto_bestCount hA).eventually_ge_atTop (max (N / d) (max 1 (2 * q / ε))),
    eventually_ge_atTop 1] with n h1 h3 m hm
  have hn' : (0:ℝ) < n := by exact_mod_cast h3
  have hcube := bestCount_cube hA n
  have h4 := (le_max_left _ _).trans h1
  have h5 := (le_max_left _ _).trans ((le_max_right _ _).trans h1)
  have h6 := (le_max_right _ _).trans ((le_max_right _ _).trans h1)
  set b := bestCount f' n
  have hb0 : 0 < b := by linarith
  have hm' : (0:ℝ) < m := (by positivity : 0 < d * b).trans_le hm
  have hm0 : 0 < m := by exact_mod_cast hm'
  rw [div_le_iff₀ hd] at h4
  have hNm : N ≤ m := by exact_mod_cast (by linarith : (N:ℝ) ≤ m)
  have k1 := hN m hNm
  have k2 := bias_le_sq hf hm0
  have k3 := bias_nonneg f (1 / m) 0
  have e : riskAt f n m - smoothRisk f' n m =
      (bias f (1 / m) 0 - A / (12 * m ^ 2)) - (q - bias f (1 / m) 0) / n := by
    rw [riskAt_eq' hf hm0 h3, smoothRisk]; ring
  rw [e]
  have k4 : (q - bias f (1 / m) 0) / n ≤ ε / 2 * (b / n) := by
    rw [← mul_div_assoc]
    gcongr
    rw [div_le_iff₀ hε] at h6; linarith
  have k5 : 0 ≤ (q - bias f (1 / m) 0) / n := div_nonneg (by linarith) hn'.le
  have k6 : ε / 2 * d ^ 2 * A / 6 / (m:ℝ) ^ 2 ≤ ε / 2 * (b / n) := by
    calc _ ≤ ε / 2 * d ^ 2 * A / 6 / (d * b) ^ 2 := by gcongr
      _ = ε / 2 * (b * (A * n / 6) / (b ^ 3 * n)) := by field_simp
      _ = ε / 2 * (b / n) := by rw [← hcube]; field_simp
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg k5]; linarith

/-- The least risk is at most the least value of the smooth risk, up to a small multiple. -/
theorem unitRisk_upper (hf : UnitH1 f f') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, unitRisk f n ≤ floorRisk f' n + ε * (bestCount f' n / n) := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  filter_upwards [risk_smooth hf one_pos (half_pos hε), eventually_ge_atTop 1,
    (tendsto_bestCount hA).eventually_ge_atTop (max 2 (8 / ε))] with n h1 h2 h3
  have hn' : (0:ℝ) < n := by exact_mod_cast h2
  have h4 := (le_max_left _ _).trans h3
  have h5 := (le_max_right _ _).trans h3
  set b := bestCount f' n
  have hb : 0 < b := by linarith
  have m1 : b ≤ ⌈b⌉₊ := Nat.le_ceil b
  have m2 : (⌈b⌉₊:ℝ) ≤ b + 1 := (Nat.ceil_lt_add_one hb.le).le
  have h6 := (abs_le.mp (h1 ⌈b⌉₊ (by rwa [one_mul]))).2
  have h7 := (gap_near (x := ⌈b⌉₊) hA h2 (by rw [abs_le]; constructor <;> linarith)).2
  have h8 : 4 * ((⌈b⌉₊:ℝ) - b) ^ 2 / (b * n) ≤ ε / 2 * (b / n) := by
    have k : ((⌈b⌉₊:ℝ) - b) ^ 2 ≤ 1 := by nlinarith
    rw [div_le_iff₀ hε] at h5
    calc _ ≤ 4 * 1 / (1 * (n:ℝ)) := by gcongr; linarith
      _ = 4 / n := by ring
      _ ≤ (ε / 2 * b) / n := by gcongr; linarith
      _ = _ := by ring
  have h9 := unitRisk_le f n (Nat.ceil_pos.mpr hb)
  have h10 : gap f' n ⌈b⌉₊ = smoothRisk f' n ⌈b⌉₊ - floorRisk f' n := rfl
  linarith

/-- **(4)** Far from m₀ the risk is large. -/
theorem risk_gap (hf : UnitH1 f f') : RiskGap f f' := by
  intro ε hε
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  obtain ⟨c₀, hc₀, hb⟩ := unit_bias_lower hf
  set A := slopeEnergy f' with hAd
  set q := ∫ x, f x ^ 2
  have hq : 0 ≤ q := integral_nonneg fun _ => sq_nonneg _
  set d := min 1 √(6 * c₀ / (5 * A))
  have hd : 0 < d := by positivity
  have hd2 : d ^ 2 ≤ 6 * c₀ / (5 * A) := by
    calc _ ≤ √(6 * c₀ / (5 * A)) ^ 2 := by gcongr; exact min_le_right _ _
      _ = _ := Real.sq_sqrt (by positivity)
  set κ := ε ^ 2 / (2 * (1 + ε) ^ 2)
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 2 := by
    simp only [κ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨κ / 2, by positivity, ?_⟩
  filter_upwards [risk_smooth hf hd (show 0 < κ / 4 by positivity),
    unitRisk_upper hf (show 0 < κ / 4 by positivity), eventually_ge_atTop 1,
    (tendsto_bestCount hA).eventually_ge_atTop (max 1 q)] with n h1 h2 h3 h4 m hm hfar
  have hn' : (0:ℝ) < n := by exact_mod_cast h3
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hcube := bestCount_cube hA n
  rw [← hAd] at hcube
  have hM1 := (le_max_left _ _).trans h4
  have hM2 := (le_max_right _ _).trans h4
  have hfl : floorRisk f' n = 3 / 2 * (bestCount f' n / n) := by rw [floorRisk]; ring
  set b := bestCount f' n
  have hb0 : 0 < b := by linarith
  have hbn : 0 < b / n := by positivity
  rcases le_or_gt (d * b) m with h5 | h5
  · have h6 := (abs_le.mp (h1 m h5)).1
    have h7 : gap f' n m = smoothRisk f' n m - floorRisk f' n := rfl
    have h8 : gap f' n m = ((m:ℝ) - b) ^ 2 * (2 * m + b) / (2 * m ^ 2 * n) := gap_eq hA h3 hm'
    have h9 : ε * m ≤ (1 + ε) * |(m:ℝ) - b| := by
      have := abs_nonneg ((m:ℝ) - b)
      have := le_abs_self ((m:ℝ) - b)
      nlinarith
    have h10 : κ * ((m + b) / n) ≤ gap f' n m := by
      rw [h8]
      have k1 : (ε * m) ^ 2 ≤ (1 + ε) ^ 2 * ((m:ℝ) - b) ^ 2 := by
        rw [← sq_abs ((m:ℝ) - b), ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h9 2
      calc _ = (ε * m) ^ 2 / (1 + ε) ^ 2 * (m + b) / (2 * m ^ 2 * n) := by
            simp only [κ]; field_simp
        _ ≤ ((1 + ε) ^ 2 * ((m:ℝ) - b) ^ 2) / (1 + ε) ^ 2 * (2 * m + b) / (2 * m ^ 2 * n) := by
            gcongr; linarith
        _ = _ := by field_simp
    have h11 : b / n ≤ (m + b) / n := by gcongr; linarith
    nlinarith
  · have h6 := hb m hm
    have h7 : riskAt f n m ≥ c₀ / m ^ 2 - q / n := by
      rw [riskAt_eq' hf hm h3]
      have k1 : 0 ≤ (m:ℝ) / n := by positivity
      have k2 : (q - bias f (1 / m) 0) / n ≤ q / n := by
        gcongr; linarith [bias_nonneg f (1 / m) 0]
      linarith
    have h8 : 5 * (b / n) ≤ c₀ / m ^ 2 := by
      calc _ = c₀ / (6 * c₀ / (5 * A) * b ^ 2) := by
            have hn2 : (n:ℝ) = 6 * b ^ 3 / A := by rw [hcube]; field_simp
            rw [hn2]; field_simp
        _ ≤ c₀ / (d ^ 2 * b ^ 2) := by gcongr
        _ = c₀ / (d * b) ^ 2 := by rw [mul_pow]
        _ ≤ _ := by gcongr
    have h9 : q / n ≤ b / n := by gcongr
    have h10 : (m + b) / n ≤ 2 * (b / n) := by
      rw [← mul_div_assoc]; gcongr
      have : d * b ≤ 1 * b := by gcongr; exact min_le_left _ _
      linarith
    nlinarith

end OracleCount.RegularSecond.Formula
