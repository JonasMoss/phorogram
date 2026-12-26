module

public import RegularSecond.Values.Limit
public import RegularSecond.Formula.Main

/-! # Scales, risk and window at a stage, for the final density -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Values
open Formula

variable {h : ℝ → ℝ} {n N m : ℕ}

/-- m₀ and γ_n at a stage. -/
theorem stage_scales (H : Adm h) (hN : 10 ≤ N) (hn : 0 < n) {ε : ℝ} (hε : ε ≤ 1 / 100)
    (hs : |slopeEnergy h * n / (6 * N ^ 3) - 1| ≤ ε) :
    |bestCount h n - N| ≤ N / 100 ∧ slopeEnergy h / 48 * scale N ≤ unitScale (dens h) h n ∧
    unitScale (dens h) h n ≤ slopeEnergy h * scale N ∧ 3 * (N:ℝ) ^ 3 / slopeEnergy h ≤ n := by
  have hA := H.energy
  have hc := bestCount_cube hA n
  have hN' : (10:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨s1, s2⟩ := abs_le.mp (hs.trans hε)
  have hb0 := bestCount_pos hA hn
  have hU := H.unitH1
  rw [unitScale]
  set A := slopeEnergy h
  set b := bestCount h n
  have hAn1 : A * n ≤ 101 / 100 * (6 * N ^ 3) := by
    rw [← div_le_iff₀ (by positivity)]; linarith
  have hAn2 : 99 / 100 * (6 * N ^ 3) ≤ A * n := by
    rw [← le_div_iff₀ (by positivity)]; linarith
  have b1 : b ≤ 101 / 100 * N := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
    rw [hc, mul_pow]; nlinarith [pow_pos (by linarith : (0:ℝ) < N) 3]
  have b2 : 99 / 100 * N ≤ b := by
    refine le_of_pow_le_pow_left₀ three_ne_zero hb0.le ?_
    rw [hc, mul_pow]; nlinarith [pow_pos (by linarith : (0:ℝ) < N) 3]
  have cD := hU.continuousOn
  have iD : IntervalIntegrable (fun x => dens h x ^ 2) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact cD.pow 2)
  have q1 : 1 / 2 ≤ √(∫ x in (0:ℝ)..1, dens h x ^ 2) := by
    apply le_sqrt_of_sq_le
    have := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const (c := (1 / 2 : ℝ) ^ 2)) iD fun x hx =>
        pow_le_pow_left₀ (by norm_num) (H.half_le x hx) 2
    simpa using this
  have q2 : √(∫ x in (0:ℝ)..1, dens h x ^ 2) ≤ 3 / 2 := by
    refine sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have := intervalIntegral.integral_mono_on zero_le_one iD
      (intervalIntegrable_const (c := (3 / 2 : ℝ) ^ 2)) fun x _ =>
        pow_le_pow_left₀ (hU.nonneg x) (H.le x) 2
    simpa using this
  have l0 : 1 ≤ log (N:ℝ) := by
    rw [le_log_iff_exp_le (by linarith)]; linarith [exp_one_lt_d9]
  have l1 : log (N:ℝ) / 2 ≤ log b := by
    have k := log_le_log (by positivity) b2
    rw [log_mul (by norm_num) (by positivity)] at k
    have := one_sub_inv_le_log_of_pos (show (0:ℝ) < 99 / 100 by norm_num)
    norm_num at this
    linarith
  have l2 : log b ≤ 2 * log N := by
    have k := log_le_log hb0 b1
    rw [log_mul (by norm_num) (by positivity)] at k
    have := log_le_sub_one_of_pos (show (0:ℝ) < 101 / 100 by norm_num)
    linarith
  have r1 : √(N * log N) / 2 ≤ √(b * log b) := by
    apply le_sqrt_of_sq_le
    rw [div_pow, sq_sqrt (by positivity)]
    calc _ = (N / 2 : ℝ) * (log N / 2) := by ring
      _ ≤ _ := mul_le_mul (by linarith) l1 (by linarith) hb0.le
  have r2 : √(b * log b) ≤ 2 * √(N * log N) := by
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt (by positivity)]
    calc _ ≤ (2 * N : ℝ) * (2 * log N) := mul_le_mul (by linarith) l2 (by linarith) (by positivity)
      _ = _ := by ring
  have n1 : (n:ℝ) ≤ 12 * N ^ 3 / A := by rw [le_div_iff₀ hA]; nlinarith [pow_pos (by linarith : (0:ℝ) < N) 3]
  have n2 : 3 * (N:ℝ) ^ 3 / A ≤ n := by
    rw [div_le_iff₀ hA]; nlinarith [pow_pos (by linarith : (0:ℝ) < N) 3]
  refine ⟨by rw [abs_le]; constructor <;> linarith, ?_, ?_, n2⟩
  · calc _ = 1 / 2 * (√(N * log N) / 2) / (12 * N ^ 3 / A) := by rw [scale]; field_simp; norm_num
      _ ≤ _ := by gcongr
  · calc _ ≤ 3 / 2 * (2 * √(N * log N)) / (3 * N ^ 3 / A) := by gcongr
      _ = _ := by rw [scale]; field_simp

/-- The risk is `rough` up to a constant and a small error. -/
theorem risk_rough (H : Adm h) : ∃ D : ℝ, 0 < D ∧ ∀ N n m : ℕ, 10 ≤ N → 0 < n →
    3 * (N:ℝ) ^ 3 / slopeEnergy h ≤ n → Win N m →
    |riskAt (dens h) n m + (∫ x, dens h x ^ 2) / n - rough h n m| ≤ D / N * scale N := by
  obtain ⟨C, hC, hb⟩ := H.unitH1.bias_upper
  have hA := H.energy
  refine ⟨C * slopeEnergy h, by positivity, fun N n m hN hn h3 hw => ?_⟩
  have hN' : (10:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hw.1
  obtain ⟨b0, b1⟩ := hb m hw.1
  have w := hw.bounds.1
  rw [riskAt_eq' H.unitH1 hw.1 hn, rough]
  set A := slopeEnergy h
  set E := bias (dens h) (1 / m) 0
  have e : E + (m:ℝ) / n - ((∫ x, dens h x ^ 2) - E) / n + (∫ x, dens h x ^ 2) / n - (m / n + E) =
      E / n := by ring
  rw [e, abs_of_nonneg (by positivity)]
  have l0 : 1 ≤ log (N:ℝ) := by
    rw [le_log_iff_exp_le (by linarith)]; linarith [exp_one_lt_d9]
  have hs : 1 / (N:ℝ) ^ 3 ≤ scale N := by
    rw [scale]; gcongr
    exact one_le_sqrt.mpr (by nlinarith)
  calc _ ≤ C / (9 / 10 * N) ^ 2 / (3 * N ^ 3 / A) := by
        gcongr; exact b1.trans (by gcongr)
    _ = 100 / 243 * (C * A) / N * (1 / N) * (1 / N ^ 3) := by field_simp; norm_num
    _ ≤ 100 / 243 * (C * A) / N * 1 * (1 / N ^ 3) := by
        have : 1 / (N:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        gcongr
    _ ≤ C * A / N * (1 / N ^ 3) := by
        have := mul_pos hC hA
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity))
          (by positivity)
    _ ≤ _ := by gcongr

/-- Stages exist beyond every n₀. -/
theorem Swings.pick {P : (ℝ → ℝ) → ℝ → ℕ → ℕ → Prop} (H : Adm h) (S : Swings h P) {ε : ℝ} (hε : 0 < ε)
    {p : ℕ → Prop} (hp : ∀ᶠ n in atTop, p n) : ∃ N n : ℕ, p n ∧ 10 ≤ N ∧ 1 / ε ≤ N ∧ 0 < n ∧
      |bestCount h n - N| ≤ N / 100 ∧ slopeEnergy h / 48 * scale N ≤ unitScale (dens h) h n ∧
      unitScale (dens h) h n ≤ slopeEnergy h * scale N ∧ 3 * (N:ℝ) ^ 3 / slopeEnergy h ≤ n ∧
      ∃ δ, 0 < δ ∧ δ ≤ ε ∧ P h δ N n := by
  have hA := H.energy
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hp
  set A := slopeEnergy h
  set ε' := min ε (min (1 / 100) (1 / (A * n₀ + 1)))
  have h0 : 0 < ε' := by positivity
  have h1 : ε' ≤ ε := min_le_left _ _
  have h2 : ε' ≤ 1 / 100 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : ε' ≤ 1 / (A * n₀ + 1) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N, n, a1, a2, a3, δ, a4, a5, a6⟩ := S ε' h0
  have b1 : 100 ≤ (N:ℝ) := by
    refine le_trans ?_ a1; rw [le_div_iff₀ h0]; linarith
  have hN : 10 ≤ N := by exact_mod_cast (by linarith : (10:ℝ) ≤ N)
  have b2 : A * n₀ + 1 ≤ N := by
    refine le_trans ?_ a1
    rw [le_div_iff₀ h0]
    rw [le_div_iff₀ (by positivity)] at h3; linarith
  obtain ⟨c1, c2, c3, c4⟩ := stage_scales H hN a2 h2 a3
  refine ⟨N, n, hn₀ n ?_, hN, (one_div_le_one_div_of_le h0 h1).trans a1, a2, c1, c2, c3, c4, δ, a4,
    a5.trans h1, a6⟩
  have : (n₀:ℝ) ≤ n := by
    refine le_trans ?_ c4
    rw [le_div_iff₀ hA]
    have : (N:ℝ) ≤ N ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
    linarith
  exact_mod_cast this

/-- The level sets up to 2γ_n are near N. -/
theorem win_of_near (h1 : |bestCount h n - N| ≤ N / 100) (hm : 0 < m) (hN : 10 ≤ N)
    (h2 : m ∈ Formula.win h 20 n) : Win N m := by
  have hN' : (10:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  have h3 := (mem_win (by norm_num) (by linarith)).mp h2
  rw [Near] at h3
  push_cast at h3
  obtain ⟨a3, a4⟩ := abs_le.mp (show |(m:ℝ) - bestCount h n| ≤ bestCount h n / 20 by linarith)
  refine ⟨hm, ?_⟩
  have : |(m:ℝ) - N| ≤ N / 10 := by rw [abs_le]; constructor <;> linarith
  linarith

end OracleCount.RegularSecond.Values
