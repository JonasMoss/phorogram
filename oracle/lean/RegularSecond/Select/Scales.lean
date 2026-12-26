module

public import RegularSecond.Select.Risk
public import RegularSecond.Select.Menu

/-! # The scales m₀ and γ_n, and the shape of the leading risk

With t = m/m₀ the leading risk exceeds its minimum $\frac32m_0/n$ by
$\frac{m_0}n\frac{(t-1)^2(2t+1)}{2t^2}$, exactly. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ} {n m : ℕ}

theorem bestCount_pos (hA : 0 < slopeEnergy f') (hn : 0 < n) : 0 < bestCount f' n := by
  unfold bestCount; positivity

theorem bestCount_cube (hA : 0 < slopeEnergy f') (n : ℕ) :
    bestCount f' n ^ 3 = slopeEnergy f' * n / 6 := by
  rw [bestCount, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num

theorem bestCount_eq (hA : 0 < slopeEnergy f') (n : ℕ) :
    bestCount f' n = (slopeEnergy f' / 6) ^ (1 / 3 : ℝ) * (n:ℝ) ^ (1 / 3 : ℝ) := by
  rw [bestCount, ← mul_rpow (by positivity) (by positivity)]; congr 1; ring

theorem tendsto_bestCount (hA : 0 < slopeEnergy f') : Tendsto (bestCount f') atTop atTop := by
  have : bestCount f' = fun n : ℕ => (slopeEnergy f' / 6) ^ (1 / 3 : ℝ) * (n:ℝ) ^ (1 / 3 : ℝ) := by
    ext n; exact bestCount_eq hA n
  rw [this]
  exact (tendsto_natCast_rpow (by norm_num)).const_mul_atTop (by positivity)

theorem tendsto_bestCount_rpow (hA : 0 < slopeEnergy f') {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => bestCount f' n ^ r) atTop atTop :=
  (tendsto_rpow_atTop hr).comp (tendsto_bestCount hA)

/-- The least value of the leading risk. -/
def floorRisk (f' : ℝ → ℝ) (n : ℕ) : ℝ := 3 / 2 * bestCount f' n / n

/-- The excess of the leading risk over its least value. -/
def gap (f' : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := smoothRisk f' n x - floorRisk f' n

theorem gap_eq (hA : 0 < slopeEnergy f') (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    gap f' n x = (x - bestCount f' n) ^ 2 * (2 * x + bestCount f' n) / (2 * x ^ 2 * n) := by
  have h1 := bestCount_cube hA n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e : slopeEnergy f' = 6 * bestCount f' n ^ 3 / n := by rw [h1]; field_simp
  rw [gap, smoothRisk, floorRisk, e]
  field_simp
  ring

theorem gap_nonneg (hA : 0 < slopeEnergy f') (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    0 ≤ gap f' n x := by
  have := bestCount_pos hA hn
  rw [gap_eq hA hn hx]; positivity

theorem gap_near (hA : 0 < slopeEnergy f') (hn : 0 < n) {x : ℝ}
    (hx : |x - bestCount f' n| ≤ bestCount f' n / 2) :
    (x - bestCount f' n) ^ 2 / (2 * bestCount f' n * n) ≤ gap f' n x ∧
      gap f' n x ≤ 4 * (x - bestCount f' n) ^ 2 / (bestCount f' n * n) := by
  have hM := bestCount_pos hA hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  have hx0 : 0 < x := by linarith
  rw [gap_eq hA hn hx0]
  set M := bestCount f' n
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : x ^ 2 ≤ (2 * x + M) * M := by nlinarith
    calc _ = (x - M) ^ 2 * (2 * n) * x ^ 2 := by ring
      _ ≤ (x - M) ^ 2 * (2 * n) * ((2 * x + M) * M) := by gcongr
      _ = _ := by ring
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 * x + M) * M ≤ 4 * (2 * x ^ 2) := by nlinarith
    calc _ = (x - M) ^ 2 * n * ((2 * x + M) * M) := by ring
      _ ≤ (x - M) ^ 2 * n * (4 * (2 * x ^ 2)) := by gcongr
      _ = _ := by ring

theorem gap_far (hA : 0 < slopeEnergy f') (hn : 0 < n) {x : ℝ} (hx0 : 0 < x)
    (hx : bestCount f' n / 2 < |x - bestCount f' n|) : smoothRisk f' n x / 10 ≤ gap f' n x := by
  have hM := bestCount_pos hA hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := bestCount_cube hA n
  have e : slopeEnergy f' = 6 * bestCount f' n ^ 3 / n := by rw [h1]; field_simp
  rw [gap_eq hA hn hx0, smoothRisk, e]
  set M := bestCount f' n
  have e2 : (x / n + 6 * M ^ 3 / n / (12 * x ^ 2)) / 10 = (2 * x ^ 3 + M ^ 3) / 10 / (2 * x ^ 2 * n) := by
    field_simp; ring
  rw [e2]
  gcongr
  have key : 0 ≤ 18 * x ^ 3 - 30 * x ^ 2 * M + 9 * M ^ 3 := by
    rcases lt_abs.mp hx with h | h
    · obtain ⟨y, hy, rfl⟩ : ∃ y, 0 ≤ y ∧ x = 3 / 2 * M + y := ⟨x - 3 / 2 * M, by linarith, by ring⟩
      have : 18 * (3 / 2 * M + y) ^ 3 - 30 * (3 / 2 * M + y) ^ 2 * M + 9 * M ^ 3 =
        18 * y ^ 3 + 51 * M * y ^ 2 + 63 / 2 * M ^ 2 * y + 9 / 4 * M ^ 3 := by ring
      rw [this]; positivity
    · have h2 : x ≤ M / 2 := by linarith
      nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h2), pow_pos hx0 3,
        mul_nonneg hM.le (mul_nonneg (sub_nonneg.mpr h2) (by linarith : 0 ≤ M / 2 + x)), pow_pos hM 3]
  nlinarith

/-- $\sqrt{m_0}/n$ is negligible against γ_n. -/
theorem small_scale (hf : UnitH1 f f') (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * (√(bestCount f' n) / n) ≤ ε * unitScale f f' n := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  have hq : 0 < ∫ x in (0:ℝ)..1, f x ^ 2 := by
    rw [← hf.integral_eq fun x h => by simp [h]]
    have h1 : 0 < pr f 1 0 ^ 2 := by
      have := hf.sum_pr one_pos
      simp at this; rw [this]; norm_num
    have h2 := mass_sq_le (h := 1 / ((1:ℕ):ℝ)) (a := 0) (by norm_num) hf.memLp ((0:ℕ):ℤ)
    refine h1.trans_le (h2.trans ?_)
    rw [Nat.cast_one, div_one, one_mul]
    exact setIntegral_le_integral hf.memLp.integrable_sq (.of_forall fun _ => sq_nonneg _)
  set q := √(∫ x in (0:ℝ)..1, f x ^ 2)
  have hq' : 0 < q := Real.sqrt_pos.mpr hq
  have h1 : ∀ᶠ n in atTop, (|C| / (ε * q)) ^ 2 ≤ log (bestCount f' n) :=
    (tendsto_log_atTop.comp (tendsto_bestCount hA)).eventually_ge_atTop _
  filter_upwards [h1, eventually_ge_atTop 1] with n h2 h3
  have hM := bestCount_pos hA h3
  have h4 : |C| / (ε * q) ≤ √(log (bestCount f' n)) := Real.le_sqrt_of_sq_le h2
  rw [div_le_iff₀ (by positivity)] at h4
  rw [unitScale, Real.sqrt_mul hM.le]
  calc _ ≤ |C| * (√(bestCount f' n) / n) := by gcongr; exact le_abs_self C
    _ ≤ √(log (bestCount f' n)) * (ε * q) * (√(bestCount f' n) / n) := by gcongr
    _ = _ := by ring

theorem unitScale_pos (hf : UnitH1 f f') : ∀ᶠ n : ℕ in atTop, 0 < unitScale f f' n := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  filter_upwards [small_scale hf 1 one_pos, eventually_ge_atTop 1] with n h1 h2
  have hM := bestCount_pos hA h2
  have hn' : (0:ℝ) < n := by exact_mod_cast h2
  have : 0 < √(bestCount f' n) / n := by positivity
  linarith

/-- The error term of the risk near m₀. -/
theorem error_le (hA : 0 < slopeEnergy f') {c : ℝ} (hc : 0 < c) : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, c * bestCount f' n ≤ m → 1 / ((m:ℝ) ^ 2 * √m) + 1 / n ≤ B * (√(bestCount f' n) / n) := by
  refine ⟨6 / (c ^ 2 * √c * slopeEnergy f') + 1, by positivity, ?_⟩
  filter_upwards [(tendsto_bestCount hA).eventually_ge_atTop 1, eventually_ge_atTop 1] with n h1 h2 m hm
  have hn' : (0:ℝ) < n := by exact_mod_cast h2
  have h3 := bestCount_cube hA n
  set M := bestCount f' n
  have hM : 0 < M := by linarith
  have hs : √M * √M = M := Real.mul_self_sqrt hM.le
  have h4 : 1 / ((m:ℝ) ^ 2 * √m) ≤ 1 / ((c * M) ^ 2 * √(c * M)) := by gcongr
  have h5 : 1 / ((c * M) ^ 2 * √(c * M)) = 6 / (c ^ 2 * √c * slopeEnergy f') * (√M / n) := by
    have hn2 : (n:ℝ) = 6 * M ^ 3 / slopeEnergy f' := by rw [h3]; field_simp
    rw [Real.sqrt_mul hc.le, hn2]
    have : M ^ 3 = M ^ 2 * (√M * √M) := by rw [hs]; ring
    rw [this]
    field_simp
  have h6 : 1 / (n:ℝ) ≤ √M / n := by gcongr; exact Real.one_le_sqrt.mpr h1
  rw [add_mul, one_mul, ← h5]
  exact add_le_add h4 h6

/-- **The least risk.** -/
theorem unitRisk_near (hf : UnitDensity f f') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |unitRisk f n - floorRisk f' n| ≤ ε * unitScale f f' n := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  obtain ⟨C, hC, hR⟩ := hf.risk_expansion
  obtain ⟨c, hc, hb⟩ := unit_bias_lower hf.toUnitH1
  set A := slopeEnergy f'
  set q := ∫ x, f x ^ 2
  have hq : 0 ≤ q := integral_nonneg fun _ => sq_nonneg _
  set d := √(6 * c / (A * (2 + q)))
  have hd : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hd2 : d ^ 2 = 6 * c / (A * (2 + q)) := Real.sq_sqrt (by positivity)
  obtain ⟨B, hB, hE⟩ := error_le hA hd
  obtain ⟨B', hB', hE'⟩ := error_le hA one_pos
  filter_upwards [small_scale hf.toUnitH1 (C * B) hε, small_scale hf.toUnitH1 (4 + C * B') hε, hE, hE',
    (tendsto_bestCount hA).eventually_ge_atTop 2, eventually_ge_atTop 1,
    unitScale_pos hf.toUnitH1] with n s1 s2 h1 h1' h2 h3 hγ
  have hn' : (0:ℝ) < n := by exact_mod_cast h3
  have h4 := bestCount_cube hA n
  set M := bestCount f' n
  have hM : 0 < M := by linarith
  have hbdd : BddBelow (range fun m : {m : ℕ // 0 < m} => riskAt f n m) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact risk_nonneg _ _ _ _⟩
  have : Nonempty {m : ℕ // 0 < m} := ⟨⟨1, one_pos⟩⟩
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add]
    refine le_ciInf fun ⟨m, hm⟩ => ?_
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    change _ ≤ riskAt f n m
    rcases le_or_gt (d * M) m with h5 | h5
    · have h6 := (abs_le.mp (hR n m h3 hm)).1
      have h7 := gap_nonneg hA h3 hm'
      have h8 : C * (1 / ((m:ℝ) ^ 2 * √m) + 1 / n) ≤ C * (B * (√M / n)) := by
        gcongr; exact h1 m h5
      rw [gap] at h7
      linarith
    · have h6 := hb m hm
      have h7 : riskAt f n m ≥ c / m ^ 2 - q / n := by
        rw [riskAt_eq' hf.toUnitH1 hm h3]
        have k1 : 0 ≤ (m:ℝ) / n := by positivity
        have k2 : (q - bias f (1 / m) 0) / n ≤ q / n := by
          gcongr; linarith [bias_nonneg f (1 / m) 0]
        linarith
      have h8 : (2 + q) * M / n ≤ c / m ^ 2 := by
        calc _ = c / (d * M) ^ 2 := by
              have hn2 : (n:ℝ) = 6 * M ^ 3 / A := by 
                rw [h4]; change (n:ℝ) = 6 * (A * n / 6) / A; field_simp
              rw [mul_pow, hd2, hn2]; field_simp
          _ ≤ _ := by gcongr
      have h9 : q / n ≤ q * M / n := by gcongr; nlinarith
      have e : (2 + q) * M / n = 2 * M / n + q * M / n := by ring
      have h10 : floorRisk f' n ≤ 2 * M / n := by rw [floorRisk]; gcongr; norm_num
      have := mul_pos hε hγ
      linarith
  · set m := ⌈M⌉₊
    have hm : 0 < m := Nat.ceil_pos.mpr hM
    have m1 : M ≤ m := Nat.le_ceil M
    have m2 : (m:ℝ) ≤ M + 1 := (Nat.ceil_lt_add_one hM.le).le
    have h5 : unitRisk f n ≤ riskAt f n m := ciInf_le hbdd ⟨m, hm⟩
    have h6 := (abs_le.mp (hR n m h3 hm)).2
    have h7 := (gap_near (x := m) hA h3 (by rw [abs_le]; constructor <;> linarith)).2
    have h8 : 4 * ((m:ℝ) - M) ^ 2 / (M * n) ≤ 4 * (√M / n) := by
      have k : ((m:ℝ) - M) ^ 2 ≤ 1 := by nlinarith
      have k2 : 1 ≤ √M := Real.one_le_sqrt.mpr (by linarith)
      calc _ ≤ 4 * 1 / (1 * (n:ℝ)) := by gcongr; linarith
        _ = 4 * (1 / (n:ℝ)) := by rw [one_mul, mul_one, mul_one_div]
        _ ≤ _ := by gcongr
    have h9 : C * (1 / ((m:ℝ) ^ 2 * √m) + 1 / n) ≤ C * (B' * (√M / n)) := by
      gcongr; exact h1' m (by linarith)
    have h10 : gap f' n m = smoothRisk f' n m - floorRisk f' n := rfl
    have h11 : (4 + C * B') * (√M / n) = 4 * (√M / n) + C * (B' * (√M / n)) := by ring
    linarith

end OracleCount.RegularSecond
