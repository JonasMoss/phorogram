module

public import RegularSecond.Select.Localize
public import RegularSecond.Select.CrossSmall

/-! # Events of probability tending to one, and the size of the error terms -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ} {n m : ℕ}

/-- The complement has probability tending to zero. -/
def Likely (f : ℝ → ℝ) (P : ∀ n : ℕ, (Fin n → ℝ) → Prop) : Prop :=
  Tendsto (fun n => sampleLaw f n {X | ¬ P n X}) atTop (𝓝 0)

theorem Likely.mono {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop} (h : Likely f P)
    (hPQ : ∀ᶠ n in atTop, ∀ X, P n X → Q n X) : Likely f Q := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hPQ] with n hn
  exact measure_mono fun X hX hP => hX (hn X hP)

theorem Likely.and {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop} (h : Likely f P) (h' : Likely f Q) :
    Likely f fun n X => P n X ∧ Q n X := by
  have h2 := h.add h'
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (.of_forall fun _ => zero_le) (.of_forall fun n => ?_)
  refine (measure_mono fun X hX => ?_).trans (measure_union_le _ _)
  by_cases hP : P n X
  · exact .inr fun hQ => hX ⟨hP, hQ⟩
  · exact .inl hP

theorem likely_inside (hf : UnitDensity f f') : Likely f fun _ X => Inside X := by
  have (n : ℕ) : sampleLaw f n {X | ¬ Inside X} = 0 := ae_iff.mp (hf.ae_mem n)
  simp only [Likely, this]
  exact tendsto_const_nhds

/-- $n^{-7/8}\le\sqrt{m_0}/n$ -/
theorem eighth_le (hA : 0 < slopeEnergy f') :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) ^ (-(7 / 8) : ℝ) ≤ √(bestCount f' n) / n := by
  set c := (slopeEnergy f' / 6) ^ (1 / 3 : ℝ)
  have hc : 0 < c := by positivity
  filter_upwards [(tendsto_natCast_rpow (by norm_num : (0:ℝ) < 1 / 24)).eventually_ge_atTop (1 / √c),
    eventually_ge_atTop 1] with n h1 h2
  have hn : (0:ℝ) < n := by exact_mod_cast h2
  have hs : 0 < √c := Real.sqrt_pos.mpr hc
  rw [div_le_iff₀ hs] at h1
  rw [bestCount_eq hA, Real.sqrt_mul hc.le, le_div_iff₀ hn, Real.sqrt_eq_rpow ((n:ℝ) ^ _),
    ← rpow_mul hn.le]
  calc _ = (n:ℝ) ^ (1 / 8 : ℝ) * 1 := by rw [← rpow_add_one' hn.le (by norm_num)]; norm_num
    _ ≤ (n:ℝ) ^ (1 / 8 : ℝ) * ((n:ℝ) ^ (1 / 24 : ℝ) * √c) := by gcongr
    _ = √c * ((n:ℝ) ^ (1 / 8 : ℝ) * (n:ℝ) ^ (1 / 24 : ℝ)) := by ring
    _ = _ := by rw [← rpow_add hn]; norm_num

/-- Near m₀ the error terms are $O(\sqrt{m_0}/n)$. -/
theorem near_error (hA : 0 < slopeEnergy f') {C : ℝ} (hC : 0 < C) : ∃ B : ℝ, 0 < B ∧
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, CloseTo f' n m →
      C * (1 / ((m:ℝ) ^ 2 * √m) + 1 / n) + (n:ℝ) ^ (-(7 / 8) : ℝ) ≤ B * (√(bestCount f' n) / n) := by
  obtain ⟨B, hB, h⟩ := error_le hA (by norm_num : (0:ℝ) < 1 / 2)
  refine ⟨C * B + 1, by positivity, ?_⟩
  filter_upwards [h, eighth_le hA] with n h1 h2 m hm
  have h3 := h1 m (by have := (abs_le.mp hm).1; linarith)
  have := mul_le_mul_of_nonneg_left h3 hC.le
  linarith

/-- On the menu the error terms are negligible against the risk. -/
theorem menu_error (hA : 0 < slopeEnergy f') {C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n,
      C * (1 / ((m:ℝ) ^ 2 * √m) + 1 / n) + (n:ℝ) ^ (-(7 / 8) : ℝ) ≤ κ * smoothRisk f' n m := by
  set A := slopeEnergy f'
  filter_upwards [menu_ge (by norm_num : (0:ℝ) < 1 / 3) ((24 * C / (κ * A)) ^ 2), menu_pos,
    eighth_le hA, eventually_ge_atTop 1,
    (tendsto_bestCount hA).eventually_ge_atTop (((C + 1) * 2 / κ) ^ 2 + 1)] with n h1 h2 h3 h4 h5 m hm
  have hn : (0:ℝ) < n := by exact_mod_cast h4
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h4
  have hm0 := h2 m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm0
  have a1 : 24 * C / (κ * A) ≤ √m := by
    refine Real.le_sqrt_of_sq_le ?_
    have := h1 m hm; rwa [rpow_zero, mul_one] at this
  rw [div_le_iff₀ (by positivity)] at a1
  have hM := bestCount_pos hA h4
  set M := bestCount f' n
  have a2 : (C + 1) * 2 / κ ≤ √M := Real.le_sqrt_of_sq_le (by linarith)
  rw [div_le_iff₀ hκ] at a2
  have b1 : C * (1 / ((m:ℝ) ^ 2 * √m)) ≤ κ / 2 * smoothRisk f' n m := by
    have : A / (12 * (m:ℝ) ^ 2) ≤ smoothRisk f' n m := by
      rw [smoothRisk]; have : 0 ≤ (m:ℝ) / n := by positivity
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by positivity))
    have hsm : 0 < √(m:ℝ) := Real.sqrt_pos.mpr hm'
    rw [mul_one_div, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ (m:ℝ) ^ 2 := by positivity
    calc _ = (24 * C) * m ^ 2 := by ring
      _ ≤ (√m * (κ * A)) * m ^ 2 := by gcongr
      _ = _ := by ring
  have b2 : C * (1 / n) + (n:ℝ) ^ (-(7 / 8) : ℝ) ≤ κ / 2 * smoothRisk f' n m := by
    have k1 : M / n ≤ smoothRisk f' n m := by
      have := gap_nonneg hA h4 hm'
      rw [gap, floorRisk] at this
      have : M / n ≤ 3 / 2 * M / n := by gcongr; linarith
      linarith
    have k2 : 1 / (n:ℝ) ≤ √M / n := by
      gcongr; exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ((C + 1) * 2 / κ)])
    have k3 : (C + 1) * (√M / n) ≤ κ / 2 * (M / n) := by
      rw [mul_div_assoc', mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hn.le
      have hs := Real.mul_self_sqrt hM.le
      have := Real.sqrt_nonneg M
      nlinarith
    have k4 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ κ / 2)
    have k5 := mul_le_mul_of_nonneg_left k2 hC.le
    linarith
  linarith

/-- MenuSmall in terms of the leading risk. -/
theorem MenuSmall.likely (hA : 0 < slopeEnergy f') {K : ℕ} {a : ℕ → ℝ} {v : ℝ}
    (h : MenuSmall f K a v) {κ : ℝ} (hκ : 0 < κ) :
    Likely f fun n X => ∀ m ∈ menu n, |form K a v f m X| ≤ κ * smoothRisk f' n m := by
  set A := slopeEnergy f'
  have hc : 0 < κ * min 1 (A / 12) := by positivity
  have h1 : Likely f fun n X => ¬ ∃ m ∈ menu n,
      κ * min 1 (A / 12) * (m / n + 1 / m ^ 2) < |form K a v f m X| := by
    simpa only [Likely, not_not] using h _ hc
  refine h1.mono ?_
  filter_upwards with n X hX m hm
  by_contra hcon
  refine hX ⟨m, hm, lt_of_le_of_lt ?_ (not_le.mp hcon)⟩
  rw [mul_assoc]
  gcongr
  have e : A / (12 * (m:ℝ) ^ 2) = A / 12 * (1 / m ^ 2) := by ring
  rw [smoothRisk, mul_add]
  refine add_le_add ?_ ?_
  · exact mul_le_of_le_one_left (by positivity) (min_le_left _ _)
  · change _ ≤ A / (12 * (m:ℝ) ^ 2)
    rw [e]; gcongr; exact min_le_right _ _

/-- In the inner window the leading risk is within $4\sqrt{m_0}/n$ of its minimum. -/
theorem inner_window (hA : 0 < slopeEnergy f') {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 4) :
    ∀ᶠ n : ℕ in atTop, ∀ m ∈ window f' (-η) n,
      m ∈ window f' η n ∧ gap f' n m ≤ 4 * (√(bestCount f' n) / n) := by
  filter_upwards [window_near hA (by linarith : -η < 1 / 4), eventually_ge_atTop 1,
    (tendsto_bestCount hA).eventually_ge_atTop 1] with n h1 h2 h3 m hm
  have hn : (0:ℝ) < n := by exact_mod_cast h2
  set M := bestCount f' n
  have hM : 0 < M := by linarith
  have h4 := mem_window.mp hm
  refine ⟨mem_window.mpr (h4.trans (rpow_le_rpow_of_exponent_le h3 (by linarith))), ?_⟩
  refine (gap_near hA h2 (h1 m hm)).2.trans ?_
  have h5 : ((m:ℝ) - M) ^ 2 ≤ M * √M := by
    have k : |(m:ℝ) - M| ≤ M ^ (3 / 4 : ℝ) :=
      h4.trans (rpow_le_rpow_of_exponent_le h3 (by linarith))
    calc _ = |(m:ℝ) - M| ^ 2 := (sq_abs _).symm
      _ ≤ (M ^ (3 / 4 : ℝ)) ^ 2 := by gcongr
      _ = _ := by
        rw [Real.sqrt_eq_rpow, ← rpow_one_add' hM.le (by norm_num), ← rpow_natCast,
          ← rpow_mul hM.le]; norm_num
  calc _ ≤ 4 * (M * √M) / (M * n) := by gcongr
    _ = _ := by field_simp

end OracleCount.RegularSecond
