module

public import RegularSecond.Select.Choice

/-! # Localization

Eventually, for every perturbation Y of α times the leading risk which is small on the menu and at
most $m_0^{1/2+\eta}/n$ near m₀, every minimizer over the menu is in the window of width
$m_0^{3/4+\eta}$. This is a statement about numbers. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ} {n m : ℕ}

theorem bestCount_nonneg (f' : ℝ → ℝ) (n : ℕ) : 0 ≤ bestCount f' n := by
  have : 0 ≤ slopeEnergy f' := intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  unfold bestCount; positivity

theorem mem_window {η : ℝ} : m ∈ window f' η n ↔
    |m - bestCount f' n| ≤ bestCount f' n ^ (3 / 4 + η) := by
  have := bestCount_nonneg f' n
  rw [window, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by positivity), abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- m is within a factor of m₀. -/
def CloseTo (f' : ℝ → ℝ) (n m : ℕ) : Prop := |m - bestCount f' n| ≤ bestCount f' n / 2

theorem window_near (hA : 0 < slopeEnergy f') {η : ℝ} (hη : η < 1 / 4) :
    ∀ᶠ n : ℕ in atTop, ∀ m ∈ window f' η n, CloseTo f' n m := by
  filter_upwards [(tendsto_bestCount_rpow hA (sub_pos.mpr hη)).eventually_ge_atTop 2,
    eventually_ge_atTop 1] with n h1 h2 m hm
  have hM := bestCount_pos hA h2
  refine (mem_window.mp hm).trans ?_
  have e : bestCount f' n ^ (3 / 4 + η) * bestCount f' n ^ (1 / 4 - η) = bestCount f' n := by
    rw [← rpow_add hM]; norm_num
  have : 0 < bestCount f' n ^ (3 / 4 + η) := by positivity
  nlinarith

theorem near_menu (hA : 0 < slopeEnergy f') : ∀ᶠ n : ℕ in atTop, ∀ m, CloseTo f' n m → m ∈ menu n := by
  set c := (slopeEnergy f' / 6) ^ (1 / 3 : ℝ)
  have hc : 0 < c := by positivity
  filter_upwards [eventually_log_ge (2 / c), eventually_log_ge (2 * c), eventually_log_ge 1,
    eventually_ge_atTop 1] with n h1 h2 h3 h4 m hm
  have hn : (0:ℝ) < n := by exact_mod_cast h4
  have e : bestCount f' n = c * (n:ℝ) ^ (1 / 3 : ℝ) := bestCount_eq hA n
  obtain ⟨a1, a2⟩ := abs_le.mp hm
  rw [e] at a1 a2
  set N := (n:ℝ) ^ (1 / 3 : ℝ)
  have hN : 0 < N := by positivity
  constructor
  · rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hc] at h1
    have : c * N / 2 ≤ m := by linarith
    calc N ≤ c * N / 2 * log n := by nlinarith
      _ ≤ _ := by gcongr
  · nlinarith

theorem menu_pos : ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, 0 < m := by
  filter_upwards [menu_ge (by norm_num : (0:ℝ) < 1 / 3) 1] with n h m hm
  have := h m hm
  rw [rpow_zero, mul_one] at this
  exact_mod_cast zero_lt_one.trans_le this

theorem CloseTo.pos (hA : 0 < slopeEnergy f') (hn : 0 < n) (h : CloseTo f' n m) : 0 < m := by
  have hM := bestCount_pos hA hn
  have := (abs_le.mp h).1
  exact_mod_cast (by linarith : (0:ℝ) < m)

/-- The number of bins next to m₀. -/
theorem ceil_facts (hA : 0 < slopeEnergy f') : ∀ᶠ n : ℕ in atTop,
    CloseTo f' n ⌈bestCount f' n⌉₊ ∧ gap f' n ⌈bestCount f' n⌉₊ ≤ 4 / (bestCount f' n * n) := by
  filter_upwards [(tendsto_bestCount hA).eventually_ge_atTop 2, eventually_ge_atTop 1] with n h1 h2
  have hM := bestCount_pos hA h2
  have hn : (0:ℝ) < n := by exact_mod_cast h2
  have m1 := Nat.le_ceil (bestCount f' n)
  have m2 := (Nat.ceil_lt_add_one hM.le).le
  have h3 : CloseTo f' n ⌈bestCount f' n⌉₊ := by rw [CloseTo, abs_le]; constructor <;> linarith
  refine ⟨h3, (gap_near hA h2 h3).2.trans ?_⟩
  gcongr
  nlinarith

/-- **Localization.** -/
theorem localize (hA : 0 < slopeEnergy f') {α η : ℝ} (hα : 0 < α) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ Y : ℕ → ℝ, (∀ m ∈ menu n, |Y m| ≤ α / 60 * smoothRisk f' n m) →
      (∀ m, CloseTo f' n m → |Y m| ≤ bestCount f' n ^ (1 / 2 + η) / n) → ∀ m ∈ menu n,
      (∀ k ∈ menu n, α * smoothRisk f' n m + Y m ≤ α * smoothRisk f' n k + Y k) →
      m ∈ window f' η n := by
  filter_upwards [near_menu hA, ceil_facts hA, menu_pos,
    (tendsto_bestCount hA).eventually_ge_atTop 10, eventually_ge_atTop 1,
    (tendsto_bestCount_rpow hA hη).eventually_ge_atTop (8 + 4 / α)] with n h1 h2 h3 h4 h5 h6
      Y hY hY' m hm hmin
  obtain ⟨c1, c2⟩ := h2
  have hn : (0:ℝ) < n := by exact_mod_cast h5
  have hm0 : (0:ℝ) < m := by exact_mod_cast h3 m hm
  set M := bestCount f' n
  set k := ⌈M⌉₊
  have hk := h1 k c1
  have hle := hmin k hk
  have eg (x : ℝ) : smoothRisk f' n x = floorRisk f' n + gap f' n x := by rw [gap]; ring
  have hfl : floorRisk f' n = 3 / 2 * M / n := rfl
  rw [mem_window]
  by_cases hnear : CloseTo f' n m
  · have a1 := (abs_le.mp (hY' m hnear)).1
    have a2 := (abs_le.mp (hY' k c1)).2
    have a3 := (gap_near hA h5 hnear).1
    rw [eg, eg] at hle
    have a4 : α * ((m - M) ^ 2 / (2 * M * n)) ≤ α * (4 / (M * n)) + 2 * (M ^ (1 / 2 + η) / n) := by
      have := mul_le_mul_of_nonneg_left a3 hα.le
      have := mul_le_mul_of_nonneg_left c2 hα.le
      linarith
    have hM : 0 < M := by linarith
    have a5 : ((m:ℝ) - M) ^ 2 ≤ 8 + 4 / α * (M * M ^ (1 / 2 + η)) := by
      have k0 := mul_le_mul_of_nonneg_left a4 (by positivity : 0 ≤ 2 * M * n / α)
      have k1 : 2 * M * n / α * (α * ((m - M) ^ 2 / (2 * M * n))) = (m - M) ^ 2 := by field_simp
      have k2 : 2 * M * n / α * (α * (4 / (M * n)) + 2 * (M ^ (1 / 2 + η) / n)) =
        8 + 4 / α * (M * M ^ (1 / 2 + η)) := by field_simp; ring
      rwa [k1, k2] at k0
    have a6 : M * M ^ (1 / 2 + η) = M ^ (3 / 2 + η) := by
      rw [← rpow_one_add' hM.le (by linarith)]; congr 1; ring
    have a7 : 1 ≤ M ^ (3 / 2 + η) := one_le_rpow (by linarith) (by linarith)
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ (8 + 4 / α) * M ^ (3 / 2 + η) := by rw [a6] at a5; linarith
      _ ≤ M ^ η * M ^ (3 / 2 + η) := by gcongr
      _ = _ := by rw [← rpow_natCast, ← rpow_mul hM.le, ← rpow_add hM]; congr 1; push_cast; ring
  · exfalso
    have a1 := (abs_le.mp (hY m hm)).1
    have a2 := (abs_le.mp (hY k hk)).2
    have a3 := gap_far hA h5 hm0 (not_le.mp hnear)
    have a4 := gap_nonneg hA h5 hm0
    have a5 : 4 / (M * n) ≤ floorRisk f' n / 30 := by
      rw [hfl, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 80 ≤ M * M := by nlinarith
      nlinarith
    have a6 : 0 < floorRisk f' n := by rw [hfl]; positivity
    rw [eg k] at a2 hle
    rw [eg m] at a1 a3 hle
    have b1 : gap f' n k ≤ floorRisk f' n / 30 := c2.trans a5
    have b2 : α * gap f' n m ≤ α * (gap f' n k + (floorRisk f' n + gap f' n k) / 60 +
        (floorRisk f' n + gap f' n m) / 60) := by nlinarith
    have b3 := le_of_mul_le_mul_left b2 hα
    linarith

end OracleCount.RegularSecond
