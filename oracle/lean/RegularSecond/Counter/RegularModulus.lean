module

public import RegularSecond.Counter.RegularTail

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter

/-! # The logarithmic modulus and Hölder bounds below the endpoint -/

private theorem wk_lip {n : ℕ} {R : ℝ} (hn : 1 ≤ (n:ℝ)) (hr : (n:ℝ) ≤ R) (x y : ℝ) :
    |wk n x - wk n y| ≤ 64 * (log R + 4) * |x-y| * √n := by
  have h0 : 0 < (n:ℝ) := by linarith
  have h1 := log_nonneg hn
  have h2 := log_le_log h0 hr
  unfold wk Values.waveSlope
  rw [coeff_eq hn, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * π * (log n / √n))]
  refine (mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le _ _) (by positivity)).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ π * ↑(2*n))]
  calc
    _ = (2*π)^2 * log n * |x-y| * √n := by
      push_cast
      field_simp
      rw [sq_sqrt h0.le]
    _ ≤ _ := by gcongr <;> nlinarith [pi_lt_four, pi_pos]

variable {N : ℕ → ℕ} (h16 : ∀ i, 16 ≤ N i) (hN : ∀ i, 16 * N i ≤ N (i+1))
include h16 hN

omit h16 in
private theorem prefix_sqrt (k : ℕ) :
    ∑ i ∈ Finset.range (k+1), √(N i) ≤ 2 * √(N k) := by
  induction k with
  | zero => rw [Finset.range_one, Finset.sum_singleton]; linarith [sqrt_nonneg (N 0)]
  | succ k ih =>
    have h : 2 * √(N k) ≤ √(N (k+1)) := by
      apply le_sqrt_of_sq_le
      rw [mul_pow, sq_sqrt (by positivity)]
      have hh : (16:ℝ) * N k ≤ N (k+1) := by exact_mod_cast hN k
      linarith [Nat.cast_nonneg (α := ℝ) (N k)]
    rw [Finset.sum_range_succ]
    linarith

private theorem freq_atTop : Tendsto (fun i => (N i:ℝ)) atTop atTop := by
  have hm : StrictMono N := strictMono_nat_of_lt_succ fun i => by
    have := h16 i
    have := hN i
    omega
  exact tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop

/-- The low frequencies use Lipschitz continuity, the high frequencies summability.
The split frequency is the reciprocal of the distance. -/
theorem series_osc {R x y : ℝ} (hr : 1 ≤ R) (hd : |x-y| ≤ 1/R) :
    |series N x - series N y| ≤ 160 * env R := by
  have h0 : 0 < R := by linarith
  have hl := log_nonneg hr
  have hx : ∃ i, R ≤ (N i:ℝ) := ((freq_atTop h16 hN).eventually_ge_atTop R).exists
  let k := Nat.find hx
  have hk : R ≤ (N k:ℝ) := Nat.find_spec hx
  have hk' : ∀ i < k, (N i:ℝ) ≤ R := fun i hi => le_of_not_ge (Nat.find_min hx hi)
  have hsum : ∑ i ∈ Finset.range k, √(N i) ≤ 2 * √R := by
    cases heq : k with
    | zero => simp
    | succ j =>
      refine (prefix_sqrt hN j).trans ?_
      have h := hk' j (by rw [heq]; omega)
      gcongr
  let P (z : ℝ) := 1/4 + ∑ i ∈ Finset.range k, wk (N i) z
  have hlow : |P x - P y| ≤ 128 * env R := by
    unfold P
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range k, 64 * (log R + 4) * |x-y| * √(N i) := by
        refine Finset.sum_le_sum fun i hi => wk_lip ?_ (hk' i (Finset.mem_range.mp hi)) x y
        exact_mod_cast (show 1 ≤ N i by have := h16 i; omega)
      _ = 64 * (log R + 4) * |x-y| * ∑ i ∈ Finset.range k, √(N i) := by
        rw [Finset.mul_sum]
      _ ≤ 64 * (log R + 4) * (1 / R) * (2 * √R) := by gcongr
      _ = _ := by unfold env; field_simp; rw [sq_sqrt h0.le]; ring
  have htail (z : ℝ) : |series N z - P z| ≤ 16 * env R :=
    (series_dist h16 hN k z).trans (mul_le_mul_of_nonneg_left (env_anti hr hk) (by norm_num))
  have h1 := abs_sub_le (series N x) (P x) (series N y)
  have h2 := abs_sub_le (P x) (P y) (series N y)
  rw [abs_sub_comm (P y)] at h2
  linarith [htail x, htail y]

theorem series_modulus {t x y : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hd : |x-y| ≤ t) :
    |series N x - series N y| ≤ 160 * √t * (log (1/t) + 4) := by
  refine (series_osc h16 hN ((one_le_div ht).mpr hu) (by rwa [one_div_one_div])).trans ?_
  unfold env
  rw [sqrt_div zero_le_one, sqrt_one]
  exact le_of_eq (by field_simp)

theorem series_holder {β : ℝ} (hβ : 0 < β) (hβ' : β < 1/2) :
    ∃ C > (0:ℝ), ∀ x y, |series N x - series N y| ≤ C * |x-y| ^ β := by
  let a := 1/2 - β
  have ha : 0 < a := sub_pos.mpr hβ'
  refine ⟨160 * (1/a + 4), by positivity, fun x y => ?_⟩
  set t := |x-y|
  have ht := abs_nonneg (x-y)
  rcases ht.eq_or_lt with he|he
  · rw [sub_eq_zero.mp (abs_eq_zero.mp he.symm), sub_self, abs_zero]
    positivity
  rcases le_total t 1 with h|h
  · have hl := log_le_sub_one_of_pos (show 0 < (1/t) ^ a by positivity)
    rw [log_rpow (by positivity)] at hl
    have h1 : 1 ≤ (1/t) ^ a := one_le_rpow ((one_le_div he).mpr h) ha.le
    have h2 : log (1/t) + 4 ≤ (1/a + 4) * (1/t)^a := by
      rw [add_mul, one_div a, inv_mul_eq_div]
      have : log (1/t) ≤ (1/t)^a / a := (le_div_iff₀ ha).mpr (by linarith)
      linarith
    refine (series_modulus h16 hN he h le_rfl).trans ?_
    calc
      _ ≤ 160 * √t * ((1/a + 4) * (1/t)^a) := by gcongr
      _ = _ := by
        rw [one_div t, inv_rpow he.le, sqrt_eq_rpow, ← rpow_neg he.le]
        rw [show β = 1/2 + -a by unfold a; ring, rpow_add he]
        ring
  · have e : env 1 = 4 := by norm_num [env]
    have hh : ∀ z, |series N z - 1/4| ≤ 16 * 4 := by
      intro z
      have hn : 1 ≤ (N 0:ℝ) := by exact_mod_cast (show 1 ≤ N 0 by have := h16 0; omega)
      have hz := series_dist h16 hN 0 z
      simp only [Finset.range_zero, Finset.sum_empty, add_zero] at hz
      linarith [env_anti le_rfl hn]
    have hz := abs_sub_le (series N x) (1/4) (series N y)
    rw [abs_sub_comm (1/4)] at hz
    have h1 : 1 ≤ t ^ β := one_le_rpow h hβ.le
    have h2 : 0 ≤ 1/a := by positivity
    nlinarith [hh x, hh y]

end OracleCount.RegularSecond.Counter
