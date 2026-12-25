module

public import JumpRisk.Tree.Split

/-! # The rate for a known bound M

If trees with at most 2·2^J pieces have squared error o(4^{-J}), then the estimate for a known
bound M has risk o(n^{-2/3}): take 2^J between ρ n^{1/3}/2 and ρ n^{1/3}, let n → ∞ and then
ρ → 0. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot
variable {M : ℝ} {g : ℝ → ℝ}

theorem est_rate (h : Box M g) (hM : 0 < M)
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop, ∃ T : Tree,
      (T.leaves : ℝ) ≤ 2 * 2 ^ J ∧ Good g T 0 1 (ε * ((1/2) ^ J) ^ 2)) :
    Tendsto (fun n : ℕ => (n:ℝ) ^ (2/3:ℝ) * ∫ X, sqDist (est M n X) g ∂sampleLaw g n)
      atTop (𝓝 0) := by
  have h0 : ∀ n : ℕ, 0 ≤ (n:ℝ) ^ (2/3:ℝ) * ∫ X, sqDist (est M n X) g ∂sampleLaw g n := fun n =>
    mul_nonneg (by positivity) (integral_nonneg fun _ => sqDist_nonneg _ _)
  rw [Metric.tendsto_atTop']
  intro δ hδ
  set ρ : ℝ := min (1/2) (δ / (2400 * M)) with hρ
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ1 : ρ ≤ 1/2 := min_le_left _ _
  have hρ2 : 600 * M * ρ ≤ δ / 4 := by
    have := mul_le_mul_of_nonneg_left (min_le_right (1/2) (δ / (2400 * M)))
      (by positivity : 0 ≤ 600 * M)
    refine this.trans_eq ?_
    field_simp; norm_num
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (ha (δ * ρ ^ 2 / 48) (by positivity))
  have hr : Tendsto (fun n : ℕ => ρ * (n:ℝ) ^ (1/3:ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hρ0
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hr.eventually_ge_atTop (2 ^ J₀)).and (eventually_ge_atTop 2))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n (le_of_lt hn)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set r : ℝ := (n:ℝ) ^ (1/3:ℝ) with hrdef
  have hr0 : 0 < r := by positivity
  have hr1 : 1 ≤ r := Real.one_le_rpow hn1 (by norm_num)
  have hr2 : (n:ℝ) ^ (2/3:ℝ) = r ^ 2 := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hr3 : (n:ℝ) = r ^ 3 := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  obtain ⟨J, j1, j2⟩ := exists_nat_pow_near ((one_le_pow₀ one_le_two).trans h1) one_lt_two
  have hJ : J₀ ≤ J := by
    have := (pow_lt_pow_iff_right₀ one_lt_two).mp (h1.trans_lt j2)
    omega
  obtain ⟨T, t1, t2⟩ := hJ₀ J hJ
  have hT : T ∈ Tree.upTo n := T.mem_upTo n (by
    have : (T.leaves : ℝ) ≤ n := by
      rw [hr3]
      nlinarith [mul_le_mul_of_nonneg_right hρ1 hr0.le, mul_nonneg hr0.le (sub_nonneg.mpr hr1),
        mul_nonneg (mul_nonneg hr0.le hr0.le) (sub_nonneg.mpr hr1)]
    exact (Nat.cast_le.mp this).trans (Nat.le_succ n))
  have hk : ((1/2:ℝ) ^ J) * (ρ * r) ≤ 2 := by
    have e : (1/2:ℝ) ^ J * 2 ^ J = 1 := by rw [← mul_pow]; norm_num
    have := mul_le_mul_of_nonneg_left j2.le (by positivity : 0 ≤ (1/2:ℝ) ^ J)
    rw [pow_succ] at this
    linarith
  have hk2 : ((1/2:ℝ) ^ J * (ρ * r)) ^ 2 ≤ 4 :=
    (pow_le_pow_left₀ (by positivity) hk 2).trans_eq (by norm_num)
  have hR := mul_le_mul_of_nonneg_left (est_risk h hM h2 hT t2) (by positivity : 0 ≤ r ^ 2)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 n), hr2]
  refine hR.trans_lt ?_
  have b1 : r ^ 2 * (3 * (δ * ρ ^ 2 / 48 * ((1/2) ^ J) ^ 2)) ≤ δ / 4 := by
    have := mul_le_mul_of_nonneg_left hk2 (by positivity : 0 ≤ δ / 16)
    linarith
  have b2 : r ^ 2 * (300 * M / n * T.leaves) ≤ δ / 4 := by
    have h3 : (T.leaves : ℝ) ≤ 2 * (ρ * r) := t1.trans (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ r ^ 2 * (300 * M / n))
    have e : r ^ 2 * (300 * M / n) * (2 * (ρ * r)) = 600 * M * ρ := by
      rw [hr3]; field_simp; norm_num
    linarith
  rw [mul_add]
  linarith

end OracleCount.JumpRisk
